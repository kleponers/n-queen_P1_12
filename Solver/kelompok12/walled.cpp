#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Cell = std::pair<int, int>;
using Board = std::vector<Cell>;

constexpr long long kSnapshotEvery = 500;
constexpr int kMaxCells = 192;
constexpr size_t kPoolCap = 1u << 22;
constexpr size_t kHalfBufCap = 262144;

uint8_t g_pool[kPoolCap];
size_t g_poolUsed = 0;
uint8_t g_halfBuf[kHalfBufCap];

struct Bits64 {
  static constexpr int kMaxBits = 64;
  uint64_t a;

  static inline constexpr Bits64 zero() { return {0}; }
  inline bool empty() const { return a == 0; }
  inline bool any() const { return a != 0; }
  inline void set(int i) { a |= (1ULL << i); }
  inline void clear(int i) { a &= ~(1ULL << i); }
  inline bool test(int i) const { return (a >> i) & 1ULL; }
  inline int lsb() const { return __builtin_ctzll(a); }
  inline int popcount() const { return __builtin_popcountll(a); }

  inline Bits64 operator&(const Bits64& o) const { return {a & o.a}; }
  inline Bits64 operator|(const Bits64& o) const { return {a | o.a}; }
  inline Bits64 operator~() const { return {~a}; }
  inline Bits64& operator&=(const Bits64& o) {
    a &= o.a;
    return *this;
  }
  inline Bits64& operator|=(const Bits64& o) {
    a |= o.a;
    return *this;
  }
  inline bool operator==(const Bits64& o) const { return a == o.a; }
};

struct Bits128 {
  static constexpr int kMaxBits = 128;
  uint64_t a, b;

  static inline constexpr Bits128 zero() { return {0, 0}; }
  inline bool empty() const { return (a | b) == 0; }
  inline bool any() const { return (a | b) != 0; }
  inline void set(int i) {
    if (i < 64)
      a |= (1ULL << i);
    else
      b |= (1ULL << (i - 64));
  }
  inline void clear(int i) {
    if (i < 64)
      a &= ~(1ULL << i);
    else
      b &= ~(1ULL << (i - 64));
  }
  inline bool test(int i) const { return i < 64 ? ((a >> i) & 1ULL) : ((b >> (i - 64)) & 1ULL); }
  inline int lsb() const { return a ? __builtin_ctzll(a) : 64 + __builtin_ctzll(b); }
  inline int popcount() const { return __builtin_popcountll(a) + __builtin_popcountll(b); }

  inline Bits128 operator&(const Bits128& o) const { return {a & o.a, b & o.b}; }
  inline Bits128 operator|(const Bits128& o) const { return {a | o.a, b | o.b}; }
  inline Bits128 operator~() const { return {~a, ~b}; }
  inline Bits128& operator&=(const Bits128& o) {
    a &= o.a;
    b &= o.b;
    return *this;
  }
  inline Bits128& operator|=(const Bits128& o) {
    a |= o.a;
    b |= o.b;
    return *this;
  }
  inline bool operator==(const Bits128& o) const { return a == o.a && b == o.b; }
};

struct Bits192 {
  static constexpr int kMaxBits = 192;
  uint64_t a, b, c;

  static inline constexpr Bits192 zero() { return {0, 0, 0}; }
  inline bool empty() const { return (a | b | c) == 0; }
  inline bool any() const { return (a | b | c) != 0; }
  inline void set(int i) {
    if (i < 64)
      a |= (1ULL << i);
    else if (i < 128)
      b |= (1ULL << (i - 64));
    else
      c |= (1ULL << (i - 128));
  }
  inline void clear(int i) {
    if (i < 64)
      a &= ~(1ULL << i);
    else if (i < 128)
      b &= ~(1ULL << (i - 64));
    else
      c &= ~(1ULL << (i - 128));
  }
  inline bool test(int i) const {
    if (i < 64) return (a >> i) & 1ULL;
    if (i < 128) return (b >> (i - 64)) & 1ULL;
    return (c >> (i - 128)) & 1ULL;
  }
  inline int lsb() const {
    if (a) return __builtin_ctzll(a);
    if (b) return 64 + __builtin_ctzll(b);
    return 128 + __builtin_ctzll(c);
  }
  inline int popcount() const {
    return __builtin_popcountll(a) + __builtin_popcountll(b) + __builtin_popcountll(c);
  }

  inline Bits192 operator&(const Bits192& o) const { return {a & o.a, b & o.b, c & o.c}; }
  inline Bits192 operator|(const Bits192& o) const { return {a | o.a, b | o.b, c | o.c}; }
  inline Bits192 operator~() const { return {~a, ~b, ~c}; }
  inline Bits192& operator&=(const Bits192& o) {
    a &= o.a;
    b &= o.b;
    c &= o.c;
    return *this;
  }
  inline Bits192& operator|=(const Bits192& o) {
    a |= o.a;
    b |= o.b;
    c |= o.c;
    return *this;
  }
  inline bool operator==(const Bits192& o) const { return a == o.a && b == o.b && c == o.c; }
};

struct VertexInfo {
  uint8_t r;
  uint8_t c;
  uint8_t seg[4];
};

struct CompOut {
  int q = 0;
  size_t off = 0;
  size_t count = 0;
  bool spilled = false;
  std::vector<Board> spill;
};

template <typename Bits>
class ComponentSolver {
 public:
  static constexpr int kMaxV = Bits::kMaxBits;
  using SegBits = std::conditional_t<kMaxV <= 64, Bits64, Bits128>;
  static constexpr int kMaxSegs = SegBits::kMaxBits;

  ComponentSolver(const VertexInfo* allVerts, const Bits192* globalAdj,
                  const int totalGlobalSegs[4], Bits192 compMask, bool recordSnapshots)
      : recordSnapshots_(recordSnapshots) {
    uint8_t globalIds[kMaxV];
    uint8_t deg[kMaxV];
    m_ = 0;
    Bits192 it = compMask;
    while (!it.empty()) {
      const int gId = it.lsb();
      it.clear(gId);
      globalIds[m_] = static_cast<uint8_t>(gId);
      deg[m_] = static_cast<uint8_t>(globalAdj[gId].popcount());
      ++m_;
    }

    uint8_t perm[kMaxV];
    for (int i = 0; i < m_; ++i) perm[i] = static_cast<uint8_t>(i);
    std::sort(perm, perm + m_, [&](uint8_t a, uint8_t b) {
      if (deg[a] != deg[b]) return deg[a] < deg[b];
      const VertexInfo& va = allVerts[globalIds[a]];
      const VertexInfo& vb = allVerts[globalIds[b]];
      if (va.r != vb.r) return va.r < vb.r;
      return va.c < vb.c;
    });

    allBits_ = Bits::zero();
    for (int i = 0; i < m_; ++i) {
      allBits_.set(i);
      const VertexInfo& v = allVerts[globalIds[perm[i]]];
      coordR_[i] = v.r;
      coordC_[i] = v.c;
      adj_[i] = Bits::zero();
      adj_[i].set(i);
    }

    int segMap[kMaxCells];
    for (int d = 0; d < 4; ++d) {
      const int lim = totalGlobalSegs[d];
      for (int s = 0; s < lim; ++s) segMap[s] = -1;
      segCount_[d] = 0;
      initActiveSeg_[d] = SegBits::zero();

      for (int i = 0; i < m_; ++i) {
        const int gSeg = allVerts[globalIds[perm[i]]].seg[d];
        int localSeg = segMap[gSeg];
        if (localSeg < 0) {
          localSeg = segCount_[d]++;
          segMap[gSeg] = localSeg;
          segMasks_[d][localSeg] = Bits::zero();
          initActiveSeg_[d].set(localSeg);
        }
        segMasks_[d][localSeg].set(i);
      }

      for (int s = 0; s < segCount_[d]; ++s) {
        Bits tmp = segMasks_[d][s];
        while (!tmp.empty()) {
          const int u = tmp.lsb();
          tmp.clear(u);
          adj_[u] |= segMasks_[d][s];
        }
      }
    }

    for (int i = 0; i < m_; ++i) {
      nonAdj_[i] = allBits_ & (~adj_[i]);
    }
  }

  void solveInto(CompOut& out) {
    best_ = computeWarmStartLowerBound();
    ub_ = computeRootUpperBound();

    // Fase 1: cari nilai alpha eksak dengan pruning ketat target = best + 1.
    if (best_ < ub_) {
      target_ = best_ + 1;
      stop_ = false;
      dfs<false, false>(0, allBits_, initActiveSeg_);
    }

    // Fase 2: enumerasi seluruh papan optimal berukuran tepat alpha ke static pool.
    out.q = best_;
    out.off = g_poolUsed;
    out.count = 0;
    out.spilled = false;
    out.spill.clear();
    out_ = &out;
    target_ = best_;
    stop_ = false;

    if (recordSnapshots_) {
      dfs<true, true>(0, allBits_, initActiveSeg_);
    } else {
      dfs<false, true>(0, allBits_, initActiveSeg_);
    }
  }

 private:
  int m_ = 0;
  bool recordSnapshots_ = false;
  Bits allBits_{};
  uint8_t coordR_[kMaxV];
  uint8_t coordC_[kMaxV];
  Bits adj_[kMaxV];
  Bits nonAdj_[kMaxV];
  Bits segMasks_[4][kMaxSegs];
  int segCount_[4];
  SegBits initActiveSeg_[4];

  Bits chosenCliques_[kMaxV];
  uint8_t chosenSizes_[kMaxV];

  uint8_t cur_[kMaxV];
  int best_ = 0;
  int ub_ = 0;
  int target_ = 0;
  bool stop_ = false;
  long long snapCounter_ = 0;
  CompOut* out_ = nullptr;

  static inline uint32_t xorshift32(uint32_t& state) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
  }

  int computeRootUpperBound() const {
    int ub = segCount_[0];
    for (int d = 1; d < 4; ++d) {
      if (segCount_[d] < ub) ub = segCount_[d];
    }
    int gK = 0;
    Bits rem = allBits_;
    while (!rem.empty()) {
      Bits avail = rem;
      while (!avail.empty()) {
        const int v = avail.lsb();
        avail.clear(v);
        rem.clear(v);
        avail &= adj_[v];
      }
      ++gK;
      if (gK >= ub) return ub;
    }
    return gK;
  }

  int computeWarmStartLowerBound() const {
    const int trials = (m_ <= 96) ? 1 : 3;
    uint32_t rng = 0x243F6A88u ^ static_cast<uint32_t>(m_ * 2654435761u);

    int bestSz = 0;
    uint8_t chosen[kMaxV];
    uint8_t bestChosen[kMaxV];

    for (int t = 0; t < trials; ++t) {
      Bits rem = allBits_;
      int sz = 0;

      while (!rem.empty()) {
        int bestV = -1;
        int bestDeg = kMaxV + 1;
        int ties = 0;
        Bits it = rem;
        while (!it.empty()) {
          const int v = it.lsb();
          it.clear(v);
          const int d = (adj_[v] & rem).popcount();
          if (d < bestDeg) {
            bestDeg = d;
            bestV = v;
            ties = 1;
          } else if (d == bestDeg && t > 0) {
            ++ties;
            if ((xorshift32(rng) % static_cast<uint32_t>(ties)) == 0) bestV = v;
          }
        }
        chosen[sz++] = static_cast<uint8_t>(bestV);
        rem &= nonAdj_[bestV];
      }

      if (sz > bestSz) {
        bestSz = sz;
        if (m_ > 96) {
          for (int i = 0; i < sz; ++i) bestChosen[i] = chosen[i];
        }
      }
    }

    if (m_ <= 96 || bestSz == 0) return bestSz;

    uint8_t coverCnt[kMaxV];
    for (int i = 0; i < m_; ++i) coverCnt[i] = 0;
    for (int i = 0; i < bestSz; ++i) {
      Bits att = adj_[bestChosen[i]];
      while (!att.empty()) {
        const int u = att.lsb();
        att.clear(u);
        ++coverCnt[u];
      }
    }

    bool improved = true;
    while (improved) {
      improved = false;
      for (int idx = 0; idx < bestSz; ++idx) {
        const int u = bestChosen[idx];
        Bits excl = Bits::zero();
        Bits nb = adj_[u];
        nb.clear(u);
        while (!nb.empty()) {
          const int x = nb.lsb();
          nb.clear(x);
          if (coverCnt[x] == 1) excl.set(x);
        }
        if (excl.popcount() < 2) continue;

        int rx = -1, ry = -1;
        Bits it = excl;
        while (!it.empty()) {
          const int x = it.lsb();
          it.clear(x);
          Bits compat = excl & nonAdj_[x];
          if (compat.any()) {
            rx = x;
            ry = compat.lsb();
            break;
          }
        }
        if (rx >= 0) {
          Bits dec = adj_[u];
          while (!dec.empty()) {
            const int w = dec.lsb();
            dec.clear(w);
            --coverCnt[w];
          }
          bestChosen[idx] = static_cast<uint8_t>(rx);
          bestChosen[bestSz++] = static_cast<uint8_t>(ry);
          Bits inc1 = adj_[rx];
          while (!inc1.empty()) {
            const int w = inc1.lsb();
            inc1.clear(w);
            ++coverCnt[w];
          }
          Bits inc2 = adj_[ry];
          while (!inc2.empty()) {
            const int w = inc2.lsb();
            inc2.clear(w);
            ++coverCnt[w];
          }
          improved = true;
          break;
        }
      }
    }
    return bestSz;
  }

  void spillComponentPool() {
    CompOut& out = *out_;
    const int q = out.q;
    const size_t stride = static_cast<size_t>(q) * 2;
    out.spill.reserve(out.count + 64);
    for (size_t i = 0; i < out.count; ++i) {
      out.spill.emplace_back();
      Board& b = out.spill.back();
      b.reserve(static_cast<size_t>(q));
      const uint8_t* ptr = g_pool + out.off + i * stride;
      for (int k = 0; k < q; ++k) {
        b.emplace_back(static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1]));
      }
    }
    g_poolUsed = out.off;
    out.spilled = true;
    out.count = 0;
  }

  template <bool Debug, bool Enum>
  inline void onLeaf(int placed) {
    if constexpr (!Enum) {
      if (placed > best_) {
        best_ = placed;
        target_ = best_ + 1;
        if (best_ >= ub_) stop_ = true;
      }
    } else {
      if (placed != target_) return;
      CompOut& out = *out_;
      if constexpr (Debug) {
        if (++snapCounter_ <= 50 || snapCounter_ % kSnapshotEvery == 0) {
          Board b;
          b.reserve(static_cast<size_t>(placed));
          for (int i = 0; i < placed; ++i) b.emplace_back(coordR_[cur_[i]], coordC_[cur_[i]]);
          snapshot(b, "optimal board " + std::to_string(snapCounter_) + ": " +
                          std::to_string(placed) + " queens");
        }
      }
      const size_t stride = static_cast<size_t>(placed) * 2;
      if (!out.spilled) {
        if (g_poolUsed + stride <= kPoolCap) {
          uint8_t* dst = g_pool + g_poolUsed;
          for (int i = 0; i < placed; ++i) {
            dst[2 * i] = coordR_[cur_[i]];
            dst[2 * i + 1] = coordC_[cur_[i]];
          }
          g_poolUsed += stride;
          ++out.count;
          return;
        }
        spillComponentPool();
      }
      out.spill.emplace_back();
      Board& b = out.spill.back();
      b.reserve(static_cast<size_t>(placed));
      for (int i = 0; i < placed; ++i) b.emplace_back(coordR_[cur_[i]], coordC_[cur_[i]]);
    }
  }

  template <bool Debug, bool Enum>
  void dfs(int placed, Bits P, const SegBits activeSeg[4]) {
    if constexpr (!Enum) {
      if (stop_) return;
    }

    if (P.empty()) {
      onLeaf<Debug, Enum>(placed);
      return;
    }

    const int remVerts = P.popcount();
    const int need = target_ - placed;
    if (remVerts < need) return;

    if (remVerts == 1) {
      cur_[placed] = static_cast<uint8_t>(P.lsb());
      onLeaf<Debug, Enum>(placed + 1);
      return;
    }
    if (remVerts == 2) {
      const int u = P.lsb();
      Bits tmp = P;
      tmp.clear(u);
      const int v = tmp.lsb();
      if (!adj_[u].test(v)) {
        cur_[placed] = static_cast<uint8_t>(u);
        cur_[placed + 1] = static_cast<uint8_t>(v);
        onLeaf<Debug, Enum>(placed + 2);
      } else if (placed + 1 >= target_) {
        cur_[placed] = static_cast<uint8_t>(u);
        onLeaf<Debug, Enum>(placed + 1);
        if constexpr (Enum) {
          cur_[placed] = static_cast<uint8_t>(v);
          onLeaf<Debug, Enum>(placed + 1);
        }
      }
      return;
    }

    SegBits nextActive[4];
    int bestDir = 0;
    int structK = kMaxV + 1;

    for (int d = 0; d < 4; ++d) {
      SegBits alive = activeSeg[d];
      SegBits kept = SegBits::zero();
      int cnt = 0;
      while (!alive.empty()) {
        const int s = alive.lsb();
        alive.clear(s);
        if ((segMasks_[d][s] & P).any()) {
          kept.set(s);
          ++cnt;
        }
      }
      if (cnt < need) return;
      nextActive[d] = kept;
      if (cnt < structK) {
        structK = cnt;
        bestDir = d;
      }
    }

    int greedyK = 0;
    {
      Bits rem = P;
      while (!rem.empty()) {
        Bits avail = rem;
        Bits clique = Bits::zero();
        int sz = 0;
        while (!avail.empty()) {
          const int v = avail.lsb();
          avail.clear(v);
          rem.clear(v);
          clique.set(v);
          ++sz;
          avail &= adj_[v];
        }
        chosenCliques_[greedyK] = clique;
        chosenSizes_[greedyK] = static_cast<uint8_t>(sz);
        ++greedyK;
      }
    }
    if (greedyK < need) return;

    int K = greedyK;
    if (structK < greedyK) {
      K = 0;
      SegBits alive = nextActive[bestDir];
      while (!alive.empty()) {
        const int s = alive.lsb();
        alive.clear(s);
        const Bits inter = segMasks_[bestDir][s] & P;
        chosenCliques_[K] = inter;
        chosenSizes_[K] = static_cast<uint8_t>(inter.popcount());
        ++K;
      }
    }

    int writeIdx = 0;
    for (int i = 0; i < K; ++i) {
      if (chosenSizes_[i] == 1) {
        const int v = chosenCliques_[i].lsb();
        if ((adj_[v] & P) == chosenCliques_[i]) {
          cur_[placed++] = static_cast<uint8_t>(v);
          P.clear(v);
          continue;
        }
      }
      chosenCliques_[writeIdx] = chosenCliques_[i];
      chosenSizes_[writeIdx] = chosenSizes_[i];
      ++writeIdx;
    }
    K = writeIdx;

    if (K == 0) {
      onLeaf<Debug, Enum>(placed);
      return;
    }

    const int need2 = target_ - placed;
    if (K < need2) return;

    if (K == need2) {
      int bi = 0;
      for (int i = 1; i < K; ++i) {
        if (chosenSizes_[i] < chosenSizes_[bi]) bi = i;
      }
      Bits cl = chosenCliques_[bi];
      while (!cl.empty()) {
        const int v = cl.lsb();
        cl.clear(v);
        cur_[placed] = static_cast<uint8_t>(v);
        dfs<Debug, Enum>(placed + 1, P & nonAdj_[v], nextActive);
        if constexpr (!Enum) {
          if (stop_ || placed + K < target_) return;
        }
      }
      return;
    }

    constexpr int kMaxBucket = 16;
    int bucketHead[kMaxBucket + 1];
    int nextInBucket[kMaxV];
    for (int b = 0; b <= kMaxBucket; ++b) bucketHead[b] = -1;
    int maxSz = 1;
    for (int i = 0; i < K; ++i) {
      int sz = chosenSizes_[i];
      if (sz > kMaxBucket) sz = kMaxBucket;
      if (sz > maxSz) maxSz = sz;
      nextInBucket[i] = bucketHead[sz];
      bucketHead[sz] = i;
    }

    uint8_t order[kMaxV];
    uint8_t bound[kMaxV];
    int mOrder = 0;
    int cliqueColor = 0;
    for (int sz = maxSz; sz >= 1; --sz) {
      for (int idx = bucketHead[sz]; idx != -1; idx = nextInBucket[idx]) {
        ++cliqueColor;
        Bits cl = chosenCliques_[idx];
        while (!cl.empty()) {
          const int v = cl.lsb();
          cl.clear(v);
          order[mOrder] = static_cast<uint8_t>(v);
          bound[mOrder] = static_cast<uint8_t>(cliqueColor);
          ++mOrder;
        }
      }
    }

    Bits prefix = P;
    for (int i = mOrder - 1; i >= 0; --i) {
      if (placed + static_cast<int>(bound[i]) < target_) break;
      const int v = static_cast<int>(order[i]);
      prefix.clear(v);
      cur_[placed] = static_cast<uint8_t>(v);
      dfs<Debug, Enum>(placed + 1, prefix & nonAdj_[v], nextActive);
      if constexpr (!Enum) {
        if (stop_) return;
      }
    }
  }
};

class NormalWalledFastPath {
 public:
  explicit NormalWalledFastPath(int n) : n_(n), allMask_((1u << n) - 1u) {}

  std::vector<Board> solve() {
    halfCount_ = 0;
    const int half = n_ >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t bit0 = 1u << c0;
      cur_[0] = static_cast<uint8_t>(c0);
      dfs(1, bit0, bit0 >> 1, bit0 << 1);
    }
    if (n_ & 1) {
      const uint32_t bit0 = 1u << half;
      cur_[0] = static_cast<uint8_t>(half);
      const uint32_t cols1 = bit0;
      const uint32_t dLeft1 = bit0 >> 1;
      const uint32_t dRight1 = bit0 << 1;
      uint32_t avail1 = ((1u << half) - 1u) & ~(cols1 | dLeft1 | dRight1);
      while (avail1) {
        const uint32_t bit1 = avail1 & -avail1;
        avail1 ^= bit1;
        cur_[1] = static_cast<uint8_t>(__builtin_ctz(bit1));
        dfs(2, cols1 | bit1, (dLeft1 | bit1) >> 1, (dRight1 | bit1) << 1);
      }
    }

    std::vector<Board> out;
    out.reserve(halfCount_ * 2);
    const bool debug = snapshotsEnabled();
    for (size_t i = 0; i < halfCount_; ++i) {
      const uint8_t* src = g_halfBuf + i * static_cast<size_t>(n_);
      out.emplace_back();
      Board& a = out.back();
      a.reserve(static_cast<size_t>(n_));
      for (int r = 0; r < n_; ++r) a.emplace_back(r, static_cast<int>(src[r]));

      out.emplace_back();
      Board& b = out.back();
      b.reserve(static_cast<size_t>(n_));
      for (int r = 0; r < n_; ++r) b.emplace_back(r, n_ - 1 - static_cast<int>(src[r]));

      if (debug) {
        snapshot(a, "board " + std::to_string(out.size() - 1));
        snapshot(b, "board " + std::to_string(out.size()) + " (mirror)");
      }
    }
    return out;
  }

 private:
  int n_;
  uint32_t allMask_;
  uint8_t cur_[32]{};
  size_t halfCount_ = 0;

  inline void storeHalf() {
    uint8_t* dst = g_halfBuf + halfCount_ * static_cast<size_t>(n_);
    for (int r = 0; r < n_; ++r) dst[r] = cur_[r];
    ++halfCount_;
  }

  void dfs(int row, uint32_t cols, uint32_t dLeft, uint32_t dRight) {
    uint32_t avail = allMask_ & ~(cols | dLeft | dRight);
    if (!avail) return;
    if (row == n_ - 1) {
      cur_[row] = static_cast<uint8_t>(__builtin_ctz(avail));
      storeHalf();
      return;
    }
    const int nextRow = row + 1;
    if (nextRow == n_ - 1) {
      while (avail) {
        const uint32_t bit = avail & -avail;
        avail ^= bit;
        const uint32_t lastAvail =
            allMask_ & ~((cols | bit) | ((dLeft | bit) >> 1) | ((dRight | bit) << 1));
        if (lastAvail) {
          cur_[row] = static_cast<uint8_t>(__builtin_ctz(bit));
          cur_[nextRow] = static_cast<uint8_t>(__builtin_ctz(lastAvail));
          storeHalf();
        }
      }
      return;
    }
    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[row] = static_cast<uint8_t>(__builtin_ctz(bit));
      dfs(nextRow, cols | bit, (dLeft | bit) >> 1, (dRight | bit) << 1);
    }
  }
};

std::vector<Board> solveWalledImpl(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) != n) return {};
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) != n) return {};
  }

  int cellId[kMaxCells];
  VertexInfo verts[kMaxCells];
  int freeCount = 0;
  int wallCount = 0;

  for (int r = 0; r < n; ++r) {
    const std::string& row = grid[r];
    for (int c = 0; c < n; ++c) {
      if (row[c] == 'W') {
        cellId[r * n + c] = -1;
        ++wallCount;
      } else {
        cellId[r * n + c] = freeCount;
        verts[freeCount] = {static_cast<uint8_t>(r), static_cast<uint8_t>(c), {0, 0, 0, 0}};
        ++freeCount;
      }
    }
  }

  if (freeCount == 0) {
    std::vector<Board> out(1);
    NQ_SNAPSHOT(out[0], "empty optimal board (all walls)");
    return out;
  }

  if (wallCount == 0 && n >= 4) {
    return NormalWalledFastPath(n).solve();
  }

  g_poolUsed = 0;

  Bits192 globalAdj[kMaxCells];
  Bits192 allGlobalBits = Bits192::zero();
  for (int i = 0; i < freeCount; ++i) {
    globalAdj[i] = Bits192::zero();
    allGlobalBits.set(i);
  }

  int totalSegs[4] = {0, 0, 0, 0};
  int runBuf[32];

  auto flushRun = [&](int dir, int len) {
    if (len == 0) return;
    const uint8_t sid = static_cast<uint8_t>(totalSegs[dir]++);
    Bits192 mask = Bits192::zero();
    for (int k = 0; k < len; ++k) {
      const int id = runBuf[k];
      verts[id].seg[dir] = sid;
      mask.set(id);
    }
    for (int k = 0; k < len; ++k) {
      globalAdj[runBuf[k]] |= mask;
    }
  };

  for (int r = 0; r < n; ++r) {
    int len = 0;
    for (int c = 0; c < n; ++c) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(0, len);
        len = 0;
      }
    }
    flushRun(0, len);
  }

  for (int c = 0; c < n; ++c) {
    int len = 0;
    for (int r = 0; r < n; ++r) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(1, len);
        len = 0;
      }
    }
    flushRun(1, len);
  }

  for (int diff = -(n - 1); diff <= n - 1; ++diff) {
    int r = diff >= 0 ? diff : 0;
    int c = diff >= 0 ? 0 : -diff;
    int len = 0;
    while (r < n && c < n) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(2, len);
        len = 0;
      }
      ++r;
      ++c;
    }
    flushRun(2, len);
  }

  for (int sum = 0; sum <= 2 * (n - 1); ++sum) {
    int r = sum < n ? 0 : sum - (n - 1);
    int c = sum - r;
    int len = 0;
    while (r < n && c >= 0) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(3, len);
        len = 0;
      }
      ++r;
      --c;
    }
    flushRun(3, len);
  }

  uint8_t forcedR[kMaxCells];
  uint8_t forcedC[kMaxCells];
  int forcedCount = 0;

  Bits192 cliqueComps[kMaxCells];
  int cliqueCompCount = 0;

  Bits192 complexComps[64];
  int complexCompSizes[64];
  int complexCompCount = 0;

  Bits192 unvisited = allGlobalBits;
  while (!unvisited.empty()) {
    const int start = unvisited.lsb();
    unvisited.clear(start);
    Bits192 comp = Bits192::zero();
    comp.set(start);
    Bits192 frontier = globalAdj[start] & unvisited;
    while (!frontier.empty()) {
      const int u = frontier.lsb();
      frontier.clear(u);
      unvisited.clear(u);
      comp.set(u);
      frontier |= (globalAdj[u] & unvisited);
    }

    const int compSize = comp.popcount();
    if (compSize == 1) {
      forcedR[forcedCount] = verts[start].r;
      forcedC[forcedCount] = verts[start].c;
      ++forcedCount;
      continue;
    }

    bool isClique = true;
    Bits192 it = comp;
    while (!it.empty()) {
      const int u = it.lsb();
      it.clear(u);
      if (!(globalAdj[u] == comp)) {
        isClique = false;
        break;
      }
    }
    if (isClique) {
      cliqueComps[cliqueCompCount++] = comp;
      continue;
    }

    complexComps[complexCompCount] = comp;
    complexCompSizes[complexCompCount] = compSize;
    ++complexCompCount;
  }

  const bool debug = snapshotsEnabled();
  const int numComps = cliqueCompCount + complexCompCount;
  CompOut outs[kMaxCells];
  int outIdx = 0;

  for (int i = 0; i < cliqueCompCount; ++i) {
    CompOut& o = outs[outIdx++];
    o.q = 1;
    o.off = g_poolUsed;
    o.count = 0;
    o.spilled = false;
    Bits192 it = cliqueComps[i];
    while (!it.empty()) {
      const int u = it.lsb();
      it.clear(u);
      g_pool[g_poolUsed++] = verts[u].r;
      g_pool[g_poolUsed++] = verts[u].c;
      ++o.count;
    }
  }

  const bool snapInside = debug && numComps == 1 && forcedCount == 0;
  for (int i = 0; i < complexCompCount; ++i) {
    CompOut& o = outs[outIdx++];
    const int m = complexCompSizes[i];
    if (m <= 64) {
      ComponentSolver<Bits64>(verts, globalAdj, totalSegs, complexComps[i], snapInside)
          .solveInto(o);
    } else if (m <= 128) {
      ComponentSolver<Bits128>(verts, globalAdj, totalSegs, complexComps[i], snapInside)
          .solveInto(o);
    } else {
      ComponentSolver<Bits192>(verts, globalAdj, totalSegs, complexComps[i], snapInside)
          .solveInto(o);
    }
  }

  size_t totalBoards = 1;
  size_t totalQueens = static_cast<size_t>(forcedCount);
  for (int i = 0; i < numComps; ++i) {
    const size_t cnt = outs[i].spilled ? outs[i].spill.size() : outs[i].count;
    totalBoards *= cnt;
    totalQueens += static_cast<size_t>(outs[i].q);
  }

  std::vector<Board> result;
  result.reserve(totalBoards);

  size_t idx[kMaxCells]{};
  for (size_t t = 0; t < totalBoards; ++t) {
    result.emplace_back();
    Board& b = result.back();
    b.reserve(totalQueens);
    for (int k = 0; k < forcedCount; ++k) {
      b.emplace_back(static_cast<int>(forcedR[k]), static_cast<int>(forcedC[k]));
    }
    for (int i = 0; i < numComps; ++i) {
      if (outs[i].spilled) {
        const Board& sb = outs[i].spill[idx[i]];
        b.insert(b.end(), sb.begin(), sb.end());
      } else {
        const size_t q = static_cast<size_t>(outs[i].q);
        const uint8_t* ptr = g_pool + outs[i].off + idx[i] * 2 * q;
        for (size_t k = 0; k < q; ++k) {
          b.emplace_back(static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1]));
        }
      }
    }
    if (debug && !snapInside && (result.size() <= 50 || result.size() % kSnapshotEvery == 0)) {
      snapshot(b, "optimal board " + std::to_string(result.size()) + " (" +
                      std::to_string(b.size()) + " queens)");
    }
    for (int i = numComps - 1; i >= 0; --i) {
      const size_t cnt = outs[i].spilled ? outs[i].spill.size() : outs[i].count;
      if (++idx[i] < cnt) break;
      idx[i] = 0;
    }
  }

  return result;
}

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  return solveWalledImpl(n, grid);
}
