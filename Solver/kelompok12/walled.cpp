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
constexpr int kMaxN = 16;
constexpr int kMaxCells = 192;
constexpr int kFundCap = 2048;
constexpr size_t kPoolCap = 1u << 22;

struct Fundamental {
  uint8_t cols[kMaxN];
  uint8_t mask;
};

uint8_t g_pool[kPoolCap];
size_t g_poolUsed = 0;
Fundamental g_fundBuf[kFundCap];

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
  inline bool hasSingleBit() const { return a != 0 && (a & (a - 1ULL)) == 0; }
  inline bool intersects(const Bits64& o) const { return (a & o.a) != 0; }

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
    if (i < 64) a |= (1ULL << i);
    else b |= (1ULL << (i - 64));
  }
  inline void clear(int i) {
    if (i < 64) a &= ~(1ULL << i);
    else b &= ~(1ULL << (i - 64));
  }
  inline bool test(int i) const { return i < 64 ? ((a >> i) & 1ULL) : ((b >> (i - 64)) & 1ULL); }
  inline int lsb() const { return a ? __builtin_ctzll(a) : 64 + __builtin_ctzll(b); }
  inline int popcount() const { return __builtin_popcountll(a) + __builtin_popcountll(b); }
  inline bool hasSingleBit() const {
    return (a && !b && (a & (a - 1ULL)) == 0) || (!a && b && (b & (b - 1ULL)) == 0);
  }
  inline bool intersects(const Bits128& o) const { return ((a & o.a) | (b & o.b)) != 0; }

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
    if (i < 64) a |= (1ULL << i);
    else if (i < 128) b |= (1ULL << (i - 64));
    else c |= (1ULL << (i - 128));
  }
  inline void clear(int i) {
    if (i < 64) a &= ~(1ULL << i);
    else if (i < 128) b &= ~(1ULL << (i - 64));
    else c &= ~(1ULL << (i - 128));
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
  inline bool hasSingleBit() const {
    const int nz = (a != 0) + (b != 0) + (c != 0);
    if (nz != 1) return false;
    const uint64_t x = a ? a : (b ? b : c);
    return (x & (x - 1ULL)) == 0;
  }
  inline bool intersects(const Bits192& o) const {
    return ((a & o.a) | (b & o.b) | (c & o.c)) != 0;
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
    while (it.any()) {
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
    int allSegCnt[4];
    for (int d = 0; d < 4; ++d) {
      const int lim = totalGlobalSegs[d];
      for (int s = 0; s < lim; ++s) segMap[s] = -1;
      int sc = 0;
      for (int i = 0; i < m_; ++i) {
        const int gSeg = allVerts[globalIds[perm[i]]].seg[d];
        if (segMap[gSeg] < 0) segMap[gSeg] = sc++;
      }
      allSegCnt[d] = sc;
    }

    int dirOrd[4] = {0, 1, 2, 3};
    std::sort(dirOrd, dirOrd + 4, [&](int a, int b) { return allSegCnt[a] < allSegCnt[b]; });

    for (int k = 0; k < 2; ++k) {
      const int d = dirOrd[k];
      const int lim = totalGlobalSegs[d];
      for (int s = 0; s < lim; ++s) segMap[s] = -1;
      segCount_[k] = 0;
      initActiveSeg_[k] = SegBits::zero();
      for (int i = 0; i < m_; ++i) {
        const int gSeg = allVerts[globalIds[perm[i]]].seg[d];
        int localSeg = segMap[gSeg];
        if (localSeg < 0) {
          localSeg = segCount_[k]++;
          segMap[gSeg] = localSeg;
          segMasks_[k][localSeg] = Bits::zero();
          initActiveSeg_[k].set(localSeg);
        }
        segMasks_[k][localSeg].set(i);
      }
    }

    for (int d = 0; d < 4; ++d) {
      const int lim = totalGlobalSegs[d];
      for (int s = 0; s < lim; ++s) segMap[s] = -1;
      Bits tmpSeg[kMaxSegs];
      int sc = 0;
      for (int i = 0; i < m_; ++i) {
        const int gSeg = allVerts[globalIds[perm[i]]].seg[d];
        int localSeg = segMap[gSeg];
        if (localSeg < 0) {
          localSeg = sc++;
          segMap[gSeg] = localSeg;
          tmpSeg[localSeg] = Bits::zero();
        }
        tmpSeg[localSeg].set(i);
      }
      for (int s = 0; s < sc; ++s) {
        Bits tmp = tmpSeg[s];
        while (tmp.any()) {
          const int u = tmp.lsb();
          tmp.clear(u);
          adj_[u] |= tmpSeg[s];
        }
      }
    }

    for (int i = 0; i < m_; ++i) {
      conflict_[i] = adj_[i];
      conflict_[i].clear(i);
      nonAdj_[i] = allBits_ & (~adj_[i]);
    }
  }

  void solveInto(CompOut& out) {
    best_ = computeWarmStartLowerBound();
    out.q = best_;
    out.off = g_poolUsed;
    out.count = 0;
    out.spilled = false;
    out.spill.clear();
    out_ = &out;

    // Pencarian tunggal BBMCX + 2 arah segmen terketat + rollback O(1) di static pool.
    if (recordSnapshots_) {
      expand<true>(0, allBits_, initActiveSeg_[0], initActiveSeg_[1]);
    } else {
      expand<false>(0, allBits_, initActiveSeg_[0], initActiveSeg_[1]);
    }
    out.q = best_;
  }

 private:
  int m_ = 0;
  bool recordSnapshots_ = false;
  Bits allBits_{};
  uint8_t coordR_[kMaxV];
  uint8_t coordC_[kMaxV];
  Bits adj_[kMaxV];
  Bits conflict_[kMaxV];
  Bits nonAdj_[kMaxV];
  Bits segMasks_[2][kMaxSegs];
  int segCount_[2];
  SegBits initActiveSeg_[2];

  uint8_t cur_[kMaxV];
  int best_ = 0;
  long long snapCounter_ = 0;
  CompOut* out_ = nullptr;

  int computeWarmStartLowerBound() const {
    const int segUB = std::min(segCount_[0], segCount_[1]);
    const int maxStarts = (m_ <= 84) ? 0 : 3;

    int bestSz = 0;
    uint8_t chosen[kMaxV];
    uint8_t bestChosen[kMaxV];

    auto runGreedy = [&](int forcedFirst) -> int {
      Bits rem = allBits_;
      int sz = 0;
      if (forcedFirst >= 0) {
        chosen[sz++] = static_cast<uint8_t>(forcedFirst);
        rem &= nonAdj_[forcedFirst];
      }
      while (rem.any()) {
        int bestV = -1;
        int bestDeg = kMaxV + 1;
        Bits it = rem;
        while (it.any()) {
          const int v = it.lsb();
          it.clear(v);
          const int d = (conflict_[v] & rem).popcount();
          if (d < bestDeg) {
            bestDeg = d;
            bestV = v;
            if (d == 0) break;
          }
        }
        chosen[sz++] = static_cast<uint8_t>(bestV);
        rem &= nonAdj_[bestV];
      }
      return sz;
    };

    bestSz = runGreedy(-1);
    if (bestSz >= segUB) return bestSz;
    if (m_ > 84) {
      for (int i = 0; i < bestSz; ++i) bestChosen[i] = chosen[i];
      const int lim = std::min(m_, maxStarts);
      for (int s = 0; s < lim; ++s) {
        const int sz = runGreedy(s);
        if (sz > bestSz) {
          bestSz = sz;
          for (int i = 0; i < sz; ++i) bestChosen[i] = chosen[i];
          if (bestSz >= segUB) return bestSz;
        }
      }
    }
    if (m_ <= 84 || bestSz == 0) return bestSz;

    uint8_t coverCnt[kMaxV];
    for (int i = 0; i < m_; ++i) coverCnt[i] = 0;
    for (int i = 0; i < bestSz; ++i) {
      Bits att = adj_[bestChosen[i]];
      while (att.any()) {
        const int u = att.lsb();
        att.clear(u);
        ++coverCnt[u];
      }
    }

    bool improved = true;
    while (improved && bestSz < segUB) {
      improved = false;
      for (int idx = 0; idx < bestSz; ++idx) {
        const int u = bestChosen[idx];
        Bits excl = Bits::zero();
        Bits nb = conflict_[u];
        while (nb.any()) {
          const int x = nb.lsb();
          nb.clear(x);
          if (coverCnt[x] == 1) excl.set(x);
        }
        if (excl.popcount() < 2) continue;

        int rx = -1, ry = -1;
        Bits it = excl;
        while (it.any()) {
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
          while (dec.any()) {
            const int w = dec.lsb();
            dec.clear(w);
            --coverCnt[w];
          }
          bestChosen[idx] = static_cast<uint8_t>(rx);
          bestChosen[bestSz++] = static_cast<uint8_t>(ry);
          Bits inc1 = adj_[rx];
          while (inc1.any()) {
            const int w = inc1.lsb();
            inc1.clear(w);
            ++coverCnt[w];
          }
          Bits inc2 = adj_[ry];
          while (inc2.any()) {
            const int w = inc2.lsb();
            inc2.clear(w);
            ++coverCnt[w];
          }
          Bits ext = excl & nonAdj_[rx] & nonAdj_[ry];
          while (ext.any()) {
            const int e = ext.lsb();
            bestChosen[bestSz++] = static_cast<uint8_t>(e);
            ext &= nonAdj_[e];
            Bits ince = adj_[e];
            while (ince.any()) {
              const int w = ince.lsb();
              ince.clear(w);
              ++coverCnt[w];
            }
          }
          improved = true;
          break;
        }
      }
    }
    return bestSz;
  }

  inline void resetBest(int newBest) {
    best_ = newBest;
    CompOut& out = *out_;
    out.q = newBest;
    out.count = 0;
    out.spilled = false;
    out.spill.clear();
    g_poolUsed = out.off;
  }

  void spillComponentPool() {
    CompOut& out = *out_;
    const int q = best_;
    const size_t stride = static_cast<size_t>(q) * 2;
    out.spill.reserve(out.count + 64);
    Cell buf[kMaxCells];
    for (size_t i = 0; i < out.count; ++i) {
      const uint8_t* ptr = g_pool + out.off + i * stride;
      for (int k = 0; k < q; ++k) {
        buf[k] = {static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1])};
      }
      out.spill.emplace_back(buf, buf + q);
    }
    g_poolUsed = out.off;
    out.spilled = true;
    out.count = 0;
  }

  template <bool Debug>
  inline void recordBoard(int placed) {
    if (placed > best_) resetBest(placed);
    CompOut& out = *out_;
    if constexpr (Debug) {
      if (++snapCounter_ <= 50 || snapCounter_ % kSnapshotEvery == 0) {
        Cell buf[kMaxCells];
        for (int i = 0; i < placed; ++i) buf[i] = {coordR_[cur_[i]], coordC_[cur_[i]]};
        snapshot(Board(buf, buf + placed), "optimal board " + std::to_string(snapCounter_) +
                                               ": " + std::to_string(placed) + " queens");
      }
    }
    const size_t stride = static_cast<size_t>(placed) * 2;
    if (__builtin_expect(!out.spilled, 1)) {
      if (__builtin_expect(g_poolUsed + stride <= kPoolCap, 1)) {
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
    Cell buf[kMaxCells];
    for (int i = 0; i < placed; ++i) buf[i] = {coordR_[cur_[i]], coordC_[cur_[i]]};
    out.spill.emplace_back(buf, buf + placed);
  }

  int evalSegCover(int dir, const Bits& P, SegBits alive, int need,
                   SegBits& outAlive, Bits& bestU, int& bestUSize) const {
    Bits activeInter[kMaxSegs];
    uint8_t activeSize[kMaxSegs];
    SegBits kept = SegBits::zero();
    int cnt = 0;

    while (alive.any()) {
      const int s = alive.lsb();
      alive.clear(s);
      const Bits inter = segMasks_[dir][s] & P;
      if (inter.any()) {
        kept.set(s);
        const int sz = inter.popcount();
        if (dir == 0 && sz == 1) {
          const int v = inter.lsb();
          if (!conflict_[v].intersects(P)) return v;
        }
        activeInter[cnt] = inter;
        activeSize[cnt] = static_cast<uint8_t>(sz);
        ++cnt;
      }
    }
    if (cnt < need) return -1;
    outAlive = kept;

    const int take = cnt - need + 1;
    if (take == 1) {
      int bi = 0;
      for (int i = 1; i < cnt; ++i) {
        if (activeSize[i] < activeSize[bi]) bi = i;
      }
      if (activeSize[bi] < bestUSize) {
        bestU = activeInter[bi];
        bestUSize = activeSize[bi];
      }
      return -2;
    }

    uint8_t ord[kMaxSegs];
    for (int i = 0; i < cnt; ++i) ord[i] = static_cast<uint8_t>(i);
    Bits u = Bits::zero();
    int uSize = 0;
    for (int t = 0; t < take; ++t) {
      int minPos = t;
      for (int j = t + 1; j < cnt; ++j) {
        if (activeSize[ord[j]] < activeSize[ord[minPos]]) minPos = j;
      }
      std::swap(ord[t], ord[minPos]);
      uSize += activeSize[ord[t]];
      if (uSize >= bestUSize) return -2;
      u |= activeInter[ord[t]];
    }
    bestU = u;
    bestUSize = uSize;
    return -2;
  }

  // Batas atas clique cover BBMCX dengan recoloring 1-simpul (Tomita/Segundo).
  bool runBbmcx(const Bits& P, int need, Bits& bestU, int& bestUSize) const {
    const int kMin = need - 1;
    Bits U = P;
    Bits C[kMaxV];
    int numColors = 0;
    while (numColors < kMin && U.any()) {
      Bits Q = U;
      Bits cls = Bits::zero();
      while (Q.any()) {
        const int v = Q.lsb();
        cls.set(v);
        U.clear(v);
        Q &= conflict_[v];
      }
      C[numColors++] = cls;
    }
    if (U.empty()) return false;

    Bits unabsorbed = Bits::zero();
    int unabsCnt = 0;
    Bits remU = U;
    while (remU.any()) {
      const int v = remU.lsb();
      remU.clear(v);
      bool absorbed = false;
      for (int k1 = 0; k1 < numColors; ++k1) {
        const Bits bad = C[k1] & nonAdj_[v];
        if (bad.empty()) {
          C[k1].set(v);
          absorbed = true;
          break;
        }
        if (bad.hasSingleBit()) {
          const int w = bad.lsb();
          for (int k2 = 0; k2 < numColors; ++k2) {
            if (k2 == k1) continue;
            if (!C[k2].intersects(nonAdj_[w])) {
              C[k1].clear(w);
              C[k1].set(v);
              C[k2].set(w);
              absorbed = true;
              break;
            }
          }
          if (absorbed) break;
        }
      }
      if (!absorbed) {
        unabsorbed.set(v);
        if (++unabsCnt >= bestUSize) return true;
      }
    }
    if (unabsCnt == 0) return false;
    bestU = unabsorbed;
    bestUSize = unabsCnt;
    return true;
  }

  template <bool Debug>
  void expand(int placed, Bits P, SegBits activeRow, SegBits activeCol) {
    if (P.empty()) {
      if (placed >= best_) recordBoard<Debug>(placed);
      return;
    }
    if (placed >= best_) resetBest(placed + 1);

    int need = best_ - placed;
    const int pCnt = P.popcount();
    if (pCnt < need) return;

    if (need == 1) {
      Bits scan = P;
      while (scan.any()) {
        const int v = scan.lsb();
        scan.clear(v);
        if (scan.intersects(nonAdj_[v])) {
          resetBest(placed + 2);
          need = 2;
          break;
        }
      }
      if (need == 1) {
        Bits emit = P;
        while (emit.any()) {
          const int v = emit.lsb();
          emit.clear(v);
          cur_[placed] = static_cast<uint8_t>(v);
          recordBoard<Debug>(placed + 1);
        }
        return;
      }
      if (pCnt < 2) return;
    }

    if (pCnt == 2) {
      const int u = P.lsb();
      Bits tmp = P;
      tmp.clear(u);
      const int v = tmp.lsb();
      if (nonAdj_[u].test(v)) {
        cur_[placed] = static_cast<uint8_t>(u);
        cur_[placed + 1] = static_cast<uint8_t>(v);
        recordBoard<Debug>(placed + 2);
      }
      return;
    }

    Bits bestU = P;
    int bestUSize = pCnt;
    SegBits nextRow = activeRow;
    SegBits nextCol = activeCol;

    const int r0 = evalSegCover(0, P, activeRow, need, nextRow, bestU, bestUSize);
    if (r0 == -1) return;
    if (r0 >= 0) {
      cur_[placed] = static_cast<uint8_t>(r0);
      P.clear(r0);
      expand<Debug>(placed + 1, P, activeRow, activeCol);
      return;
    }
    if (bestUSize == 1) {
      const int v = bestU.lsb();
      cur_[placed] = static_cast<uint8_t>(v);
      expand<Debug>(placed + 1, P & nonAdj_[v], nextRow, activeCol);
      return;
    }

    const int r1 = evalSegCover(1, P, activeCol, need, nextCol, bestU, bestUSize);
    if (r1 == -1) return;
    if (bestUSize == 1) {
      const int v = bestU.lsb();
      cur_[placed] = static_cast<uint8_t>(v);
      expand<Debug>(placed + 1, P & nonAdj_[v], nextRow, nextCol);
      return;
    }

    if (!runBbmcx(P, need, bestU, bestUSize)) return;

    Bits remP = P;
    int remPCnt = pCnt;
    while (bestU.any()) {
      if (placed + remPCnt < best_) break;
      const int v = bestU.lsb();
      bestU.clear(v);
      remP.clear(v);
      --remPCnt;
      const Bits nextP = remP & nonAdj_[v];
      if (placed + 1 + nextP.popcount() < best_) continue;
      cur_[placed] = static_cast<uint8_t>(v);
      expand<Debug>(placed + 1, nextP, nextRow, nextCol);
    }
  }
};

inline void applyD4(int k, const uint8_t* src, uint8_t* dst, int n) {
  const int m = n - 1;
  switch (k) {
    case 0: for (int r = 0; r < n; ++r) dst[r] = src[r]; break;
    case 1: for (int r = 0; r < n; ++r) dst[r] = static_cast<uint8_t>(m - src[r]); break;
    case 2: for (int r = 0; r < n; ++r) dst[m - r] = src[r]; break;
    case 3: for (int r = 0; r < n; ++r) dst[m - r] = static_cast<uint8_t>(m - src[r]); break;
    case 4: for (int r = 0; r < n; ++r) dst[src[r]] = static_cast<uint8_t>(r); break;
    case 5: for (int r = 0; r < n; ++r) dst[src[r]] = static_cast<uint8_t>(m - r); break;
    case 6: for (int r = 0; r < n; ++r) dst[m - src[r]] = static_cast<uint8_t>(r); break;
    default: for (int r = 0; r < n; ++r) dst[m - src[r]] = static_cast<uint8_t>(m - r); break;
  }
}

inline int cmpBoard(const uint8_t* a, const uint8_t* b, int n) {
  for (int r = 0; r < n; ++r) {
    if (a[r] != b[r]) return a[r] < b[r] ? -1 : 1;
  }
  return 0;
}

class NormalWalledD4 {
 public:
  explicit NormalWalledD4(int n) : n_(n), m_(n - 1), full_((1u << n) - 1u) {}

  std::vector<Board> solve() {
    std::vector<Fundamental> spill;
    endRow_ = n_ - 2;
    sideBits_ = 1u | (1u << m_);
    fundCount_ = 0;
    totalSols_ = 0;

    rowBit_[0] = 1u;
    lastMask_ = full_;
    for (int c1 = 2; c1 < n_; ++c1) {
      keyCol_ = c1;
      rowBit_[1] = 1u << c1;
      for (int r = 2; r < n_; ++r) rowMask_[r] = (r < c1) ? (full_ & ~2u) : full_;
      const uint32_t b0 = 1u;
      const uint32_t b1 = 1u << c1;
      dfsCorner(2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1, spill);
    }

    const uint32_t noSides = full_ & ~sideBits_;
    const int maxC0 = (n_ - 2) >> 1;
    for (int c0 = 1; c0 <= maxC0; ++c0) {
      const uint32_t b0 = 1u << c0;
      keyCol_ = c0;
      sideDeadline_ = n_ - c0;
      rowBit_[0] = b0;
      for (int r = 1; r < n_ - 1; ++r) {
        rowMask_[r] = (r < c0 || r >= n_ - c0) ? noSides : full_;
      }
      lastMask_ = ((1u << (n_ - 2 * c0)) - 1u) << c0;
      rowMask_[n_ - 1] = lastMask_;
      dfsInterior(1, b0, b0 << 1, b0 >> 1, spill);
    }

    std::vector<Board> out;
    out.reserve(totalSols_);
    const bool debug = snapshotsEnabled();
    const int n = n_;
    const int m = m_;
    Cell buf[kMaxN];
    uint8_t tmp[kMaxN];

    auto emit = [&](const Fundamental& f) {
      const uint8_t* src = f.cols;
      if (f.mask == 0xFFu) {
        for (int r = 0; r < n; ++r) buf[r] = {r, src[r]};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[r] = {r, m - src[r]};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - r] = {m - r, src[r]};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - r] = {m - r, m - src[r]};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[src[r]] = {src[r], r};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[src[r]] = {src[r], m - r};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - src[r]] = {m - src[r], r};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - src[r]] = {m - src[r], m - r};
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
      } else {
        for (int k = 0; k < 8; ++k) {
          if (!((f.mask >> k) & 1u)) continue;
          applyD4(k, src, tmp, n);
          for (int r = 0; r < n; ++r) buf[r] = {r, tmp[r]};
          out.emplace_back(buf, buf + n);
          if (__builtin_expect(debug, 0)) snapshot(out.back(), "board " + std::to_string(out.size()));
        }
      }
    };
    for (int i = 0; i < fundCount_; ++i) emit(g_fundBuf[i]);
    for (const auto& f : spill) emit(f);
    return out;
  }

 private:
  int n_;
  int m_;
  uint32_t full_;
  uint32_t rowMask_[kMaxN];
  uint32_t rowBit_[kMaxN];
  uint32_t sideBits_ = 0;
  uint32_t lastMask_ = 0;
  int endRow_ = 0;
  int keyCol_ = 0;
  int sideDeadline_ = 0;
  int fundCount_ = 0;
  size_t totalSols_ = 0;

  inline void storeDecoded(uint8_t mask, int orbitSize, std::vector<Fundamental>& spill) {
    Fundamental* dst = (__builtin_expect(fundCount_ < kFundCap, 1))
                           ? &g_fundBuf[fundCount_++]
                           : (spill.emplace_back(), &spill.back());
    for (int r = 0; r < n_; ++r) dst->cols[r] = static_cast<uint8_t>(__builtin_ctz(rowBit_[r]));
    dst->mask = mask;
    totalSols_ += static_cast<size_t>(orbitSize);
  }

  inline void storeCols(const uint8_t* cols, uint8_t mask, int orbitSize,
                        std::vector<Fundamental>& spill) {
    Fundamental* dst = (__builtin_expect(fundCount_ < kFundCap, 1))
                           ? &g_fundBuf[fundCount_++]
                           : (spill.emplace_back(), &spill.back());
    for (int r = 0; r < n_; ++r) dst->cols[r] = cols[r];
    dst->mask = mask;
    totalSols_ += static_cast<size_t>(orbitSize);
  }

  __attribute__((noinline)) void onCornerLeaf(std::vector<Fundamental>& spill) {
    const int c1 = keyCol_;
    if (rowBit_[c1] != 2u) {
      storeDecoded(0xFFu, 8, spill);
      return;
    }
    uint8_t cols[kMaxN], inv[kMaxN];
    for (int r = 0; r < n_; ++r) {
      const uint8_t c = static_cast<uint8_t>(__builtin_ctz(rowBit_[r]));
      cols[r] = c;
      inv[c] = static_cast<uint8_t>(r);
    }
    const int cmp = cmpBoard(cols, inv, n_);
    if (cmp > 0) return;
    storeCols(cols, cmp == 0 ? 0x69u : 0xFFu, cmp == 0 ? 4 : 8, spill);
  }

  __attribute__((noinline)) void onInteriorLeaf(std::vector<Fundamental>& spill) {
    const int c0 = keyCol_;
    const uint32_t tieBot = (1u << c0) | (1u << (m_ - c0));
    if (((rowBit_[m_] & tieBot) | ((rowBit_[c0] | rowBit_[m_ - c0]) & sideBits_)) == 0u) {
      storeDecoded(0xFFu, 8, spill);
      return;
    }
    uint8_t imgs[8][kMaxN];
    for (int r = 0; r < n_; ++r) imgs[0][r] = static_cast<uint8_t>(__builtin_ctz(rowBit_[r]));
    for (int k = 1; k < 8; ++k) {
      applyD4(k, imgs[0], imgs[k], n_);
      if (cmpBoard(imgs[k], imgs[0], n_) < 0) return;
    }
    uint8_t mask = 1u;
    int orbitSize = 1;
    for (int k = 1; k < 8; ++k) {
      bool dup = false;
      for (int j = 0; j < k; ++j) {
        if (((mask >> j) & 1u) && cmpBoard(imgs[k], imgs[j], n_) == 0) {
          dup = true;
          break;
        }
      }
      if (!dup) {
        mask |= static_cast<uint8_t>(1u << k);
        ++orbitSize;
      }
    }
    storeCols(imgs[0], mask, orbitSize, spill);
  }

  void dfsCorner(int row, uint32_t col, uint32_t d1, uint32_t d2,
                 std::vector<Fundamental>& spill) {
    uint32_t avail = rowMask_[row] & ~(col | d1 | d2);
    if (row == endRow_) {
      if (!avail) return;
      const uint32_t lastBase = lastMask_ & ~(col | (d1 << 1) | (d2 >> 1));
      if (!lastBase) return;
      if ((lastBase & (lastBase - 1u)) == 0u) {
        const uint32_t b = avail & ~(lastBase | (lastBase << 1) | (lastBase >> 1));
        if (b) {
          rowBit_[row] = b;
          rowBit_[row + 1] = lastBase;
          onCornerLeaf(spill);
        }
        return;
      }
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last = lastBase & ~(b | (b << 1) | (b >> 1));
        if (last) {
          rowBit_[row] = b;
          rowBit_[row + 1] = last;
          onCornerLeaf(spill);
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      rowBit_[row] = b;
      dfsCorner(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1, spill);
    }
  }

  void dfsInterior(int row, uint32_t col, uint32_t d1, uint32_t d2,
                   std::vector<Fundamental>& spill) {
    uint32_t avail = rowMask_[row] & ~(col | d1 | d2);
    if (!avail) return;
    if (row >= sideDeadline_ - 2) {
      if (row == sideDeadline_ - 2) {
        if ((col & sideBits_) == 0u) {
          avail &= sideBits_;
          if (!avail) return;
        }
      } else if (row == sideDeadline_ - 1) {
        const uint32_t miss = sideBits_ & ~col;
        if (miss) {
          if (miss == sideBits_) return;
          avail &= miss;
          if (!avail) return;
        }
      }
    }
    if (row == endRow_) {
      const uint32_t lastBase = lastMask_ & ~(col | (d1 << 1) | (d2 >> 1));
      if (!lastBase) return;
      if ((lastBase & (lastBase - 1u)) == 0u) {
        const uint32_t b = avail & ~(lastBase | (lastBase << 1) | (lastBase >> 1));
        if (b) {
          rowBit_[row] = b;
          rowBit_[row + 1] = lastBase;
          onInteriorLeaf(spill);
        }
        return;
      }
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last = lastBase & ~(b | (b << 1) | (b >> 1));
        if (last) {
          rowBit_[row] = b;
          rowBit_[row + 1] = last;
          onInteriorLeaf(spill);
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      rowBit_[row] = b;
      dfsInterior(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1, spill);
    }
  }
};

std::vector<Board> solveWalledImpl(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > kMaxN || static_cast<int>(grid.size()) != n) return {};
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
    return NormalWalledD4(n).solve();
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
      if (id >= 0) runBuf[len++] = id;
      else if (len > 0) { flushRun(0, len); len = 0; }
    }
    flushRun(0, len);
  }

  for (int c = 0; c < n; ++c) {
    int len = 0;
    for (int r = 0; r < n; ++r) {
      const int id = cellId[r * n + c];
      if (id >= 0) runBuf[len++] = id;
      else if (len > 0) { flushRun(1, len); len = 0; }
    }
    flushRun(1, len);
  }

  for (int diff = -(n - 1); diff <= n - 1; ++diff) {
    int r = diff >= 0 ? diff : 0;
    int c = diff >= 0 ? 0 : -diff;
    int len = 0;
    while (r < n && c < n) {
      const int id = cellId[r * n + c];
      if (id >= 0) runBuf[len++] = id;
      else if (len > 0) { flushRun(2, len); len = 0; }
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
      if (id >= 0) runBuf[len++] = id;
      else if (len > 0) { flushRun(3, len); len = 0; }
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
  while (unvisited.any()) {
    const int start = unvisited.lsb();
    unvisited.clear(start);
    Bits192 comp = Bits192::zero();
    comp.set(start);
    Bits192 frontier = globalAdj[start] & unvisited;
    while (frontier.any()) {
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
    while (it.any()) {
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
    while (it.any()) {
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
  Cell buf[kMaxCells];

  if (numComps == 1 && forcedCount == 0 && !outs[0].spilled) {
    const size_t q = static_cast<size_t>(outs[0].q);
    const uint8_t* ptr = g_pool + outs[0].off;
    for (size_t t = 0; t < outs[0].count; ++t, ptr += 2 * q) {
      for (size_t k = 0; k < q; ++k) {
        buf[k] = {static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1])};
      }
      result.emplace_back(buf, buf + q);
    }
    return result;
  }

  for (int k = 0; k < forcedCount; ++k) {
    buf[k] = {static_cast<int>(forcedR[k]), static_cast<int>(forcedC[k])};
  }

  size_t idx[kMaxCells]{};
  for (size_t t = 0; t < totalBoards; ++t) {
    size_t pos = static_cast<size_t>(forcedCount);
    for (int i = 0; i < numComps; ++i) {
      if (outs[i].spilled) {
        const Board& sb = outs[i].spill[idx[i]];
        for (const auto& cell : sb) buf[pos++] = cell;
      } else {
        const size_t q = static_cast<size_t>(outs[i].q);
        const uint8_t* ptr = g_pool + outs[i].off + idx[i] * 2 * q;
        for (size_t k = 0; k < q; ++k) {
          buf[pos++] = {static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1])};
        }
      }
    }
    result.emplace_back(buf, buf + totalQueens);
    if (__builtin_expect(debug && !snapInside &&
                             (result.size() <= 50 || result.size() % kSnapshotEvery == 0),
                         0)) {
      snapshot(result.back(), "optimal board " + std::to_string(result.size()) + " (" +
                                  std::to_string(totalQueens) + " queens)");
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
