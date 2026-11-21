#include <algorithm>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Cell = std::pair<int, int>;
using Board = std::vector<Cell>;

constexpr int kMaxCells = 192;
constexpr size_t kPoolCap = 1u << 22;
constexpr size_t kHalfCap = 1u << 18;
constexpr int kSnapEvery = 500;

uint8_t g_pool[kPoolCap];
size_t g_poolUsed = 0;
uint8_t g_half[kHalfCap];

template <int W>
struct Bits {
  uint64_t w[W];
  static Bits zero() {
    Bits b;
    for (int i = 0; i < W; ++i) b.w[i] = 0;
    return b;
  }
  bool empty() const {
    uint64_t o = 0;
    for (int i = 0; i < W; ++i) o |= w[i];
    return o == 0;
  }
  bool any() const { return !empty(); }
  void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  void clear(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
  bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
  int lsb() const {
    for (int i = 0; i < W; ++i)
      if (w[i]) return i * 64 + __builtin_ctzll(w[i]);
    return -1;
  }
  int count() const {
    int c = 0;
    for (int i = 0; i < W; ++i) c += __builtin_popcountll(w[i]);
    return c;
  }
  Bits operator&(const Bits& o) const {
    Bits r;
    for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
    return r;
  }
  Bits operator|(const Bits& o) const {
    Bits r;
    for (int i = 0; i < W; ++i) r.w[i] = w[i] | o.w[i];
    return r;
  }
  Bits andNot(const Bits& o) const {
    Bits r;
    for (int i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i];
    return r;
  }
  Bits& operator|=(const Bits& o) {
    for (int i = 0; i < W; ++i) w[i] |= o.w[i];
    return *this;
  }
  bool operator==(const Bits& o) const {
    for (int i = 0; i < W; ++i)
      if (w[i] != o.w[i]) return false;
    return true;
  }
};

struct Graph {
  int V = 0;
  uint8_t r[kMaxCells];
  uint8_t c[kMaxCells];
  int segOf[4][kMaxCells];
  int segCount[4] = {0, 0, 0, 0};
};

struct CompOut {
  int q = 0;
  size_t off = 0;
  size_t count = 0;
};

template <int W>
class CompSolver {
  using B = Bits<W>;
  static constexpr int kV = W * 64;

 public:
  CompSolver(const Graph& g, const int* gids, int m, bool snap) : m_(m), snap_(snap) {
    all_ = B::zero();
    for (int i = 0; i < m_; ++i) {
      all_.set(i);
      R_[i] = g.r[gids[i]];
      C_[i] = g.c[gids[i]];
      adj_[i] = B::zero();
      adj_[i].set(i);
    }
    int mp[kMaxCells];
    for (int d = 0; d < 4; ++d) {
      for (int s = 0; s < g.segCount[d]; ++s) mp[s] = -1;
      segCnt_[d] = 0;
      for (int i = 0; i < m_; ++i) {
        const int s = g.segOf[d][gids[i]];
        if (mp[s] < 0) {
          mp[s] = segCnt_[d]++;
          segMask_[d][mp[s]] = B::zero();
        }
        segMask_[d][mp[s]].set(i);
      }
      for (int s = 0; s < segCnt_[d]; ++s) {
        B t = segMask_[d][s];
        while (!t.empty()) {
          const int u = t.lsb();
          t.clear(u);
          adj_[u] |= segMask_[d][s];
        }
      }
    }
    for (int i = 0; i < m_; ++i) nonAdj_[i] = all_.andNot(adj_[i]);
  }

  int alpha() {
    best_ = greedy();
    ub_ = buildCover(all_, 0);
    if (best_ < ub_) {
      enum_ = false;
      target_ = best_ + 1;
      stop_ = false;
      dfs(0, all_);
    }
    return best_;
  }

  size_t enumerate() {
    enum_ = true;
    target_ = best_;
    stop_ = false;
    count_ = 0;
    dfs(0, all_);
    return count_;
  }

 private:
  int m_;
  bool snap_;
  B all_;
  uint8_t R_[kV], C_[kV];
  B adj_[kV], nonAdj_[kV];
  B segMask_[4][kV];
  int segCnt_[4];
  B cl_[kV];
  int csz_[kV];
  uint8_t cur_[kV];
  int best_ = 0, ub_ = 0, target_ = 0;
  bool enum_ = false, stop_ = false;
  size_t count_ = 0;
  long long snapN_ = 0;

  int greedy() const {
    B rem = all_;
    int sz = 0;
    while (!rem.empty()) {
      int bv = -1, bd = 1 << 30;
      B it = rem;
      while (!it.empty()) {
        const int v = it.lsb();
        it.clear(v);
        const int d = (adj_[v] & rem).count();
        if (d < bd) {
          bd = d;
          bv = v;
        }
      }
      ++sz;
      rem = rem & nonAdj_[bv];
    }
    return sz;
  }

  int buildCover(const B& P, int need) {
    int sK = 1 << 30, bd = 0;
    for (int d = 0; d < 4; ++d) {
      int cnt = 0;
      for (int s = 0; s < segCnt_[d]; ++s)
        if ((segMask_[d][s] & P).any()) ++cnt;
      if (cnt < sK) {
        sK = cnt;
        bd = d;
      }
    }
    if (sK < need) return -1;
    int gK = 0;
    B rem = P;
    while (!rem.empty()) {
      B av = rem, cl = B::zero();
      while (!av.empty()) {
        const int v = av.lsb();
        av.clear(v);
        rem.clear(v);
        cl.set(v);
        av = av & adj_[v];
      }
      cl_[gK++] = cl;
    }
    if (gK < need) return -1;
    int K = gK;
    if (sK < gK) {
      K = 0;
      for (int s = 0; s < segCnt_[bd]; ++s) {
        const B in = segMask_[bd][s] & P;
        if (in.any()) cl_[K++] = in;
      }
    }
    for (int i = 0; i < K; ++i) csz_[i] = cl_[i].count();
    return K;
  }

  void leaf(int placed) {
    if (!enum_) {
      if (placed > best_) {
        best_ = placed;
        target_ = best_ + 1;
        if (best_ >= ub_) stop_ = true;
      }
    } else if (placed == target_) {
      record(placed);
    }
  }

  void record(int placed) {
    const size_t stride = static_cast<size_t>(placed) * 2;
    if (g_poolUsed + stride > kPoolCap) {
      stop_ = true; 
      return;
    }
    uint8_t* d = g_pool + g_poolUsed;
    for (int i = 0; i < placed; ++i) {
      d[2 * i] = R_[cur_[i]];
      d[2 * i + 1] = C_[cur_[i]];
    }
    g_poolUsed += stride;
    ++count_;
    if (snap_ && (++snapN_ <= 50 || snapN_ % kSnapEvery == 0)) {
      Board b;
      b.reserve(static_cast<size_t>(placed));
      for (int i = 0; i < placed; ++i) b.emplace_back(R_[cur_[i]], C_[cur_[i]]);
      snapshot(b, "optimal board " + std::to_string(snapN_) + ": " + std::to_string(placed) + " queens");
    }
  }

  void dfs(int placed, B P) {
    if (stop_) return;
    for (;;) {
      if (P.empty()) {
        leaf(placed);
        return;
      }
      bool ch = false;
      B it = P;
      while (!it.empty()) {
        const int v = it.lsb();
        it.clear(v);
        if (!P.test(v)) continue;
        if ((adj_[v] & P).count() == 1) {
          cur_[placed++] = static_cast<uint8_t>(v);
          P = P & nonAdj_[v];
          ch = true;
        }
      }
      if (!ch) break;
    }

    const int need = target_ - placed;
    if (P.count() < need) return;
    const int K = buildCover(P, need);
    if (K < 0) return;

    if (K == need) {
      int bi = 0;
      for (int i = 1; i < K; ++i)
        if (csz_[i] < csz_[bi]) bi = i;
      B cl = cl_[bi];
      while (!cl.empty()) {
        const int v = cl.lsb();
        cl.clear(v);
        cur_[placed] = static_cast<uint8_t>(v);
        dfs(placed + 1, P & nonAdj_[v]);
        if (stop_) return;
      }
      return;
    }

    constexpr int kBucket = 16;
    int head[kBucket + 1];
    int nxt[kV];
    for (int b = 0; b <= kBucket; ++b) head[b] = -1;
    int maxSz = 1;
    for (int i = 0; i < K; ++i) {
      const int s = csz_[i] > kBucket ? kBucket : csz_[i];
      if (s > maxSz) maxSz = s;
      nxt[i] = head[s];
      head[s] = i;
    }
    uint8_t order[kV], bound[kV];
    int mo = 0, color = 0;
    for (int s = maxSz; s >= 1; --s) {
      for (int idx = head[s]; idx != -1; idx = nxt[idx]) {
        ++color;
        B cl = cl_[idx];
        while (!cl.empty()) {
          const int v = cl.lsb();
          cl.clear(v);
          order[mo] = static_cast<uint8_t>(v);
          bound[mo] = static_cast<uint8_t>(color);
          ++mo;
        }
      }
    }
    B prefix = P;
    for (int i = mo - 1; i >= 0; --i) {
      if (placed + static_cast<int>(bound[i]) < target_) break;
      const int v = order[i];
      prefix.clear(v);
      cur_[placed] = static_cast<uint8_t>(v);
      dfs(placed + 1, prefix & nonAdj_[v]);
      if (stop_) return;
    }
  }
};

template <int W>
void solveComp(const Graph& g, const int* gids, int m, bool snap, CompOut& out) {
  CompSolver<W> s(g, gids, m, snap);
  out.q = s.alpha();
  out.off = g_poolUsed;
  out.count = s.enumerate();
}

class MirrorBoards {
 public:
  explicit MirrorBoards(int n) : n_(n), all_((1u << n) - 1u) {}
  std::vector<Board> run() {
    const int half = n_ >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t b = 1u << c0;
      cur_[0] = c0;
      dfs(1, b, b << 1, b >> 1);
    }
    if (n_ & 1) {
      const uint32_t b = 1u << half;
      cur_[0] = half;
      const uint32_t dl = b << 1, dr = b >> 1;
      uint32_t av = ((1u << half) - 1u) & ~(b | dl | dr);
      while (av) {
        const uint32_t b1 = av & (~av + 1u);
        av ^= b1;
        cur_[1] = __builtin_ctz(b1);
        dfs(2, b | b1, (dl | b1) << 1, (dr | b1) >> 1);
      }
    }
    std::vector<Board> out;
    out.reserve(count_ * 2);
    const size_t n = static_cast<size_t>(n_);
    const bool dbg = snapshotsEnabled();
    for (size_t i = 0; i < count_; ++i) {
      const uint8_t* s = g_half + i * n;
      out.emplace_back();
      Board& a = out.back();
      a.reserve(n);
      for (int r = 0; r < n_; ++r) a.emplace_back(r, static_cast<int>(s[r]));
      out.emplace_back();
      Board& m = out.back();
      m.reserve(n);
      for (int r = 0; r < n_; ++r) m.emplace_back(r, n_ - 1 - static_cast<int>(s[r]));
      if (dbg) {
        snapshot(out[out.size() - 2], "board " + std::to_string(out.size() - 1));
        snapshot(out.back(), "board " + std::to_string(out.size()) + " (mirror)");
      }
    }
    return out;
  }

 private:
  int n_;
  uint32_t all_;
  int cur_[32]{};
  size_t count_ = 0;
  void dfs(int row, uint32_t cols, uint32_t dl, uint32_t dr) {
    uint32_t av = all_ & ~(cols | dl | dr);
    if (row == n_ - 1) {
      if (av) {
        cur_[row] = __builtin_ctz(av);
        uint8_t* d = g_half + count_ * static_cast<size_t>(n_);
        for (int r = 0; r < n_; ++r) d[r] = static_cast<uint8_t>(cur_[r]);
        ++count_;
      }
      return;
    }
    while (av) {
      const uint32_t b = av & (~av + 1u);
      av ^= b;
      cur_[row] = __builtin_ctz(b);
      dfs(row + 1, cols | b, (dl | b) << 1, (dr | b) >> 1);
    }
  }
};

std::vector<Board> solveWalledImpl(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) != n || n * n > kMaxCells) return {};
  for (int r = 0; r < n; ++r)
    if (static_cast<int>(grid[r].size()) != n) return {};

  int cellId[kMaxCells];
  Graph g;
  int walls = 0;
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'W') {
        cellId[r * n + c] = -1;
        ++walls;
      } else {
        cellId[r * n + c] = g.V;
        g.r[g.V] = static_cast<uint8_t>(r);
        g.c[g.V] = static_cast<uint8_t>(c);
        ++g.V;
      }
    }
  }
  if (g.V == 0) {
    std::vector<Board> out(1);
    NQ_SNAPSHOT(out[0], "empty optimal board (all walls)");
    return out;
  }
  if (walls == 0 && n >= 4 && n <= 12) return MirrorBoards(n).run();

  g_poolUsed = 0;

  auto scan = [&](int d, int r0, int c0, int dr, int dc) {
    int buf[32];
    int len = 0;
    auto flush = [&]() {
      if (!len) return;
      const int sid = g.segCount[d]++;
      for (int k = 0; k < len; ++k) g.segOf[d][buf[k]] = sid;
      len = 0;
    };
    for (int r = r0, c = c0; r >= 0 && r < n && c >= 0 && c < n; r += dr, c += dc) {
      const int id = cellId[r * n + c];
      if (id >= 0) buf[len++] = id;
      else flush();
    }
    flush();
  };
  for (int r = 0; r < n; ++r) scan(0, r, 0, 0, 1);
  for (int c = 0; c < n; ++c) scan(1, 0, c, 1, 0);
  for (int c = 0; c < n; ++c) scan(2, 0, c, 1, 1);
  for (int r = 1; r < n; ++r) scan(2, r, 0, 1, 1);
  for (int c = 0; c < n; ++c) scan(3, 0, c, 1, -1);
  for (int r = 1; r < n; ++r) scan(3, r, n - 1, 1, -1);

  using G3 = Bits<3>;
  static G3 segM[4][kMaxCells]; 
  G3 adjG[kMaxCells];
  for (int d = 0; d < 4; ++d)
    for (int s = 0; s < g.segCount[d]; ++s) segM[d][s] = G3::zero();
  for (int v = 0; v < g.V; ++v) {
    adjG[v] = G3::zero();
    for (int d = 0; d < 4; ++d) segM[d][g.segOf[d][v]].set(v);
  }
  for (int v = 0; v < g.V; ++v)
    for (int d = 0; d < 4; ++d) adjG[v] |= segM[d][g.segOf[d][v]];

  uint8_t forcedR[kMaxCells], forcedC[kMaxCells];
  int forced = 0;
  static int compIds[kMaxCells]; 
  int compStart[kMaxCells + 1];
  int nc = 0, used = 0;
  G3 unv = G3::zero();
  for (int v = 0; v < g.V; ++v) unv.set(v);
  while (!unv.empty()) {
    const int s = unv.lsb();
    unv.clear(s);
    G3 comp = G3::zero();
    comp.set(s);
    G3 fr = adjG[s] & unv;
    while (!fr.empty()) {
      const int u = fr.lsb();
      fr.clear(u);
      unv.clear(u);
      comp.set(u);
      fr = fr | (adjG[u] & unv);
    }
    if (comp.count() == 1) {
      forcedR[forced] = g.r[s];
      forcedC[forced] = g.c[s];
      ++forced;
      continue;
    }
    compStart[nc++] = used;
    G3 t = comp;
    while (!t.empty()) {
      const int u = t.lsb();
      t.clear(u);
      compIds[used++] = u;
    }
  }
  compStart[nc] = used;

  const bool debug = snapshotsEnabled();
  CompOut outs[kMaxCells];
  for (int i = 0; i < nc; ++i) {
    const int m = compStart[i + 1] - compStart[i];
    const int* ids = compIds + compStart[i];
    const bool snap = debug && nc == 1 && forced == 0;
    if (m <= 64) solveComp<1>(g, ids, m, snap, outs[i]);
    else if (m <= 128) solveComp<2>(g, ids, m, snap, outs[i]);
    else solveComp<3>(g, ids, m, snap, outs[i]);
  }

  size_t total = 1, totalQ = static_cast<size_t>(forced);
  for (int i = 0; i < nc; ++i) {
    total *= outs[i].count;
    totalQ += static_cast<size_t>(outs[i].q);
  }
  std::vector<Board> result;
  result.reserve(total);
  size_t idx[kMaxCells] = {0};
  for (size_t t = 0; t < total; ++t) {
    result.emplace_back();
    Board& b = result.back();
    b.reserve(totalQ);
    for (int k = 0; k < forced; ++k) b.emplace_back(forcedR[k], forcedC[k]);
    for (int i = 0; i < nc; ++i) {
      const size_t q = static_cast<size_t>(outs[i].q);
      const uint8_t* p = g_pool + outs[i].off + idx[i] * 2 * q;
      for (size_t k = 0; k < q; ++k) b.emplace_back(p[2 * k], p[2 * k + 1]);
    }
    if (debug && !(nc == 1 && forced == 0) && (result.size() <= 50 || result.size() % kSnapEvery == 0))
      snapshot(b, "optimal board " + std::to_string(result.size()) + ": " + std::to_string(b.size()) + " queens");
    for (int i = nc - 1; i >= 0; --i) {
      if (++idx[i] < outs[i].count) break;
      idx[i] = 0;
    }
  }
  return result;
}

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  return solveWalledImpl(n, grid);
}