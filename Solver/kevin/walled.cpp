#include <cstdint>
#include "nqueens.h"

namespace {

using SolList = std::vector<std::vector<std::pair<int, int>>>;

struct WalledRowSearch {
  int n, target = 0, plainSuffix = 0;
  bool rev = false, tr = false;
  uint16_t freeM[16]{}, queens[16]{}, seg[16][16]{};
  uint8_t segCnt[16]{}, rowCap[17]{}, colCap[17]{};
  SolList res;

  WalledRowSearch(int sz, const std::vector<std::string>& grid, bool swapAxes) : n(sz), tr(swapAxes) {
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c) {
        if ((tr ? grid[c][r] : grid[r][c]) == 'W') continue;
        if (c == 0 || !(freeM[r] & (1u << (c - 1)))) ++segCnt[r];
        freeM[r] |= 1u << c;
        seg[r][segCnt[r] - 1] |= 1u << c;
      }
    uint16_t full = (1u << n) - 1u;
    int pre = 0, suf = 0;
    while (pre < n && freeM[pre] == full) ++pre;
    while (suf < n && freeM[n - 1 - suf] == full) ++suf;
    rev = pre > suf;
    if (rev) {
      for (int i = 0; i < n / 2; ++i) {
        int j = n - 1 - i;
        std::swap(freeM[i], freeM[j]); std::swap(segCnt[i], segCnt[j]);
        for (int s = 0; s < n; ++s) std::swap(seg[i][s], seg[j][s]);
      }
    }
    plainSuffix = n;
    while (plainSuffix > 0 && freeM[plainSuffix - 1] == full) --plainSuffix;
    uint16_t below = 0;
    for (int r = n - 1; r >= 0; --r) {
      rowCap[r] = rowCap[r + 1] + segCnt[r];
      colCap[r] = colCap[r + 1] + __builtin_popcount(freeM[r] & ~below);
      below = freeM[r];
    }
  }

  inline void emit() {
    if (res.empty()) res.reserve(2048);
    std::vector<std::pair<int, int>> board; board.reserve(target);
    if (tr) {
      uint16_t orig[16]{};
      for (int r = 0; r < n; ++r) {
        int y = rev ? n - 1 - r : r;
        for (uint32_t b = queens[r]; b; b &= b - 1) orig[__builtin_ctz(b)] |= 1u << y;
      }
      for (int r = 0; r < n; ++r)
        for (uint32_t b = orig[r]; b; b &= b - 1) board.emplace_back(r, __builtin_ctz(b));
    } else {
      for (int r = 0; r < n; ++r) {
        int idx = rev ? n - 1 - r : r;
        for (uint32_t b = queens[idx]; b; b &= b - 1) board.emplace_back(r, __builtin_ctz(b));
      }
    }
    res.push_back(std::move(board));
  }

  void plainRows(int r, uint32_t cols, uint32_t dl, uint32_t dr) {
    uint32_t av = freeM[r] & ~(cols | dl | dr);
    if (r == n - 1) {
      while (av) { uint32_t b = av & -av; av ^= b; queens[r] = b; emit(); }
      return;
    }
    while (av) {
      uint32_t b = av & -av; av ^= b; queens[r] = b;
      plainRows(r + 1, cols | b, (dl | b) >> 1, (dr | b) << 1);
    }
  }

  void choose(int r, int s, uint32_t av, uint32_t placed, uint32_t cols, uint32_t dl, uint32_t dr, int skips) {
    if (s == segCnt[r]) {
      queens[r] = placed;
      dfsRow(r + 1, cols | placed, (dl | placed) >> 1, (dr | placed) << 1, skips);
      return;
    }
    for (uint32_t bits = av & seg[r][s]; bits; ) {
      uint32_t b = bits & -bits; bits ^= b;
      choose(r, s + 1, av, placed | b, cols, dl, dr, skips);
    }
    if (skips > 0) choose(r, s + 1, av, placed, cols, dl, dr, skips - 1);
  }

  void dfsRow(int r, uint32_t cols, uint32_t dl, uint32_t dr, int skips) {
    if (r == n) { if (skips == 0) emit(); return; }
    if (skips == 0 && r >= plainSuffix) { plainRows(r, cols, dl, dr); return; }
    cols &= freeM[r]; dl &= freeM[r]; dr &= freeM[r];
    if (rowCap[r] - skips > colCap[r] - __builtin_popcount(cols)) return;
    uint32_t av = freeM[r] & ~(cols | dl | dr);
    int forced = 0;
    for (int s = 0; s < segCnt[r]; ++s) if (!(av & seg[r][s])) ++forced;
    if (forced > skips) return;
    choose(r, 0, av, 0, cols, dl, dr, skips);
  }

  SolList run() {
    int hi = rowCap[0] < colCap[0] ? rowCap[0] : colCap[0];
    for (target = hi; target >= 0 && res.empty(); --target)
      dfsRow(0, 0, 0, 0, rowCap[0] - target);
    return std::move(res);
  }
};

struct BS {
  uint64_t w[3];
  inline void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
  inline bool empty(int nw) const { for (int i = 0; i < nw; ++i) if (w[i]) return false; return true; }
  inline int popFirst(int nw) {
    for (int i = 0; i < nw; ++i) if (w[i]) { int b = __builtin_ctzll(w[i]); w[i] &= w[i] - 1; return (i << 6) | b; }
    return -1;
  }
  inline void andWith(const BS& o, int nw) { for (int i = 0; i < nw; ++i) w[i] &= o.w[i]; }
  inline void andNot(const BS& o, int nw) { for (int i = 0; i < nw; ++i) w[i] &= ~o.w[i]; }
};

struct CompSolver {
  int m, nw, bestSz = 0;
  BS adj[144], cur{};
  std::vector<uint8_t> flat;
  inline void record(int sz, bool collect) {
    if (!collect) { if (sz > bestSz) bestSz = sz; return; }
    if (sz == bestSz) for (BS t = cur; !t.empty(nw); ) flat.push_back(static_cast<uint8_t>(t.popFirst(nw)));
  }
  void expand(BS P, int curSz, bool collect) {
    int target = collect ? bestSz : bestSz + 1;
    if (P.empty(nw)) { record(curSz, collect); return; }
    BS one = P; int first = one.popFirst(nw);
    if (one.empty(nw)) { if (curSz + 1 >= target) { cur.set(first); record(curSz + 1, collect); cur.reset(first); } return; }
    uint8_t ord[144], bnd[144]; int cnt = 0, col = 0, need = target - curSz;
    for (BS rem = P; !rem.empty(nw); ) {
      ++col;
      for (BS q = rem; !q.empty(nw); ) {
        int v = q.popFirst(nw); rem.reset(v);
        if (col >= need) { ord[cnt] = v; bnd[cnt++] = col; }
        q.andWith(adj[v], nw);
      }
    }
    for (int i = cnt - 1; i >= 0 && curSz + bnd[i] >= (collect ? bestSz : bestSz + 1); --i) {
      int v = ord[i]; P.reset(v); BS nextP = P; nextP.andNot(adj[v], nw);
      cur.set(v); expand(nextP, curSz + 1, collect); cur.reset(v);
    }
  }
  void solve() {
    BS allP{}; for (int i = 0; i < m; ++i) allP.set(i);
    for (int s = 0; s < m && s < 8; ++s) {
      BS g = allP; int sz = 1; g.reset(s); g.andNot(adj[s], nw);
      for (; !g.empty(nw); ++sz) g.andNot(adj[g.popFirst(nw)], nw);
      if (sz > bestSz) bestSz = sz;
    }
    expand(allP, 0, false);
    expand(allP, 0, true);
  }
};

SolList solveDenseBBMC(int n, const std::vector<std::string>& grid) {
  std::vector<std::pair<int, int>> cells; int16_t id[144];
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      id[r * n + c] = (grid[r][c] == '.') ? (cells.emplace_back(r, c), int16_t(cells.size()) - 1) : -1;
  int V = static_cast<int>(cells.size()), gnw = (V + 63) >> 6;
  BS gAdj[144]; for (int v = 0; v < V; ++v) gAdj[v] = {};
  auto linkLine = [&](int r, int c, int dr, int dc) {
    uint8_t run[16]; int len = 0;
    auto flush = [&]() {
      for (int i = 0; i < len; ++i) for (int j = i + 1; j < len; ++j) { gAdj[run[i]].set(run[j]); gAdj[run[j]].set(run[i]); }
      len = 0;
    };
    for (; r >= 0 && r < n && c >= 0 && c < n; r += dr, c += dc) if (id[r * n + c] >= 0) run[len++] = id[r * n + c]; else flush();
    flush();
  };
  for (int i = 0; i < n; ++i) {
    linkLine(i, 0, 0, 1); linkLine(0, i, 1, 0); linkLine(i, 0, 1, 1); linkLine(i, 0, -1, 1);
    if (i > 0) { linkLine(0, i, 1, 1); linkLine(n - 1, i, -1, 1); }
  }
  uint8_t deg[144], loc[144];
  for (int v = 0; v < V; ++v) { int d = 0; for (int w = 0; w < gnw; ++w) d += __builtin_popcountll(gAdj[v].w[w]); deg[v] = d; }
  struct CompOut { int sz; std::vector<uint8_t> verts, flat; };
  std::vector<CompOut> comps; size_t total = 1; int totalQ = 0;
  BS unvis{}; for (int v = 0; v < V; ++v) unvis.set(v);
  while (!unvis.empty(gnw)) {
    std::vector<uint8_t> comp = {static_cast<uint8_t>(unvis.popFirst(gnw))};
    for (size_t qi = 0; qi < comp.size(); ++qi) {
      BS nb = gAdj[comp[qi]]; nb.andWith(unvis, gnw);
      while (!nb.empty(gnw)) { int u = nb.popFirst(gnw); unvis.reset(u); comp.push_back(u); }
    }
    int m = static_cast<int>(comp.size());
    for (int i = 1; i < m; ++i) {
      uint8_t x = comp[i]; int j = i - 1;
      while (j >= 0 && deg[comp[j]] > deg[x]) { comp[j + 1] = comp[j]; --j; }
      comp[j + 1] = x;
    }
    for (int i = 0; i < m; ++i) loc[comp[i]] = i;
    CompSolver cs; cs.m = m; cs.nw = (m + 63) >> 6;
    for (int i = 0; i < m; ++i) { cs.adj[i] = {}; for (BS nb = gAdj[comp[i]]; !nb.empty(gnw); ) cs.adj[i].set(loc[nb.popFirst(gnw)]); }
    cs.solve();
    total *= (cs.bestSz ? cs.flat.size() / cs.bestSz : 1); totalQ += cs.bestSz;
    comps.push_back({cs.bestSz, std::move(comp), std::move(cs.flat)});
  }
  SolList res; res.reserve(total);
  std::vector<std::pair<int, int>> buf; buf.reserve(totalQ);
  auto combine = [&](auto& self, size_t idx) -> void {
    if (idx == comps.size()) { res.push_back(buf); return; }
    const auto& co = comps[idx]; size_t base = buf.size();
    for (size_t off = 0; off < co.flat.size(); off += co.sz) {
      for (int i = 0; i < co.sz; ++i) buf.push_back(cells[co.verts[co.flat[off + i]]]);
      self(self, idx + 1); buf.resize(base);
    }
  };
  combine(combine, 0);
  return res;
}

SolList solveNoWalls(int n) {
  SolList res; uint32_t all = (1u << n) - 1u; uint8_t cur[16];
  auto dfs = [&](auto& self, int r, uint32_t col, uint32_t dl, uint32_t dr) -> void {
    uint32_t av = all & ~(col | dl | dr);
    if (r == n - 2) {
      uint32_t rem2 = all ^ col, fin = rem2 & ~((dl >> 1) | (dr << 1));
      if ((rem2 & (rem2 << 1)) || !fin) return;
      if (fin != rem2) av &= rem2 ^ fin;
      while (av) {
        uint32_t b = av & -av; av ^= b; cur[r] = __builtin_ctz(b); cur[r + 1] = __builtin_ctz(rem2 ^ b);
        if (res.empty() && n <= 12) res.reserve(14200);
        std::vector<std::pair<int, int>> a(n), m(n);
        for (int i = 0; i < n; ++i) { a[i] = {i, cur[i]}; m[i] = {i, n - 1 - cur[i]}; }
        res.push_back(std::move(a)); res.push_back(std::move(m));
      }
      return;
    }
    while (av) { uint32_t b = av & -av; av ^= b; cur[r] = __builtin_ctz(b); self(self, r + 1, col | b, (dl | b) >> 1, (dr | b) << 1); }
  };
  int half = n >> 1;
  for (int c0 = 0; c0 < half; ++c0) { uint32_t b0 = 1u << c0; cur[0] = c0; dfs(dfs, 1, b0, b0 >> 1, b0 << 1); }
  if (n & 1) {
    uint32_t b0 = 1u << half; cur[0] = half;
    for (uint32_t a1 = ((1u << half) - 1u) & ~(b0 | (b0 >> 1) | (b0 << 1)); a1; ) {
      uint32_t b1 = a1 & -a1; a1 ^= b1; cur[1] = __builtin_ctz(b1);
      dfs(dfs, 2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1);
    }
  }
  return res;
}
}  // namespace

SolList solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  int rowSegs = 0, colSegs = 0, walls = 0;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'W') { ++walls; continue; }
      if (c == 0 || grid[r][c - 1] == 'W') ++rowSegs;
      if (r == 0 || grid[r - 1][c] == 'W') ++colSegs;
    }
  if (walls == n * n) return {{}};
  if (walls == 0 && n >= 4) return solveNoWalls(n);
  if (walls * 10 <= n * n) return WalledRowSearch(n, grid, colSegs < rowSegs).run();
  return solveDenseBBMC(n, grid);
}
