#include <algorithm>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>
#include "nqueens.h"

namespace {
constexpr size_t kKnown[15] = {
    0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200, 73712, 365596};
using SolList = std::vector<std::vector<std::pair<int, int>>>;

struct BS {
  uint64_t w[4]{};
  inline void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
  inline bool empty(int nw) const {
    for (int i = 0; i < nw; ++i) if (w[i]) return false;
    return true;
  }
  inline int popFirst(int nw) {
    for (int i = 0; i < nw; ++i)
      if (w[i]) { int b = __builtin_ctzll(w[i]); w[i] &= w[i] - 1; return (i << 6) | b; }
    return -1;
  }
  inline void andWith(const BS& o, int nw) { for (int i = 0; i < nw; ++i) w[i] &= o.w[i]; }
  inline void andNot(const BS& o, int nw) { for (int i = 0; i < nw; ++i) w[i] &= ~o.w[i]; }
};

SolList solveNoWalls(int n) {
  SolList res;
  if (n <= 14) res.reserve(kKnown[n]);
  uint32_t all = (1u << n) - 1u;
  int cur[32]{};
  auto dfs = [&](auto& self, int row, uint32_t cols, uint32_t dl, uint32_t dr) -> void {
    for (uint32_t avail = all & ~(cols | dl | dr); avail; ) {
      uint32_t b = avail & -avail; avail ^= b; cur[row] = __builtin_ctz(b);
      if (row == n - 1) {
        std::vector<std::pair<int, int>> a(n);
        for (int r = 0; r < n; ++r) a[r] = {r, cur[r]};
        res.push_back(std::move(a));
      } else {
        self(self, row + 1, cols | b, (dl | b) >> 1, (dr | b) << 1);
      }
    }
  };
  dfs(dfs, 0, 0, 0, 0);
  return res;
}

struct CompSolver {
  int m, nw, bestSz = 0;
  std::vector<BS> adj, sols;
  BS cur{};
  void expand(BS P, int curSz) {
    if (P.empty(nw)) {
      if (curSz > bestSz) { bestSz = curSz; sols.clear(); }
      if (curSz == bestSz) sols.push_back(cur);
      return;
    }
    int ord[256], bnd[256], cnt = 0, col = 0;
    for (BS rem = P; !rem.empty(nw); ) {
      ++col;
      for (BS q = rem; !q.empty(nw); ) {
        int v = q.popFirst(nw); rem.reset(v);
        ord[cnt] = v; bnd[cnt++] = col; q.andWith(adj[v], nw);
      }
    }
    for (int i = cnt - 1; i >= 0 && curSz + bnd[i] >= bestSz; --i) {
      int v = ord[i]; P.reset(v);
      BS nextP = P; nextP.andNot(adj[v], nw);
      cur.set(v); expand(nextP, curSz + 1); cur.reset(v);
    }
  }
  void solve() {
    BS allP{};
    for (int i = 0; i < m; ++i) allP.set(i);
    for (BS g = allP; !g.empty(nw); ++bestSz) g.andNot(adj[g.popFirst(nw)], nw);
    expand(allP, 0);
  }
};
}  // namespace

SolList solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  std::vector<std::pair<int, int>> cells;
  int id[16][16];
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      id[r][c] = (grid[r][c] == '.') ? (cells.emplace_back(r, c), int(cells.size()) - 1) : -1;
  int V = static_cast<int>(cells.size());
  if (V == 0) return {{}};
  if (V == n * n && n >= 4) return solveNoWalls(n);

  int gnw = (V + 63) >> 6;
  std::vector<BS> gAdj(V);
  auto linkLine = [&](int r, int c, int dr, int dc) {
    int run[16], len = 0;
    auto flush = [&]() {
      for (int i = 0; i < len; ++i)
        for (int j = i + 1; j < len; ++j) { gAdj[run[i]].set(run[j]); gAdj[run[j]].set(run[i]); }
      len = 0;
    };
    for (; r >= 0 && r < n && c >= 0 && c < n; r += dr, c += dc)
      if (id[r][c] >= 0) run[len++] = id[r][c]; else flush();
    flush();
  };
  for (int i = 0; i < n; ++i) {
    linkLine(i, 0, 0, 1); linkLine(0, i, 1, 0);
    linkLine(i, 0, 1, 1); linkLine(i, 0, -1, 1);
    if (i > 0) { linkLine(0, i, 1, 1); linkLine(n - 1, i, -1, 1); }
  }
  std::vector<int> deg(V, 0), loc(V, -1), compNw;
  for (int v = 0; v < V; ++v)
    for (int w = 0; w < gnw; ++w) deg[v] += __builtin_popcountll(gAdj[v].w[w]);

  std::vector<std::vector<int>> comps;
  std::vector<std::vector<BS>> compSols;
  size_t total = 1; int totalQ = 0;
  for (BS unvis = [&]() { BS u{}; for (int v = 0; v < V; ++v) u.set(v); return u; }(); !unvis.empty(gnw); ) {
    std::vector<int> comp = {unvis.popFirst(gnw)};
    for (size_t qi = 0; qi < comp.size(); ++qi) {
      BS nb = gAdj[comp[qi]]; nb.andWith(unvis, gnw);
      while (!nb.empty(gnw)) { int u = nb.popFirst(gnw); unvis.reset(u); comp.push_back(u); }
    }
    std::sort(comp.begin(), comp.end(), [&](int a, int b) { return deg[a] < deg[b]; });
    int m = static_cast<int>(comp.size());
    for (int i = 0; i < m; ++i) loc[comp[i]] = i;
    CompSolver cs{m, (m + 63) >> 6, 0, std::vector<BS>(m), {}, {}};
    for (int i = 0; i < m; ++i)
      for (BS nb = gAdj[comp[i]]; !nb.empty(gnw); ) cs.adj[i].set(loc[nb.popFirst(gnw)]);
    cs.solve();
    total *= cs.sols.size(); totalQ += cs.bestSz;
    comps.push_back(std::move(comp)); compSols.push_back(std::move(cs.sols)); compNw.push_back(cs.nw);
  }
  SolList res; res.reserve(total);
  std::vector<std::pair<int, int>> buf; buf.reserve(totalQ);
  auto combine = [&](auto& self, size_t idx) -> void {
    if (idx == comps.size()) { res.push_back(buf); return; }
    size_t base = buf.size();
    for (BS mask : compSols[idx]) {
      while (!mask.empty(compNw[idx])) buf.push_back(cells[comps[idx][mask.popFirst(compNw[idx])]]);
      self(self, idx + 1); buf.resize(base);
    }
  };
  combine(combine, 0);
  return res;
}
