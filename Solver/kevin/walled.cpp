#include <algorithm>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

constexpr size_t kKnown[15] = {
    0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200, 73712, 365596};

struct BS {
  uint64_t w[4]{};
  inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
  inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
  inline bool empty(int nw) const {
    uint64_t x = 0;
    for (int i = 0; i < nw; ++i) x |= w[i];
    return !x;
  }
  inline int popFirst(int nw) {
    for (int i = 0; i < nw; ++i)
      if (w[i]) { int b = __builtin_ctzll(w[i]); w[i] &= w[i] - 1; return (i << 6) | b; }
    return -1;
  }
  inline void andWith(const BS& o, int nw) { for (int i = 0; i < nw; ++i) w[i] &= o.w[i]; }
  inline void andNot(const BS& o, int nw) { for (int i = 0; i < nw; ++i) w[i] &= ~o.w[i]; }
};

std::vector<std::vector<std::pair<int, int>>> solveNoWalls(int n) {
  std::vector<std::vector<std::pair<int, int>>> res;
  if (n <= 14) res.reserve(kKnown[n]);
  const uint32_t all = (1u << n) - 1u;
  int cur[32]{};
  auto dfs = [&](auto& self, int row, uint32_t cols, uint32_t dl, uint32_t dr) -> void {
    uint32_t avail = all & ~(cols | dl | dr);
    if (!avail) return;
    if (row == n - 1) {
      cur[row] = __builtin_ctz(avail);
      std::vector<std::pair<int, int>> a(n), b(n);
      for (int r = 0; r < n; ++r) { a[r] = {r, cur[r]}; b[r] = {r, n - 1 - cur[r]}; }
      res.push_back(std::move(a)); res.push_back(std::move(b));
      return;
    }
    while (avail) {
      uint32_t b = avail & -avail; avail ^= b;
      cur[row] = __builtin_ctz(b);
      self(self, row + 1, cols | b, (dl | b) >> 1, (dr | b) << 1);
    }
  };
  const int half = n >> 1;
  for (int c0 = 0; c0 < half; ++c0) {
    uint32_t b0 = 1u << c0; cur[0] = c0;
    dfs(dfs, 1, b0, b0 >> 1, b0 << 1);
  }
  if (n & 1) {
    uint32_t b0 = 1u << half; cur[0] = half;
    uint32_t a1 = ((1u << half) - 1u) & ~(b0 | (b0 >> 1) | (b0 << 1));
    while (a1) {
      uint32_t b1 = a1 & -a1; a1 ^= b1; cur[1] = __builtin_ctz(b1);
      dfs(dfs, 2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1);
    }
  }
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
    BS rem = P;
    while (!rem.empty(nw)) {
      ++col;
      BS q = rem;
      while (!q.empty(nw)) {
        const int v = q.popFirst(nw);
        rem.reset(v); ord[cnt] = v; bnd[cnt++] = col;
        q.andWith(adj[v], nw);
      }
    }
    for (int i = cnt - 1; i >= 0; --i) {
      if (curSz + bnd[i] < bestSz) break;
      const int v = ord[i]; P.reset(v);
      BS nextP = P; nextP.andNot(adj[v], nw);
      cur.set(v); expand(nextP, curSz + 1); cur.reset(v);
    }
  }

  void solve() {
    BS allP{};
    for (int i = 0; i < m; ++i) allP.set(i);
    BS g = allP;
    while (!g.empty(nw)) { g.andNot(adj[g.popFirst(nw)], nw); ++bestSz; }
    expand(allP, 0);
  }
};

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  std::vector<std::pair<int, int>> cells;
  int id[16][16];
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      id[r][c] = (grid[r][c] == '.') ? (cells.emplace_back(r, c), int(cells.size()) - 1) : -1;

  const int V = static_cast<int>(cells.size());
  if (V == 0) return {{}};
  if (V == n * n && n >= 4) return solveNoWalls(n);

  const int gnw = (V + 63) >> 6;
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

  std::vector<int> deg(V, 0);
  for (int v = 0; v < V; ++v)
    for (int w = 0; w < gnw; ++w) deg[v] += __builtin_popcountll(gAdj[v].w[w]);

  std::vector<bool> vis(V, false);
  std::vector<std::vector<int>> comps;
  std::vector<std::vector<BS>> compSols;
  std::vector<int> compNw;
  size_t total = 1;
  int totalQueens = 0;

  for (int s = 0; s < V; ++s) {
    if (vis[s]) continue;
    std::vector<int> comp = {s};
    vis[s] = true;
    for (size_t qi = 0; qi < comp.size(); ++qi) {
      BS nb = gAdj[comp[qi]];
      while (!nb.empty(gnw)) {
        const int u = nb.popFirst(gnw);
        if (!vis[u]) { vis[u] = true; comp.push_back(u); }
      }
    }
    std::sort(comp.begin(), comp.end(), [&](int a, int b) { return deg[a] < deg[b]; });
    const int m = static_cast<int>(comp.size());
    std::vector<int> loc(V, -1);
    for (int i = 0; i < m; ++i) loc[comp[i]] = i;

    CompSolver cs{m, (m + 63) >> 6, 0, std::vector<BS>(m), {}, {}};
    for (int i = 0; i < m; ++i) {
      BS nb = gAdj[comp[i]];
      while (!nb.empty(gnw)) cs.adj[i].set(loc[nb.popFirst(gnw)]);
    }
    cs.solve();
    total *= cs.sols.size();
    totalQueens += cs.bestSz;
    comps.push_back(std::move(comp));
    compSols.push_back(std::move(cs.sols));
    compNw.push_back(cs.nw);
  }

  std::vector<std::vector<std::pair<int, int>>> res;
  res.reserve(total);
  std::vector<std::pair<int, int>> buf;
  buf.reserve(totalQueens);
  auto combine = [&](auto& self, size_t idx) -> void {
    if (idx == comps.size()) { res.push_back(buf); return; }
    const size_t base = buf.size();
    for (BS mask : compSols[idx]) {
      while (!mask.empty(compNw[idx]))
        buf.push_back(cells[comps[idx][mask.popFirst(compNw[idx])]]);
      self(self, idx + 1);
      buf.resize(base);
    }
  };
  combine(combine, 0);
  return res;
}
