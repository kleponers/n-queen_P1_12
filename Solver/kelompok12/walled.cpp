#include <cstdint>
#include "nqueens.h"

namespace {
const size_t kKnown[13] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
using SolList = std::vector<std::vector<std::pair<int, int>>>;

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

SolList solveNoWalls(int n) {
  SolList res; if (n <= 12) res.reserve(kKnown[n]);
  uint32_t all = (1u << n) - 1u; uint8_t cur[16];
  auto dfs = [&](auto& self, int r, uint32_t col, uint32_t dl, uint32_t dr) -> void {
    uint32_t av = all & ~(col | dl | dr);
    if (r == n - 2) {
      uint32_t rem2 = all ^ col, fin = rem2 & ~((dl >> 1) | (dr << 1));
      if ((rem2 & (rem2 << 1)) || !fin) return;
      if (fin != rem2) av &= rem2 ^ fin;
      while (av) {
        uint32_t b = av & -av; av ^= b; cur[r] = __builtin_ctz(b); cur[r + 1] = __builtin_ctz(rem2 ^ b);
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

struct CompSolver {
  int m, nw, bestSz = 0;
  BS adj[144], cur{};
  std::vector<uint8_t> flat;
  inline void record(int sz) {
    if (sz > bestSz) { bestSz = sz; flat.clear(); }
    if (sz == bestSz) for (BS t = cur; !t.empty(nw); ) flat.push_back(static_cast<uint8_t>(t.popFirst(nw)));
  }
  void expand(BS P, int curSz) {
    if (P.empty(nw)) { record(curSz); return; }
    BS one = P; int first = one.popFirst(nw);
    if (one.empty(nw)) { if (curSz + 1 >= bestSz) { cur.set(first); record(curSz + 1); cur.reset(first); } return; }
    uint8_t ord[144], bnd[144]; int cnt = 0, col = 0, need = bestSz - curSz;
    for (BS rem = P; !rem.empty(nw); ) {
      ++col;
      for (BS q = rem; !q.empty(nw); ) {
        int v = q.popFirst(nw); rem.reset(v);
        if (col >= need) { ord[cnt] = v; bnd[cnt++] = col; }
        q.andWith(adj[v], nw);
      }
    }
    for (int i = cnt - 1; i >= 0 && curSz + bnd[i] >= bestSz; --i) {
      int v = ord[i]; P.reset(v); BS nextP = P; nextP.andNot(adj[v], nw);
      cur.set(v); expand(nextP, curSz + 1); cur.reset(v);
    }
  }
  void solve() {
    BS allP{}; for (int i = 0; i < m; ++i) allP.set(i);
    for (BS g = allP; !g.empty(nw); ++bestSz) g.andNot(adj[g.popFirst(nw)], nw);
    expand(allP, 0);
  }
};
struct CompOut { int sz = 0; std::vector<uint8_t> verts, flat; };
}  // namespace

SolList solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  std::vector<std::pair<int, int>> cells; int16_t id[144];
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      id[r * n + c] = (grid[r][c] == '.') ? (cells.emplace_back(r, c), int16_t(cells.size()) - 1) : -1;
  int V = static_cast<int>(cells.size());
  if (!V) return {{}};
  if (V == n * n && n >= 4) return solveNoWalls(n);

  int gnw = (V + 63) >> 6;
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
