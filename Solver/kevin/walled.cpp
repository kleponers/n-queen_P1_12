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

template <int NW>
struct BS {
  uint64_t w[NW]{};

  inline void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }

  inline bool empty() const {
    for (int i = 0; i < NW; ++i)
      if (w[i]) return false;
    return true;
  }

  inline int popFirst() {
    for (int i = 0; i < NW; ++i) {
      if (w[i]) {
        const int b = __builtin_ctzll(w[i]);
        w[i] &= w[i] - 1;
        return (i << 6) | b;
      }
    }
    return -1;
  }

  inline void andWith(const BS& o) {
    for (int i = 0; i < NW; ++i) w[i] &= o.w[i];
  }

  inline void andNot(const BS& o) {
    for (int i = 0; i < NW; ++i) w[i] &= ~o.w[i];
  }
};

// Fast path untuk papan tanpa wall (N >= 4): simetri cermin + bitmask DFS.
SolList solveNoWalls(int n) {
  SolList res;
  if (n <= 14) res.reserve(kKnown[n]);
  const uint32_t all = (1u << n) - 1u;
  int cur[32]{};
  auto dfs = [&](auto& self, int row, uint32_t cols, uint32_t dl, uint32_t dr) -> void {
    uint32_t avail = all & ~(cols | dl | dr);
    if (!avail) return;
    if (row == n - 1) {
      cur[row] = __builtin_ctz(avail);
      std::vector<std::pair<int, int>> a(n), b(n);
      for (int r = 0; r < n; ++r) {
        a[r] = {r, cur[r]};
        b[r] = {r, n - 1 - cur[r]};
      }
      res.push_back(std::move(a));
      res.push_back(std::move(b));
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      cur[row] = __builtin_ctz(b);
      self(self, row + 1, cols | b, (dl | b) >> 1, (dr | b) << 1);
    }
  };
  const int half = n >> 1;
  for (int c0 = 0; c0 < half; ++c0) {
    const uint32_t b0 = 1u << c0;
    cur[0] = c0;
    dfs(dfs, 1, b0, b0 >> 1, b0 << 1);
  }
  if (n & 1) {
    const uint32_t b0 = 1u << half;
    cur[0] = half;
    uint32_t a1 = ((1u << half) - 1u) & ~(b0 | (b0 >> 1) | (b0 << 1));
    while (a1) {
      const uint32_t b1 = a1 & -a1;
      a1 ^= b1;
      cur[1] = __builtin_ctz(b1);
      dfs(dfs, 2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1);
    }
  }
  return res;
}

// Branch-and-Bound Maximum Independent Set dengan Clique-Cover Upper Bound (BBMC).
template <int NW>
struct CompSolver {
  int m, bestSz = 0;
  std::vector<BS<NW>> adj;
  BS<NW> cur{};
  std::vector<std::vector<uint8_t>> sols;

  void expand(BS<NW> P, int curSz) {
    if (P.empty()) {
      if (curSz > bestSz) {
        bestSz = curSz;
        sols.clear();
      }
      if (curSz == bestSz) {
        std::vector<uint8_t> picked;
        picked.reserve(curSz);
        BS<NW> tmp = cur;
        while (!tmp.empty()) picked.push_back(static_cast<uint8_t>(tmp.popFirst()));
        sols.push_back(std::move(picked));
      }
      return;
    }
    int ord[NW * 64], bnd[NW * 64], cnt = 0, col = 0;
    for (BS<NW> rem = P; !rem.empty(); ) {
      ++col;
      for (BS<NW> q = rem; !q.empty(); ) {
        const int v = q.popFirst();
        rem.reset(v);
        ord[cnt] = v;
        bnd[cnt++] = col;
        q.andWith(adj[v]);
      }
    }
    for (int i = cnt - 1; i >= 0 && curSz + bnd[i] >= bestSz; --i) {
      const int v = ord[i];
      P.reset(v);
      BS<NW> nextP = P;
      nextP.andNot(adj[v]);
      cur.set(v);
      expand(nextP, curSz + 1);
      cur.reset(v);
    }
  }

  void solve() {
    BS<NW> allP{};
    for (int i = 0; i < m; ++i) allP.set(i);
    for (BS<NW> g = allP; !g.empty(); ++bestSz) g.andNot(adj[g.popFirst()]);
    expand(allP, 0);
  }
};

template <int NW>
void solveComponent(const std::vector<int>& comp, const std::vector<BS<4>>& gAdj,
                    const std::vector<int>& loc, int& bestSz,
                    std::vector<std::vector<uint8_t>>& out) {
  const int m = static_cast<int>(comp.size());
  CompSolver<NW> cs;
  cs.m = m;
  cs.adj.resize(m);
  for (int i = 0; i < m; ++i) {
    BS<4> nb = gAdj[comp[i]];
    while (!nb.empty()) cs.adj[i].set(loc[nb.popFirst()]);
  }
  cs.solve();
  bestSz = cs.bestSz;
  out = std::move(cs.sols);
}

}  // namespace

SolList solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  std::vector<std::pair<int, int>> cells;
  int id[16][16];
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c)
      id[r][c] = (grid[r][c] == '.') ? (cells.emplace_back(r, c), int(cells.size()) - 1) : -1;

  const int V = static_cast<int>(cells.size());
  if (V == 0) return {{}};
  if (V == n * n && n >= 4) return solveNoWalls(n);

  std::vector<BS<4>> gAdj(V);
  auto linkLine = [&](int r, int c, int dr, int dc) {
    int run[16], len = 0;
    auto flush = [&]() {
      for (int i = 0; i < len; ++i)
        for (int j = i + 1; j < len; ++j) {
          gAdj[run[i]].set(run[j]);
          gAdj[run[j]].set(run[i]);
        }
      len = 0;
    };
    for (; r >= 0 && r < n && c >= 0 && c < n; r += dr, c += dc)
      if (id[r][c] >= 0) run[len++] = id[r][c];
      else flush();
    flush();
  };
  for (int i = 0; i < n; ++i) {
    linkLine(i, 0, 0, 1); linkLine(0, i, 1, 0);
    linkLine(i, 0, 1, 1); linkLine(i, 0, -1, 1);
    if (i > 0) { linkLine(0, i, 1, 1); linkLine(n - 1, i, -1, 1); }
  }

  std::vector<int> deg(V, 0), loc(V, -1);
  for (int v = 0; v < V; ++v)
    for (int w = 0; w < 4; ++w) deg[v] += __builtin_popcountll(gAdj[v].w[w]);

  BS<4> unvis{};
  for (int v = 0; v < V; ++v) unvis.set(v);
  std::vector<std::vector<int>> comps;
  std::vector<std::vector<std::vector<uint8_t>>> compSols;
  size_t total = 1;
  int totalQ = 0;

  while (!unvis.empty()) {
    std::vector<int> comp = {unvis.popFirst()};
    for (size_t qi = 0; qi < comp.size(); ++qi) {
      BS<4> nb = gAdj[comp[qi]];
      nb.andWith(unvis);
      while (!nb.empty()) {
        const int u = nb.popFirst();
        unvis.reset(u);
        comp.push_back(u);
      }
    }
    std::sort(comp.begin(), comp.end(), [&](int a, int b) { return deg[a] < deg[b]; });
    const int m = static_cast<int>(comp.size());
    for (int i = 0; i < m; ++i) loc[comp[i]] = i;

    int bestSz = 0;
    std::vector<std::vector<uint8_t>> sols;
    if (m <= 64) solveComponent<1>(comp, gAdj, loc, bestSz, sols);
    else if (m <= 128) solveComponent<2>(comp, gAdj, loc, bestSz, sols);
    else if (m <= 192) solveComponent<3>(comp, gAdj, loc, bestSz, sols);
    else solveComponent<4>(comp, gAdj, loc, bestSz, sols);

    total *= sols.size();
    totalQ += bestSz;
    comps.push_back(std::move(comp));
    compSols.push_back(std::move(sols));
  }

  SolList res;
  res.reserve(total);
  std::vector<std::pair<int, int>> buf;
  buf.reserve(totalQ);
  auto combine = [&](auto& self, size_t idx) -> void {
    if (idx == comps.size()) { res.push_back(buf); return; }
    const size_t base = buf.size();
    for (const auto& picked : compSols[idx]) {
      for (uint8_t v : picked) buf.push_back(cells[comps[idx][v]]);
      self(self, idx + 1);
      buf.resize(base);
    }
  };
  combine(combine, 0);
  return res;
}
