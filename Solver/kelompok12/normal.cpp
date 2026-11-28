#include <cstdint>
#include "nqueens.h"

namespace {
const size_t kKnown[13] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};

struct NormalD4 {
  int n, m, lastSide;
  uint32_t full, edges, side;
  uint8_t cur[16];
  uint16_t allow[16];
  std::vector<std::vector<int>> res;

  explicit NormalD4(int sz)
      : n(sz), m(sz - 1), full((1u << sz) - 1u), edges(1u | (1u << (sz - 1))), side(full & ~edges) {
    if (sz <= 12) res.reserve(kKnown[sz]);
  }
  inline bool lt(const uint8_t* a, const uint8_t* b) const {
    for (int r = 0; r < n; ++r) if (a[r] != b[r]) return a[r] < b[r];
    return false;
  }
  inline bool eq(const uint8_t* a, const uint8_t* b) const {
    for (int r = 0; r < n; ++r) if (a[r] != b[r]) return false;
    return true;
  }
  inline void emitPair(const uint8_t* p) {
    res.emplace_back(p, p + n);
    uint8_t b[16]; for (int r = 0; r < n; ++r) b[r] = m - p[r];
    res.emplace_back(b, b + n);
  }
  void emitOrbit() {
    uint8_t t[16], r90[16], ud[16], r180[16], r270[16], r270m[16];
    for (int r = 0; r < n; ++r) {
      int c = cur[r];
      t[c] = r; r90[c] = m - r; ud[m - r] = c; r180[m - r] = m - c; r270[m - c] = r; r270m[m - c] = m - r;
    }
    if (cur[0] != 0 && (lt(r90, cur) || lt(t, cur) || lt(ud, cur) ||
                        lt(r180, cur) || lt(r270, cur) || lt(r270m, cur))) return;
    emitPair(cur);
    if (eq(r90, cur)) return;
    emitPair(r90);
    if (eq(r180, cur)) return;
    emitPair(r180); emitPair(r270);
  }
  inline uint32_t cands(int r, uint32_t col, uint32_t dl, uint32_t dr) const {
    uint32_t av = allow[r] & ~(col | dl | dr);
    if (r == lastSide) {
      uint32_t need = edges & ~col;
      if (need == edges) return 0;
      if (need) av &= need;
    }
    return av;
  }
  void dfs(int r, uint32_t col, uint32_t dl, uint32_t dr, uint32_t av) {
    if (r + 1 == m) {
      uint32_t rem = full ^ col;
      if (rem & (rem << 1)) return;
      uint32_t fin = allow[m] & rem & ~((dl >> 1) | (dr << 1));
      if (!fin) return;
      if (fin != rem) av &= rem ^ fin;
      while (av) {
        uint32_t q = av & -av; av ^= q;
        cur[r] = __builtin_ctz(q); cur[m] = __builtin_ctz(rem ^ q); emitOrbit();
      }
      return;
    }
    while (av) {
      uint32_t q = av & -av; av ^= q;
      uint32_t nc = col | q, ndl = (dl | q) >> 1, ndr = (dr | q) << 1;
      if (uint32_t nav = cands(r + 1, nc, ndl, ndr)) { cur[r] = __builtin_ctz(q); dfs(r + 1, nc, ndl, ndr, nav); }
    }
  }
  void run() {
    for (int r = 0; r < n; ++r) allow[r] = full;
    lastSide = m; cur[0] = 0;
    for (uint32_t av1 = cands(1, 1u, 0u, 2u); av1; ) {
      uint32_t q = av1 & -av1; av1 ^= q; int c1 = __builtin_ctz(q); cur[1] = c1; allow[c1] &= ~2u;
      uint32_t nc = 1u | q, ndl = q >> 1, ndr = (2u | q) << 1;
      if (uint32_t av2 = cands(2, nc, ndl, ndr)) dfs(2, nc, ndl, ndr, av2);
    }
    for (int c0 = 1; c0 < (n >> 1); ++c0) {
      lastSide = m - c0; uint32_t e = (1u << c0) - 1u, b0 = 1u << c0;
      for (int r = 1; r < m; ++r) allow[r] = (r < c0 || r > lastSide) ? side : full;
      allow[m] = full & ~(e | (e << (n - c0))); cur[0] = c0;
      if (uint32_t av1 = cands(1, b0, b0 >> 1, b0 << 1)) dfs(1, b0, b0 >> 1, b0 << 1, av1);
    }
  }
};
}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n == 1) return {{0}};
  if (n < 4) return {};
  NormalD4 s(n); s.run(); return std::move(s.res);
}
