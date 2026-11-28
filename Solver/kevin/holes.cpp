#include <cstdint>
#include "nqueens.h"

namespace {
const size_t kKnown[13] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};

struct HolesSolver {
  int n;
  uint32_t all;
  uint16_t rowMask[16];
  uint8_t cur[16], rem[16];
  int8_t matchCol[16];
  std::vector<std::vector<int>> res;
  explicit HolesSolver(int sz) : n(sz), all((1u << sz) - 1u) {}

  inline uint32_t avail(int r, uint32_t fc, uint32_t d1, uint32_t d2) const {
    return rowMask[r] & fc & ~(d1 >> (n - 1 - r)) & ~(d2 >> r);
  }
  bool augment(int r, uint32_t& vis) {
    for (uint32_t m = rowMask[r] & ~vis; m; ) {
      uint32_t b = m & -m; m ^= b; vis |= b; int c = __builtin_ctz(b);
      if (matchCol[c] < 0 || augment(matchCol[c], vis)) { matchCol[c] = r; return true; }
    }
    return false;
  }
  bool hasMatching() {
    for (int c = 0; c < n; ++c) matchCol[c] = -1;
    for (int r = 0; r < n; ++r) { uint32_t vis = 0; if (!augment(r, vis)) return false; }
    return true;
  }
  void dfsEmpty(int r, uint32_t col, uint32_t dl, uint32_t dr) {
    uint32_t av = all & ~(col | dl | dr);
    if (r == n - 2) {
      uint32_t rem2 = all ^ col, fin = rem2 & ~((dl >> 1) | (dr << 1));
      if ((rem2 & (rem2 << 1)) || !fin) return;
      if (fin != rem2) av &= rem2 ^ fin;
      while (av) {
        uint32_t b = av & -av; av ^= b; cur[r] = __builtin_ctz(b); cur[r + 1] = __builtin_ctz(rem2 ^ b);
        res.emplace_back(cur, cur + n);
        uint8_t mir[16]; for (int i = 0; i < n; ++i) mir[i] = n - 1 - cur[i];
        res.emplace_back(mir, mir + n);
      }
      return;
    }
    while (av) {
      uint32_t b = av & -av; av ^= b; cur[r] = __builtin_ctz(b);
      dfsEmpty(r + 1, col | b, (dl | b) >> 1, (dr | b) << 1);
    }
  }
  void solveEmpty() {
    if (n == 1) { res.push_back({0}); return; }
    if (n <= 3) return;
    if (n <= 12) res.reserve(kKnown[n]);
    int half = n >> 1;
    for (int c0 = 0; c0 < half; ++c0) { uint32_t b0 = 1u << c0; cur[0] = c0; dfsEmpty(1, b0, b0 >> 1, b0 << 1); }
    if (n & 1) {
      uint32_t b0 = 1u << half; cur[0] = half;
      for (uint32_t a1 = ((1u << half) - 1u) & ~(b0 | (b0 >> 1) | (b0 << 1)); a1; ) {
        uint32_t b1 = a1 & -a1; a1 ^= b1; cur[1] = __builtin_ctz(b1);
        dfsEmpty(2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1);
      }
    }
  }
  void dfsMRV(int k, uint32_t fc, uint32_t d1, uint32_t d2) {
    if (k == 1) {
      int r = rem[0];
      if (uint32_t a = avail(r, fc, d1, d2)) { cur[r] = __builtin_ctz(a); res.emplace_back(cur, cur + n); }
      return;
    }
    int bestIdx = -1, bestCnt = 32; uint32_t bestMask = 0, seen = 0, multi = 0;
    for (int i = 0; i < k; ++i) {
      uint32_t a = avail(rem[i], fc, d1, d2); if (!a) return;
      multi |= (seen & a); seen |= a;
      int cnt = __builtin_popcount(a);
      if (cnt < bestCnt) { bestCnt = cnt; bestIdx = i; bestMask = a; }
    }
    if (seen != fc) return;
    if (bestCnt > 1) if (uint32_t f = fc & ~multi) {
      uint32_t cb = f & -f;
      for (int i = 0; i < k; ++i) if (avail(rem[i], fc, d1, d2) & cb) { bestIdx = i; bestMask = cb; break; }
    }
    int r = rem[bestIdx]; rem[bestIdx] = rem[k - 1];
    while (bestMask) {
      uint32_t b = bestMask & -bestMask; bestMask ^= b; int c = __builtin_ctz(b); cur[r] = c;
      dfsMRV(k - 1, fc ^ b, d1 | (1u << (c + n - 1 - r)), d2 | (1u << (c + r)));
    }
    rem[bestIdx] = r;
  }
};
}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  HolesSolver s(n); bool hasHole = false; uint32_t colUnion = 0;
  for (int r = 0; r < n; ++r) {
    uint32_t m = 0;
    for (int c = 0; c < n; ++c) if (grid[r][c] == '.') m |= (1u << c); else hasHole = true;
    if (!m) return {};
    s.rowMask[r] = m; colUnion |= m; s.rem[r] = r;
  }
  if (colUnion != s.all) return {};
  if (!hasHole) { s.solveEmpty(); return std::move(s.res); }
  if (!s.hasMatching()) return {};
  s.dfsMRV(n, s.all, 0, 0); return std::move(s.res);
}
