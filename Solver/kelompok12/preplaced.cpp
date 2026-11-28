#include <cstdint>
#include "nqueens.h"

namespace {
const size_t kKnown[13] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};

struct PreplacedSolver {
  int n;
  uint32_t all;
  uint8_t cur[16], rem[16];
  std::vector<std::vector<int>> res;
  explicit PreplacedSolver(int sz) : n(sz), all((1u << sz) - 1u) {}

  inline uint32_t avail(int r, uint32_t fc, uint32_t d1, uint32_t d2) const {
    return fc & ~(d1 >> (n - 1 - r)) & ~(d2 >> r);
  }
  void dfsEmpty(int r, uint32_t col, uint32_t dl, uint32_t dr) {
    uint32_t av = all & ~(col | dl | dr);
    if (r == n - 2) {
      uint32_t rem2 = all ^ col, fin = rem2 & ~((dl >> 1) | (dr << 1));
      if ((rem2 & (rem2 << 1)) || !fin) return;
      if (fin != rem2) av &= rem2 ^ fin;
      for (; av; ) {
        uint32_t b = av & -av; av ^= b; cur[r] = __builtin_ctz(b); cur[r + 1] = __builtin_ctz(rem2 ^ b);
        res.emplace_back(cur, cur + n);
        uint8_t mir[16]; for (int i = 0; i < n; ++i) mir[i] = n - 1 - cur[i]; res.emplace_back(mir, mir + n);
      }
      return;
    }
    for (; av; ) { uint32_t b = av & -av; av ^= b; cur[r] = __builtin_ctz(b); dfsEmpty(r + 1, col | b, (dl | b) >> 1, (dr | b) << 1); }
  }
  void solveEmpty() {
    if (n == 1) { res.push_back({0}); return; }
    if (n <= 3) return;
    if (n <= 12) res.reserve(kKnown[n]);
    int h = n >> 1;
    for (int c = 0; c < h; ++c) { cur[0] = c; dfsEmpty(1, 1u << c, (1u << c) >> 1, (1u << c) << 1); }
    if (n & 1) {
      uint32_t b0 = 1u << h; cur[0] = h;
      for (uint32_t a1 = ((1u << h) - 1u) & ~(b0 | (b0 >> 1) | (b0 << 1)); a1; ) {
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
      if (int cnt = __builtin_popcount(a); cnt < bestCnt) { bestCnt = cnt; bestIdx = i; bestMask = a; }
    }
    if (seen != fc) return;
    if (bestCnt > 1) if (uint32_t f = fc & ~multi) {
      uint32_t cb = f & -f;
      for (int i = 0; i < k; ++i) if (avail(rem[i], fc, d1, d2) & cb) { bestIdx = i; bestMask = cb; break; }
    }
    int r = rem[bestIdx]; rem[bestIdx] = rem[k - 1];
    for (; bestMask; ) {
      uint32_t b = bestMask & -bestMask; bestMask ^= b; int c = __builtin_ctz(b); cur[r] = c;
      dfsMRV(k - 1, fc ^ b, d1 | (1u << (c + n - 1 - r)), d2 | (1u << (c + r)));
    }
    rem[bestIdx] = r;
  }
};
}  // namespace

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n <= 0) return {};
  PreplacedSolver s(n);
  if (preplaced.empty()) { s.solveEmpty(); return std::move(s.res); }
  uint32_t ur = 0, uc = 0, d1 = 0, d2 = 0;
  for (const auto& [r, c] : preplaced) {
    if (r < 0 || r >= n || c < 0 || c >= n) return {};
    uint32_t rb = 1u << r, cb = 1u << c, b1 = 1u << (c + n - 1 - r), b2 = 1u << (c + r);
    if ((ur & rb) || (uc & cb) || (d1 & b1) || (d2 & b2)) return {};
    ur |= rb; uc |= cb; d1 |= b1; d2 |= b2; s.cur[r] = c;
  }
  int k = 0; for (int r = 0; r < n; ++r) if (!(ur & (1u << r))) s.rem[k++] = r;
  if (!k) return {std::vector<int>(s.cur, s.cur + n)};
  s.dfsMRV(k, s.all ^ uc, d1, d2); return std::move(s.res);
}
