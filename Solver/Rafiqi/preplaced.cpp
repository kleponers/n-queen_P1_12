#include <cstdint>
#include "nqueens.h"

namespace {

struct PreplacedSolver {
  int n, m;
  uint32_t full;
  uint8_t cur[16];
  size_t hint = 0;
  std::vector<std::vector<int>> res;

  explicit PreplacedSolver(int sz) : n(sz), m(sz - 1), full((1u << sz) - 1u) {}

  inline void emit() {
    if (res.empty() && hint) res.reserve(hint);
    res.emplace_back(cur, cur + n);
  }

  void dfs(uint32_t remRows, uint32_t taken, uint32_t d1, uint32_t d2) {
    int bestRow = 0;
    uint32_t bestMask = 0;
    for (;;) {
      int bestCnt = 32;
      for (uint32_t rr = remRows; rr; ) {
        uint32_t rb = rr & -rr; rr ^= rb;
        int r = __builtin_ctz(rb);
        uint32_t f = full & ~(taken | (d1 >> (m - r)) | (d2 >> r));
        if (!f) return;
        int cnt = __builtin_popcount(f);
        if (cnt < bestCnt) {
          bestCnt = cnt; bestRow = r; bestMask = f;
          if (cnt == 1) break;
        }
      }
      remRows ^= (1u << bestRow);
      if (!remRows) {
        while (bestMask) {
          uint32_t b = bestMask & -bestMask; bestMask ^= b;
          cur[bestRow] = __builtin_ctz(b);
          emit();
        }
        return;
      }
      if (bestCnt != 1) break;
      int c = __builtin_ctz(bestMask);
      cur[bestRow] = c;
      taken |= bestMask;
      d1 |= 1u << (c + m - bestRow);
      d2 |= 1u << (c + bestRow);
    }
    while (bestMask) {
      uint32_t b = bestMask & -bestMask; bestMask ^= b;
      int c = __builtin_ctz(b);
      cur[bestRow] = c;
      dfs(remRows, taken | b, d1 | (1u << (c + m - bestRow)), d2 | (1u << (c + bestRow)));
    }
  }
};
}

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n <= 0) return {};
  PreplacedSolver s(n);
  s.hint = n > 12 ? 0 : (preplaced.empty() ? 14200 : (n <= 8 ? 128 : 2048));
  uint32_t ur = 0, uc = 0, d1 = 0, d2 = 0;
  for (const auto& [r, c] : preplaced) {
    if (r < 0 || r >= n || c < 0 || c >= n) return {};
    uint32_t rb = 1u << r, cb = 1u << c, b1 = 1u << (c + s.m - r), b2 = 1u << (c + r);
    if ((ur & rb) || (uc & cb) || (d1 & b1) || (d2 & b2)) return {};
    ur |= rb; uc |= cb; d1 |= b1; d2 |= b2; s.cur[r] = c;
  }
  uint32_t remRows = s.full ^ ur;
  if (!remRows) return {std::vector<int>(s.cur, s.cur + n)};
  s.dfs(remRows, uc, d1, d2);
  return std::move(s.res);
}
