#include <cstdint>
#include <vector>

#include "nqueens.h"

namespace {

constexpr size_t kKnown[15] = {
    0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200, 73712, 365596};

struct NormalD4 {
  int n;
  uint32_t all;
  int cur[32]{};
  std::vector<std::vector<int>> res;

  explicit NormalD4(int sz) : n(sz), all((1u << sz) - 1u) {
    if (sz >= 0 && sz <= 14) res.reserve(kKnown[sz]);
  }

  inline void emitRot4(const int* a) {
    int r1[32], r2[32], r3[32];
    const int m = n - 1;
    for (int r = 0; r < n; ++r) {
      const int c = a[r];
      r1[c] = m - r;
      r2[m - r] = m - c;
      r3[m - c] = r;
    }
    res.emplace_back(a, a + n);
    res.emplace_back(r1, r1 + n);
    res.emplace_back(r2, r2 + n);
    res.emplace_back(r3, r3 + n);
  }

  inline void emitCorner() {
    int t[32];
    for (int r = 0; r < n; ++r) t[cur[r]] = r;
    if (cur[1] > t[1]) return;
    int cmp = 0;
    if (cur[1] == t[1]) {
      for (int r = 2; r < n; ++r) {
        if (cur[r] != t[r]) {
          cmp = (cur[r] < t[r]) ? -1 : 1;
          break;
        }
      }
      if (cmp > 0) return;
    } else {
      cmp = -1;
    }
    emitRot4(cur);
    if (cmp < 0) emitRot4(t);
  }

  inline void emitSide(int c0) {
    const int m = n - 1;
    int rL = 0, rR = 0, cB = cur[m];
    for (int r = 1; r < m; ++r) {
      if (cur[r] == 0) rL = r;
      else if (cur[r] == m) rR = r;
    }
    const bool tie = (cB == c0 || cB == m - c0 || rL == c0 || rL == m - c0 ||
                      rR == c0 || rR == m - c0);
    if (!tie) {
      emitRot4(cur);
      int mir[32];
      for (int r = 0; r < n; ++r) mir[r] = m - cur[r];
      emitRot4(mir);
      return;
    }

    int sym[8][32];
    for (int r = 0; r < n; ++r) {
      const int c = cur[r];
      sym[0][r] = c;
      sym[1][c] = m - r;
      sym[2][m - r] = m - c;
      sym[3][m - c] = r;
      sym[4][r] = m - c;
      sym[5][m - c] = m - r;
      sym[6][m - r] = c;
      sym[7][c] = r;
    }
    int eqCnt = 1;
    for (int k = 1; k < 8; ++k) {
      if (sym[k][0] != c0) continue;
      int cmp = 0;
      for (int r = 1; r < n; ++r) {
        if (sym[k][r] != sym[0][r]) {
          cmp = (sym[k][r] < sym[0][r]) ? -1 : 1;
          break;
        }
      }
      if (cmp < 0) return;
      if (cmp == 0) ++eqCnt;
    }
    for (int k = 0; k < 8; ++k) {
      bool dup = false;
      for (int j = 0; j < k && eqCnt > 1; ++j) {
        bool same = true;
        for (int r = 0; r < n; ++r) {
          if (sym[k][r] != sym[j][r]) {
            same = false;
            break;
          }
        }
        if (same) {
          dup = true;
          break;
        }
      }
      if (!dup) res.emplace_back(sym[k], sym[k] + n);
    }
  }

  void dfsCorner(int row, uint32_t cols, uint32_t dl, uint32_t dr, int c1) {
    uint32_t avail = all & ~(cols | dl | dr);
    if (row < c1) avail &= ~2u;
    if (!avail) return;
    const int next = row + 1;
    if (next == n - 1) {
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last = all & ~((cols | b) | ((dl | b) >> 1) | ((dr | b) << 1));
        if (last) {
          cur[row] = __builtin_ctz(b);
          cur[next] = __builtin_ctz(last);
          emitCorner();
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      cur[row] = __builtin_ctz(b);
      dfsCorner(next, cols | b, (dl | b) >> 1, (dr | b) << 1, c1);
    }
  }

  void dfsSide(int row, uint32_t cols, uint32_t dl, uint32_t dr,
               int c0, uint32_t sideMask, uint32_t botMask) {
    uint32_t avail = all & ~(cols | dl | dr);
    if (row < c0 || row > n - 1 - c0) avail &= sideMask;
    if (!avail) return;
    const int next = row + 1;
    if (next == n - 1) {
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last =
            botMask & ~((cols | b) | ((dl | b) >> 1) | ((dr | b) << 1));
        if (last) {
          cur[row] = __builtin_ctz(b);
          cur[next] = __builtin_ctz(last);
          emitSide(c0);
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      cur[row] = __builtin_ctz(b);
      dfsSide(next, cols | b, (dl | b) >> 1, (dr | b) << 1, c0, sideMask, botMask);
    }
  }

  void run() {
    cur[0] = 0;
    for (int c1 = 2; c1 < n; ++c1) {
      cur[1] = c1;
      const uint32_t b0 = 1u, b1 = 1u << c1;
      dfsCorner(2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1, c1);
    }

    const uint32_t sideMask = all & ~(1u | (1u << (n - 1)));
    const int half = n >> 1;
    for (int c0 = 1; c0 < half; ++c0) {
      cur[0] = c0;
      const uint32_t b0 = 1u << c0;
      const uint32_t botMask =
          all & ~(((1u << c0) - 1u) | (((1u << c0) - 1u) << (n - c0)));
      dfsSide(1, b0, b0 >> 1, b0 << 1, c0, sideMask, botMask);
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n <= 0 || n == 2 || n == 3) return {};
  if (n == 1) return {{0}};
  NormalD4 solver(n);
  solver.run();
  return std::move(solver.res);
}
