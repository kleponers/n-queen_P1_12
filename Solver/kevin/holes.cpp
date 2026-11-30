#include <algorithm>
#include <cstdint>
#include "nqueens.h"

namespace {

template <int N>
struct HolesSolver {
  static constexpr int M = N - 1;
  static constexpr uint32_t kFull = (1u << N) - 1u;
  static constexpr size_t kCap = N == 4 ? 2 : N == 5 ? 10 : N == 6 ? 4 : N == 7 ? 40
      : N == 8 ? 92 : N == 9 ? 352 : N == 10 ? 724 : N == 11 ? 2680 : 14200;

  uint16_t allow[N];
  uint8_t cur[N];
  int8_t matchCol[N];
  std::vector<std::vector<int>> res;

  template <bool Rev, bool Mirror>
  inline void emit() {
    if (res.empty()) res.reserve(kCap);
    auto& a = res.emplace_back(N);
    if constexpr (Rev) {
      for (int r = 0; r < N; ++r) a[M - r] = cur[r];
    } else {
      for (int r = 0; r < N; ++r) a[r] = cur[r];
    }
    if constexpr (Mirror) {
      auto& b = res.emplace_back(N);
      for (int r = 0; r < N; ++r) b[r] = M - a[r];
    }
  }

  template <int Row, bool Rev, bool Mirror>
  void visit(uint32_t col, uint32_t dl, uint32_t dr, uint32_t av) {
    if constexpr (Row + 1 == M) {
      uint32_t rem = kFull ^ col;
      if (rem & (rem << 1)) return;
      uint32_t fin = allow[M] & rem & ~((dl >> 1) | (dr << 1));
      if (!fin) return;
      if (fin != rem) av &= rem ^ fin;
      while (av) {
        uint32_t q = av & -av; av ^= q;
        cur[Row] = __builtin_ctz(q);
        cur[M] = __builtin_ctz(rem ^ q);
        emit<Rev, Mirror>();
      }
    } else if constexpr (Row + 2 == M) {
      while (av) {
        uint32_t q = av & -av; av ^= q;
        uint32_t nc = col | q, ndl = (dl | q) >> 1, ndr = (dr | q) << 1;
        uint32_t rem = kFull ^ nc;
        if (rem & (rem << 1)) continue;
        uint32_t fin = allow[M] & rem & ~((ndl >> 1) | (ndr << 1));
        if (!fin) continue;
        uint32_t av1 = allow[Row + 1] & ~(nc | ndl | ndr);
        if (fin != rem) av1 &= rem ^ fin;
        if (!av1) continue;
        cur[Row] = __builtin_ctz(q);
        while (av1) {
          uint32_t q1 = av1 & -av1; av1 ^= q1;
          cur[Row + 1] = __builtin_ctz(q1);
          cur[M] = __builtin_ctz(rem ^ q1);
          emit<Rev, Mirror>();
        }
      }
    } else {
      while (av) {
        uint32_t q = av & -av; av ^= q;
        uint32_t nc1 = col | q, dl1 = (dl | q) >> 1, dr1 = (dr | q) << 1;
        uint32_t av1 = allow[Row + 1] & ~(nc1 | dl1 | dr1);
        if (!av1) continue;
        cur[Row] = __builtin_ctz(q);
        while (av1) {
          uint32_t q1 = av1 & -av1; av1 ^= q1;
          uint32_t nc2 = nc1 | q1, dl2 = (dl1 | q1) >> 1, dr2 = (dr1 | q1) << 1;
          uint32_t av2 = allow[Row + 2] & ~(nc2 | dl2 | dr2);
          if (av2) {
            cur[Row + 1] = __builtin_ctz(q1);
            visit<Row + 2, Rev, Mirror>(nc2, dl2, dr2, av2);
          }
        }
      }
    }
  }

  bool augment(int r, uint32_t& vis) {
    for (uint32_t fm = allow[r] & ~vis; fm; ) {
      uint32_t b = fm & -fm; fm ^= b; vis |= b;
      int c = __builtin_ctz(b);
      if (matchCol[c] < 0 || augment(matchCol[c], vis)) { matchCol[c] = static_cast<int8_t>(r); return true; }
    }
    return false;
  }

  bool hasMatching() {
    for (int c = 0; c < N; ++c) matchCol[c] = -1;
    for (int r = 0; r < N; ++r) { uint32_t vis = 0; if (!augment(r, vis)) return false; }
    return true;
  }

  void dfsMRV(uint32_t remRows, uint32_t taken, uint32_t d1, uint32_t d2) {
    int bestRow = 0; uint32_t bestMask = 0;
    for (;;) {
      int bestCnt = 32;
      for (uint32_t rr = remRows; rr; ) {
        uint32_t rb = rr & -rr; rr ^= rb; int r = __builtin_ctz(rb);
        uint32_t f = allow[r] & ~(taken | (d1 >> (M - r)) | (d2 >> r));
        if (!f) return;
        int cnt = __builtin_popcount(f);
        if (cnt < bestCnt) { bestCnt = cnt; bestRow = r; bestMask = f; if (cnt == 1) break; }
      }
      remRows ^= (1u << bestRow);
      if (!remRows) {
        while (bestMask) {
          uint32_t b = bestMask & -bestMask; bestMask ^= b;
          cur[bestRow] = __builtin_ctz(b);
          emit<false, false>();
        }
        return;
      }
      if (bestCnt != 1) break;
      int c = __builtin_ctz(bestMask); cur[bestRow] = c;
      taken |= bestMask; d1 |= 1u << (c + M - bestRow); d2 |= 1u << (c + bestRow);
    }
    while (bestMask) {
      uint32_t b = bestMask & -bestMask; bestMask ^= b; int c = __builtin_ctz(b);
      cur[bestRow] = c;
      dfsMRV(remRows, taken | b, d1 | (1u << (c + M - bestRow)), d2 | (1u << (c + bestRow)));
    }
  }

  static inline uint32_t revBits(uint32_t x) {
    uint32_t y = 0;
    for (int i = 0; i < N; ++i) if (x & (1u << i)) y |= 1u << (M - i);
    return y;
  }

  std::vector<std::vector<int>> run(const std::vector<std::string>& grid) {
    int holes = 0, minPop = N;
    uint32_t colUnion = 0;
    bool mirrorSym = true;
    for (int r = 0; r < N; ++r) {
      uint32_t rm = 0;
      for (int c = 0; c < N; ++c) if (grid[r][c] != 'H') rm |= 1u << c; else ++holes;
      if (!rm) return {};
      allow[r] = static_cast<uint16_t>(rm);
      colUnion |= rm;
      int p = __builtin_popcount(rm);
      if (p < minPop) minPop = p;
      if (mirrorSym && revBits(rm) != rm) mirrorSym = false;
    }
    if (colUnion != kFull) return {};
    if (minPop <= 3 || holes * 5 >= N * N) {
      if (hasMatching()) dfsMRV(kFull, 0, 0, 0);
      return std::move(res);
    }
    int front = __builtin_popcount(allow[0]) * __builtin_popcount(allow[1]);
    int back = __builtin_popcount(allow[M]) * __builtin_popcount(allow[M - 1]);
    bool rev = back < front;
    if (rev) std::reverse(allow, allow + N);
    if (mirrorSym) {
      uint32_t half = (1u << (N >> 1)) - 1u;
      uint32_t av0 = allow[0] & half;
      if (rev) {
        if (av0) visit<0, true, true>(0, 0, 0, av0);
        if constexpr (N & 1) {
          uint32_t mid = 1u << (N >> 1);
          if (allow[0] & mid) {
            cur[0] = N >> 1;
            uint32_t av1 = allow[1] & half & ~(mid >> 1);
            if (av1) visit<1, true, true>(mid, mid >> 1, mid << 1, av1);
          }
        }
      } else {
        if (av0) visit<0, false, true>(0, 0, 0, av0);
        if constexpr (N & 1) {
          uint32_t mid = 1u << (N >> 1);
          if (allow[0] & mid) {
            cur[0] = N >> 1;
            uint32_t av1 = allow[1] & half & ~(mid >> 1);
            if (av1) visit<1, false, true>(mid, mid >> 1, mid << 1, av1);
          }
        }
      }
    } else {
      if (rev) visit<0, true, false>(0, 0, 0, allow[0]);
      else visit<0, false, false>(0, 0, 0, allow[0]);
    }
    return std::move(res);
  }
};
}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  switch (n) {
    case 1: return grid[0][0] == 'H' ? std::vector<std::vector<int>>{} : std::vector<std::vector<int>>{{0}};
    case 4: return HolesSolver<4>().run(grid);   case 5: return HolesSolver<5>().run(grid);
    case 6: return HolesSolver<6>().run(grid);   case 7: return HolesSolver<7>().run(grid);
    case 8: return HolesSolver<8>().run(grid);   case 9: return HolesSolver<9>().run(grid);
    case 10: return HolesSolver<10>().run(grid); case 11: return HolesSolver<11>().run(grid);
    case 12: return HolesSolver<12>().run(grid); default: return {};
  }
}
