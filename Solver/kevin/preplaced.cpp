#include <algorithm>
#include <cstdint>
#include "nqueens.h"

namespace {

inline int emptyBoardCap(int n) {
  constexpr uint64_t lo = 2ULL | (10ULL << 8) | (4ULL << 16) | (40ULL << 24) | (92ULL << 32);
  constexpr uint64_t hi = 352ULL | (724ULL << 16) | (2680ULL << 32) | (14200ULL << 48);
  return n <= 8 ? int((lo >> (8 * (n - 4))) & 0xff) : int((hi >> (16 * (n - 9))) & 0xffff);
}

struct OpenRow {
  uint16_t allowed;
  uint8_t row;
  uint8_t dist;
};

struct PreplacedSolver {
  int n;
  uint8_t board[12];
  OpenRow open[12];
  std::vector<std::vector<int>> res;

  explicit PreplacedSolver(int sz) : n(sz) {}

  template <bool Reflect>
  inline void emit() {
    auto& a = res.emplace_back(n);
    for (int r = 0; r < n; ++r) a[r] = board[r];
    if constexpr (Reflect) {
      auto& b = res.emplace_back(n);
      for (int r = 0; r < n; ++r) b[r] = n - 1 - board[r];
    }
  }

  void solveTwo(uint32_t rem) {
    const auto& f = open[0];
    const auto& l = open[1];
    if (rem & (rem << f.dist)) return;
    uint32_t av = f.allowed;
    if (l.allowed != rem) av &= rem ^ l.allowed;
    while (av) {
      uint32_t q = av & -av; av ^= q;
      board[f.row] = __builtin_ctz(q);
      board[l.row] = __builtin_ctz(rem ^ q);
      emit<false>();
    }
  }

  template <bool Reflect>
  void visit(const OpenRow* cur, uint32_t col, uint32_t dl, uint32_t dr, uint32_t av) {
    if (cur->dist == 0) {
      board[cur->row] = __builtin_ctz(av);
      emit<Reflect>();
      return;
    }
    const int d = cur->dist;
    const uint32_t nextAllowed = cur[1].allowed;
    while (av) {
      uint32_t q = av & -av; av ^= q;
      uint32_t nc = col | q, ndl = (dl | q) << d, ndr = (dr | q) >> d;
      uint32_t nav = nextAllowed & ~(nc | ndl | ndr);
      if (nav) {
        board[cur->row] = __builtin_ctz(q);
        visit<Reflect>(cur + 1, nc, ndl, ndr, nav);
      }
    }
  }
};
}  // namespace

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n < 4 || n > 12) return {};
  PreplacedSolver s(n);
  uint32_t fRow = 0, fCol = 0, sDiag = 0, dDiag = 0;
  for (const auto& [r, c] : preplaced) {
    if (r < 0 || r >= n || c < 0 || c >= n) return {};
    uint32_t rb = 1u << r, cb = 1u << c;
    if (fRow & rb) {
      if (s.board[r] != c) return {};
      continue;
    }
    uint32_t sb = cb << r, db = cb << (n - 1 - r);
    if ((fCol & cb) || (sDiag & sb) || (dDiag & db)) return {};
    fRow |= rb; fCol |= cb; sDiag |= sb; dDiag |= db;
    s.board[r] = static_cast<uint8_t>(c);
  }
  const uint32_t full = (1u << n) - 1u;
  int cnt = 0;
  for (int r = 0; r < n; ++r) {
    if (fRow & (1u << r)) continue;
    uint32_t av = full & ~(fCol | (sDiag >> r) | (dDiag >> (n - 1 - r)));
    if (!av) return {};
    if (cnt) s.open[cnt - 1].dist = static_cast<uint8_t>(r - s.open[cnt - 1].row);
    s.open[cnt++] = {static_cast<uint16_t>(av), static_cast<uint8_t>(r), 0};
  }
  if (cnt <= 1) {
    if (cnt == 1) s.board[s.open[0].row] = __builtin_ctz(s.open[0].allowed);
    s.emit<false>();
  } else if (cnt == 2) {
    s.solveTwo(full & ~fCol);
  } else if (fRow == 0) {
    s.res.reserve(emptyBoardCap(n));
    uint32_t half = (1u << (n >> 1)) - 1u;
    s.visit<true>(s.open, 0, 0, 0, half);
    if (n & 1) {
      uint32_t mid = 1u << (n >> 1);
      s.board[0] = static_cast<uint8_t>(n >> 1);
      s.visit<true>(s.open + 1, mid, mid << 1, mid >> 1, half & ~(mid >> 1));
    }
  } else {
    if (cnt >= 5) {
      int front = __builtin_popcount(s.open[0].allowed) * __builtin_popcount(s.open[1].allowed);
      int back = __builtin_popcount(s.open[cnt - 1].allowed) * __builtin_popcount(s.open[cnt - 2].allowed);
      if (back < front) {
        std::reverse(s.open, s.open + cnt);
        for (int i = 0; i + 1 < cnt; ++i) s.open[i].dist = static_cast<uint8_t>(s.open[i].row - s.open[i + 1].row);
        s.open[cnt - 1].dist = 0;
      }
    }
    s.visit<false>(s.open, 0, 0, 0, s.open[0].allowed);
  }
  return std::move(s.res);
}
