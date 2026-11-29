#include <cstdint>
#include "nqueens.h"

namespace {

template <int N>
struct NormalD4 {
  static constexpr int M = N - 1;
  static constexpr uint32_t kFull = (1u << N) - 1u;
  static constexpr uint32_t kEdges = 1u | (1u << M);
  static constexpr uint32_t kSide = kFull & ~kEdges;
  static constexpr uint64_t kMir = (0x111111111111ULL >> (4 * (12 - N))) * M;
  static constexpr size_t kCap = N == 4 ? 2 : N == 5 ? 10 : N == 6 ? 4 : N == 7 ? 40
      : N == 8 ? 92 : N == 9 ? 352 : N == 10 ? 724 : N == 11 ? 2680 : 14200;

  uint8_t cur[N];
  uint16_t allow[N];
  int lastSide;
  std::vector<std::vector<int>> res;

  NormalD4() { res.reserve(kCap); }

  static inline uint64_t revRows(uint64_t k) {
    k = ((k & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((k >> 4) & 0x0f0f0f0f0f0f0f0fULL);
    k = ((k & 0x00ff00ff00ff00ffULL) << 8) | ((k >> 8) & 0x00ff00ff00ff00ffULL);
    k = ((k & 0x0000ffff0000ffffULL) << 16) | ((k >> 16) & 0x0000ffff0000ffffULL);
    return ((k << 32) | (k >> 32)) >> (64 - 4 * N);
  }

  inline void emitPair(uint64_t k) {
    int a[N];
    for (int r = M; r >= 0; --r) { a[r] = int(k & 15); k >>= 4; }
    res.emplace_back(a, a + N);
    for (int r = 0; r < N; ++r) a[r] = M - a[r];
    res.emplace_back(a, a + N);
  }

  inline void emitOrbit() {
    uint64_t o = 0, t = 0;
    for (int r = 0; r < N; ++r) {
      o = (o << 4) | cur[r];
      t |= uint64_t(r) << (4 * (M - cur[r]));
    }
    uint64_t r90 = kMir - t, ud = revRows(o), r180 = kMir - ud, r270 = revRows(t);
    if (cur[0] != 0 && (r90 < o || t < o || ud < o || r180 < o || r270 < o || kMir - r270 < o))
      return;
    emitPair(o);
    if (r90 == o) return;
    emitPair(r90);
    if (r180 == o) return;
    emitPair(r180);
    emitPair(r270);
  }

  inline uint32_t cands(int r, uint32_t col, uint32_t dl, uint32_t dr) const {
    uint32_t av = allow[r] & ~(col | dl | dr);
    if (r == lastSide) {
      uint32_t need = kEdges & ~col;
      if (need == kEdges) return 0;
      if (need) av &= need;
    }
    return av;
  }

  template <int Row>
  void visit(uint32_t col, uint32_t dl, uint32_t dr, uint32_t av) {
    if constexpr (Row + 1 == M) {
      uint32_t rem = kFull ^ col;
      if (rem & (rem << 1)) return;
      uint32_t fin = allow[M] & rem & ~((dl >> 1) | (dr << 1));
      if (!fin) return;
      if (fin != rem) av &= rem ^ fin;
      while (av) {
        uint32_t q = av & -av; av ^= q;
        cur[Row] = __builtin_ctz(q); cur[M] = __builtin_ctz(rem ^ q);
        emitOrbit();
      }
    } else {
      while (av) {
        uint32_t q = av & -av; av ^= q;
        uint32_t nc = col | q, ndl = (dl | q) >> 1, ndr = (dr | q) << 1;
        uint32_t nav = cands(Row + 1, nc, ndl, ndr);
        if (nav) { cur[Row] = __builtin_ctz(q); visit<Row + 1>(nc, ndl, ndr, nav); }
      }
    }
  }

  std::vector<std::vector<int>> run() {
    for (int r = 0; r < N; ++r) allow[r] = kFull;
    lastSide = M; cur[0] = 0;
    for (uint32_t av1 = cands(1, 1u, 0u, 2u); av1; ) {
      uint32_t q = av1 & -av1; av1 ^= q;
      int c1 = __builtin_ctz(q); cur[1] = c1; allow[c1] &= ~2u;
      uint32_t nc = 1u | q, ndl = q >> 1, ndr = (2u | q) << 1;
      if (uint32_t av2 = cands(2, nc, ndl, ndr)) visit<2>(nc, ndl, ndr, av2);
    }
    for (int c0 = 1; c0 < (N >> 1); ++c0) {
      lastSide = M - c0; uint32_t e = (1u << c0) - 1u, b0 = 1u << c0;
      for (int r = 1; r < M; ++r) allow[r] = (r < c0 || r > lastSide) ? kSide : kFull;
      allow[M] = kFull & ~(e | (e << (N - c0))); cur[0] = c0;
      if (uint32_t av1 = cands(1, b0, b0 >> 1, b0 << 1)) visit<1>(b0, b0 >> 1, b0 << 1, av1);
    }
    return std::move(res);
  }
};
}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  switch (n) {
    case 1: return {{0}};
    case 4: return NormalD4<4>().run();   case 5: return NormalD4<5>().run();
    case 6: return NormalD4<6>().run();   case 7: return NormalD4<7>().run();
    case 8: return NormalD4<8>().run();   case 9: return NormalD4<9>().run();
    case 10: return NormalD4<10>().run(); case 11: return NormalD4<11>().run();
    case 12: return NormalD4<12>().run(); default: return {};
  }
}
