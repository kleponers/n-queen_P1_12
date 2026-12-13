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
  std::vector<std::vector<int>> res;

  NormalD4() { res.reserve(kCap); }

  static inline uint64_t revRows(uint64_t k) {
    k = ((k & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((k >> 4) & 0x0f0f0f0f0f0f0f0fULL);
    k = ((k & 0x00ff00ff00ff00ffULL) << 8) | ((k >> 8) & 0x00ff00ff00ff00ffULL);
    k = ((k & 0x0000ffff0000ffffULL) << 16) | ((k >> 16) & 0x0000ffff0000ffffULL);
    return ((k << 32) | (k >> 32)) >> (64 - 4 * N);
  }

  inline void emitPair(int* a) {
    res.emplace_back(a, a + N);
    for (int r = 0; r < N; ++r) a[r] = M - a[r];
    res.emplace_back(a, a + N);
  }

  template <bool Corner>
  inline void emitOrbit() {
    int a[N];
    if constexpr (!Corner) {
      uint64_t o = 0, t = 0;
      for (int r = 0; r < N; ++r) {
        int c = cur[r];
        a[r] = c;
        o = (o << 4) | uint64_t(c);
        t |= uint64_t(r) << (4 * (M - c));
      }
      uint64_t r90 = kMir - t, ud = revRows(o), r180 = kMir - ud, r270 = revRows(t);
      if (r90 < o || t < o || ud < o || r180 < o || r270 < o || kMir - r270 < o) return;
      emitPair(a);
      if (r90 == o) return;
      for (int r = 0; r < N; ++r) a[cur[r]] = M - r;
      emitPair(a);
      if (r180 == o) return;
      for (int r = 0; r < N; ++r) a[r] = cur[M - r];
      emitPair(a);
      for (int r = 0; r < N; ++r) a[M - cur[r]] = r;
      emitPair(a);
    } else {
      for (int r = 0; r < N; ++r) a[r] = cur[r];
      emitPair(a);
      for (int r = 0; r < N; ++r) a[cur[r]] = M - r;
      emitPair(a);
      for (int r = 0; r < N; ++r) a[r] = cur[M - r];
      emitPair(a);
      for (int r = 0; r < N; ++r) a[M - cur[r]] = r;
      emitPair(a);
    }
  }

  template <int C0, int Row>
  static constexpr uint32_t rowAllow() {
    if constexpr (C0 == 0) return kFull;
    else if constexpr (Row == M) {
      constexpr uint32_t e = (1u << C0) - 1u;
      return kFull & ~(e | (e << (N - C0)));
    } else if constexpr (Row < C0 || Row > M - C0) return kSide;
    else return kFull;
  }

  template <int C0, int Row>
  static inline uint32_t cands(uint32_t col, uint32_t dl, uint32_t dr, int ban1) {
    uint32_t av = rowAllow<C0, Row>() & ~(col | dl | dr);
    if constexpr (C0 == 0) {
      if (Row <= ban1) av &= ~2u;
    } else if constexpr (Row == M - C0) {
      uint32_t need = kEdges & ~col;
      if (need == kEdges) return 0;
      if (need) av &= need;
    }
    return av;
  }

  template <int C0, int Row>
  void visit(uint32_t col, uint32_t dl, uint32_t dr, uint32_t av, int ban1) {
    if constexpr (Row + 1 == M) {
      uint32_t rem = kFull ^ col;
      if (rem & (rem << 1)) return;
      uint32_t fin = rowAllow<C0, M>() & rem & ~((dl >> 1) | (dr << 1));
      if (!fin) return;
      if (fin != rem) av &= rem ^ fin;
      while (av) {
        uint32_t q = av & -av; av ^= q;
        cur[Row] = __builtin_ctz(q);
        cur[M] = __builtin_ctz(rem ^ q);
        emitOrbit<C0 == 0>();
      }
    } else if constexpr (Row + 2 == M) {
      while (av) {
        uint32_t q = av & -av; av ^= q;
        uint32_t nc = col | q, ndl = (dl | q) >> 1, ndr = (dr | q) << 1;
        uint32_t rem = kFull ^ nc;
        if (rem & (rem << 1)) continue;
        uint32_t fin = rowAllow<C0, M>() & rem & ~((ndl >> 1) | (ndr << 1));
        if (!fin) continue;
        uint32_t av1 = cands<C0, Row + 1>(nc, ndl, ndr, ban1);
        if (fin != rem) av1 &= rem ^ fin;
        if (!av1) continue;
        cur[Row] = __builtin_ctz(q);
        while (av1) {
          uint32_t q1 = av1 & -av1; av1 ^= q1;
          cur[Row + 1] = __builtin_ctz(q1);
          cur[M] = __builtin_ctz(rem ^ q1);
          emitOrbit<C0 == 0>();
        }
      }
    } else {
      while (av) {
        uint32_t q = av & -av; av ^= q;
        uint32_t nc1 = col | q, dl1 = (dl | q) >> 1, dr1 = (dr | q) << 1;
        uint32_t av1 = cands<C0, Row + 1>(nc1, dl1, dr1, ban1);
        if (!av1) continue;
        cur[Row] = __builtin_ctz(q);
        while (av1) {
          uint32_t q1 = av1 & -av1; av1 ^= q1;
          uint32_t nc2 = nc1 | q1, dl2 = (dl1 | q1) >> 1, dr2 = (dr1 | q1) << 1;
          uint32_t av2 = cands<C0, Row + 2>(nc2, dl2, dr2, ban1);
          if (av2) {
            cur[Row + 1] = __builtin_ctz(q1);
            visit<C0, Row + 2>(nc2, dl2, dr2, av2, ban1);
          }
        }
      }
    }
  }

  template <int C0>
  void runC0() {
    cur[0] = C0;
    if constexpr (C0 == 0) {
      for (uint32_t av1 = kFull & ~3u; av1; ) {
        uint32_t q = av1 & -av1; av1 ^= q;
        int c1 = __builtin_ctz(q); cur[1] = c1;
        uint32_t nc = 1u | q, ndl = q >> 1, ndr = (2u | q) << 1;
        if (uint32_t av2 = cands<0, 2>(nc, ndl, ndr, c1)) visit<0, 2>(nc, ndl, ndr, av2, c1);
      }
    } else {
      constexpr uint32_t b0 = 1u << C0;
      if (uint32_t av1 = cands<C0, 1>(b0, b0 >> 1, b0 << 1, 0))
        visit<C0, 1>(b0, b0 >> 1, b0 << 1, av1, 0);
    }
    if constexpr (C0 + 1 < (N >> 1)) runC0<C0 + 1>();
  }

  std::vector<std::vector<int>> run() {
    runC0<0>();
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
