#include <cstdint>
#include "nqueens.h"

namespace {

struct HolesSolver {
  int n, m, c0;
  uint32_t full;
  uint16_t allowed[16], rowMask[16];
  uint8_t cur[16], holeImg[16][16];
  int8_t matchCol[16];
  std::vector<std::vector<int>> res;

  explicit HolesSolver(int sz) : n(sz), m(sz - 1), full((1u << sz) - 1u) {}

  inline void emitArr(const uint8_t* p) {
    if (res.empty() && n <= 12) res.reserve(14200);
    res.emplace_back(p, p + n);
  }

  bool augment(int r, uint32_t& vis) {
    for (uint32_t fm = allowed[r] & ~vis; fm; ) {
      uint32_t b = fm & -fm; fm ^= b; vis |= b;
      int c = __builtin_ctz(b);
      if (matchCol[c] < 0 || augment(matchCol[c], vis)) { matchCol[c] = r; return true; }
    }
    return false;
  }

  bool hasMatching() {
    for (int c = 0; c < n; ++c) matchCol[c] = -1;
    for (int r = 0; r < n; ++r) { uint32_t vis = 0; if (!augment(r, vis)) return false; }
    return true;
  }

  void dfsMRV(uint32_t remRows, uint32_t taken, uint32_t d1, uint32_t d2) {
    int bestRow = 0; uint32_t bestMask = 0;
    for (;;) {
      int bestCnt = 32;
      for (uint32_t rr = remRows; rr; ) {
        uint32_t rb = rr & -rr; rr ^= rb; int r = __builtin_ctz(rb);
        uint32_t f = allowed[r] & ~(taken | (d1 >> (m - r)) | (d2 >> r));
        if (!f) return;
        int cnt = __builtin_popcount(f);
        if (cnt < bestCnt) { bestCnt = cnt; bestRow = r; bestMask = f; if (cnt == 1) break; }
      }
      remRows ^= (1u << bestRow);
      if (!remRows) {
        while (bestMask) { uint32_t b = bestMask & -bestMask; bestMask ^= b; cur[bestRow] = __builtin_ctz(b); emitArr(cur); }
        return;
      }
      if (bestCnt != 1) break;
      int c = __builtin_ctz(bestMask); cur[bestRow] = c;
      taken |= bestMask; d1 |= 1u << (c + m - bestRow); d2 |= 1u << (c + bestRow);
    }
    while (bestMask) {
      uint32_t b = bestMask & -bestMask; bestMask ^= b; int c = __builtin_ctz(b); cur[bestRow] = c;
      dfsMRV(remRows, taken | b, d1 | (1u << (c + m - bestRow)), d2 | (1u << (c + bestRow)));
    }
  }

  void buildHoleImages() {
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c) {
        const int ir[8] = {r, r, m - r, m - r, c, c, m - c, m - c};
        const int ic[8] = {c, m - c, c, m - c, r, m - r, r, m - r};
        uint8_t bits = 0;
        for (int t = 0; t < 8; ++t) if (!((allowed[ir[t]] >> ic[t]) & 1u)) bits |= uint8_t(1u << t);
        holeImg[r][c] = bits;
      }
  }

  void emitSym(uint32_t alive) {
    uint8_t q[8][16]; uint64_t key[8];
    for (int r = 0; r < n; ++r) { q[0][r] = cur[r]; q[4][cur[r]] = r; }
    for (int b = 0; b < 8; b += 4)
      for (int r = 0; r < n; ++r) {
        q[b + 1][r] = m - q[b][r]; q[b + 2][r] = q[b][m - r]; q[b + 3][r] = m - q[b][m - r];
      }
    for (int i = 0; i < 8; ++i) {
      uint64_t k = 0; for (int r = 0; r < n; ++r) k = (k << 4) | q[i][r];
      key[i] = k;
    }
    for (int i = 1; i < 8; ++i) if (q[i][0] == c0 && key[i] < key[0]) return;
    for (int i = 0; i < 8; ++i) {
      if (!((alive >> i) & 1u)) continue;
      bool dup = false;
      for (int j = 0; j < i && !dup; ++j) dup = (key[j] == key[i]);
      if (!dup) emitArr(q[i]);
    }
  }

  void dfsSym(int r, uint32_t col, uint32_t dl, uint32_t dr, uint32_t alive) {
    uint32_t av = rowMask[r] & ~(col | dl | dr);
    if (r == m - 1) {
      uint32_t rem2 = full ^ col;
      if (rem2 & (rem2 << 1)) return;
      uint32_t fin = rowMask[m] & rem2 & ~((dl >> 1) | (dr << 1));
      if (!fin) return;
      if (fin != rem2) av &= rem2 ^ fin;
      while (av) {
        uint32_t b = av & -av; av ^= b; int c = __builtin_ctz(b);
        uint32_t a1 = alive & ~holeImg[r][c]; if (!a1) continue;
        int ce = __builtin_ctz(rem2 ^ b);
        uint32_t a2 = a1 & ~holeImg[m][ce]; if (!a2) continue;
        cur[r] = c; cur[m] = ce; emitSym(a2);
      }
      return;
    }
    while (av) {
      uint32_t b = av & -av; av ^= b; int c = __builtin_ctz(b);
      uint32_t a = alive & ~holeImg[r][c]; if (!a) continue;
      cur[r] = c; dfsSym(r + 1, col | b, (dl | b) >> 1, (dr | b) << 1, a);
    }
  }

  void runSym() {
    buildHoleImages();
    c0 = 0; cur[0] = 0;
    if (uint32_t a0 = 0xFFu & ~holeImg[0][0]) {
      for (int r = 2; r < n; ++r) rowMask[r] = full;
      for (int c1 = 2; c1 < n; ++c1) {
        rowMask[c1] &= ~2u;
        uint32_t a1 = a0 & ~holeImg[1][c1]; if (!a1) continue;
        cur[1] = c1; uint32_t b1 = 1u << c1;
        dfsSym(2, 1u | b1, b1 >> 1, (2u | b1) << 1, a1);
      }
    }
    uint32_t edges = 1u | (1u << m);
    for (c0 = 1; c0 < (n >> 1); ++c0) {
      uint32_t a = 0xFFu & ~holeImg[0][c0]; if (!a) continue;
      for (int r = 1; r < m; ++r) rowMask[r] = (r < c0 || r > m - c0) ? (full & ~edges) : full;
      uint32_t e = (1u << c0) - 1u, b0 = 1u << c0;
      rowMask[m] = full & ~(e | (e << (n - c0))); cur[0] = c0;
      dfsSym(1, b0, b0 >> 1, b0 << 1, a);
    }
  }
};
}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  HolesSolver s(n);
  int holes = 0; uint32_t colUnion = 0;
  for (int r = 0; r < n; ++r) {
    uint32_t rm = 0;
    for (int c = 0; c < n; ++c) if (grid[r][c] != 'H') rm |= 1u << c; else ++holes;
    if (!rm) return {};
    s.allowed[r] = rm; colUnion |= rm;
  }
  if (colUnion != s.full) return {};
  if (n >= 5 && n <= 12 && holes * 10 < n * n) s.runSym();
  else if (s.hasMatching()) s.dfsMRV(s.full, 0, 0, 0);
  return std::move(s.res);
}
