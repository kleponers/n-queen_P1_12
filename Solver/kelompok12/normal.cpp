#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

constexpr int kMaxN = 16;
constexpr int kFundCap = 2048;

struct Fundamental {
  uint8_t cols[kMaxN];
  uint8_t mask;
};

Fundamental g_fundBuf[kFundCap];
uint32_t g_rowMask[kMaxN];
uint32_t g_rowBit[kMaxN];
int g_n;
int g_m;
int g_endRow;
int g_keyCol;
int g_sideDeadline;
uint32_t g_lastMask;
uint32_t g_sideBits;
int g_fundCount;
size_t g_totalSols;
std::vector<Fundamental>* g_spillPtr;

inline void applyD4(int k, const uint8_t* src, uint8_t* dst, int n) {
  const int m = n - 1;
  switch (k) {
    case 0:
      for (int r = 0; r < n; ++r) dst[r] = src[r];
      break;
    case 1:
      for (int r = 0; r < n; ++r) dst[r] = static_cast<uint8_t>(m - src[r]);
      break;
    case 2:
      for (int r = 0; r < n; ++r) dst[m - r] = src[r];
      break;
    case 3:
      for (int r = 0; r < n; ++r) dst[m - r] = static_cast<uint8_t>(m - src[r]);
      break;
    case 4:
      for (int r = 0; r < n; ++r) dst[src[r]] = static_cast<uint8_t>(r);
      break;
    case 5:
      for (int r = 0; r < n; ++r) dst[src[r]] = static_cast<uint8_t>(m - r);
      break;
    case 6:
      for (int r = 0; r < n; ++r) dst[m - src[r]] = static_cast<uint8_t>(r);
      break;
    default:
      for (int r = 0; r < n; ++r) dst[m - src[r]] = static_cast<uint8_t>(m - r);
      break;
  }
}

inline int cmpBoard(const uint8_t* a, const uint8_t* b, int n) {
  for (int r = 0; r < n; ++r) {
    if (a[r] != b[r]) return a[r] < b[r] ? -1 : 1;
  }
  return 0;
}

inline void storeDecoded(uint8_t mask, int orbitSize) {
  Fundamental* dst = nullptr;
  if (__builtin_expect(g_fundCount < kFundCap, 1)) {
    dst = &g_fundBuf[g_fundCount++];
  } else {
    g_spillPtr->emplace_back();
    dst = &g_spillPtr->back();
  }
  const int n = g_n;
  for (int r = 0; r < n; ++r) dst->cols[r] = static_cast<uint8_t>(__builtin_ctz(g_rowBit[r]));
  dst->mask = mask;
  g_totalSols += static_cast<size_t>(orbitSize);
}

inline void storeCols(const uint8_t* cols, uint8_t mask, int orbitSize) {
  Fundamental* dst = nullptr;
  if (__builtin_expect(g_fundCount < kFundCap, 1)) {
    dst = &g_fundBuf[g_fundCount++];
  } else {
    g_spillPtr->emplace_back();
    dst = &g_spillPtr->back();
  }
  const int n = g_n;
  for (int r = 0; r < n; ++r) dst->cols[r] = cols[r];
  dst->mask = mask;
  g_totalSols += static_cast<size_t>(orbitSize);
}

__attribute__((noinline)) void onCornerLeaf() {
  const int c1 = g_keyCol;
  if (g_rowBit[c1] != 2u) {
    storeDecoded(0xFFu, 8);
    return;
  }
  const int n = g_n;
  uint8_t cols[kMaxN], inv[kMaxN];
  for (int r = 0; r < n; ++r) {
    const uint8_t c = static_cast<uint8_t>(__builtin_ctz(g_rowBit[r]));
    cols[r] = c;
    inv[c] = static_cast<uint8_t>(r);
  }
  const int cmp = cmpBoard(cols, inv, n);
  if (cmp > 0) return;
  storeCols(cols, cmp == 0 ? 0x69u : 0xFFu, cmp == 0 ? 4 : 8);
}

__attribute__((noinline)) void onInteriorLeaf() {
  const int c0 = g_keyCol;
  const int m = g_m;
  const uint32_t tieBot = (1u << c0) | (1u << (m - c0));
  if (((g_rowBit[m] & tieBot) | ((g_rowBit[c0] | g_rowBit[m - c0]) & g_sideBits)) == 0u) {
    storeDecoded(0xFFu, 8);
    return;
  }
  const int n = g_n;
  uint8_t imgs[8][kMaxN];
  for (int r = 0; r < n; ++r) imgs[0][r] = static_cast<uint8_t>(__builtin_ctz(g_rowBit[r]));
  for (int k = 1; k < 8; ++k) {
    applyD4(k, imgs[0], imgs[k], n);
    if (cmpBoard(imgs[k], imgs[0], n) < 0) return;
  }
  uint8_t mask = 1u;
  int orbitSize = 1;
  for (int k = 1; k < 8; ++k) {
    bool dup = false;
    for (int j = 0; j < k; ++j) {
      if (((mask >> j) & 1u) && cmpBoard(imgs[k], imgs[j], n) == 0) {
        dup = true;
        break;
      }
    }
    if (!dup) {
      mask |= static_cast<uint8_t>(1u << k);
      ++orbitSize;
    }
  }
  storeCols(imgs[0], mask, orbitSize);
}

void dfsCorner(int row, uint32_t col, uint32_t d1, uint32_t d2) {
  uint32_t avail = g_rowMask[row] & ~(col | d1 | d2);
  if (row == g_endRow) {
    if (!avail) return;
    const uint32_t lastBase = g_lastMask & ~(col | (d1 << 1) | (d2 >> 1));
    if (!lastBase) return;
    if ((lastBase & (lastBase - 1u)) == 0u) {
      const uint32_t b = avail & ~(lastBase | (lastBase << 1) | (lastBase >> 1));
      if (b) {
        g_rowBit[row] = b;
        g_rowBit[row + 1] = lastBase;
        onCornerLeaf();
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      const uint32_t last = lastBase & ~(b | (b << 1) | (b >> 1));
      if (last) {
        g_rowBit[row] = b;
        g_rowBit[row + 1] = last;
        onCornerLeaf();
      }
    }
    return;
  }
  while (avail) {
    const uint32_t b = avail & -avail;
    avail ^= b;
    g_rowBit[row] = b;
    dfsCorner(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1);
  }
}

void dfsInterior(int row, uint32_t col, uint32_t d1, uint32_t d2) {
  uint32_t avail = g_rowMask[row] & ~(col | d1 | d2);
  if (!avail) return;

  // Batas kolom tepi (0 dan n-1): wajib terpasang sebelum baris sideDeadline = n - c0.
  const int dl = g_sideDeadline;
  if (row >= dl - 2) {
    if (row == dl - 2) {
      if ((col & g_sideBits) == 0u) {
        avail &= g_sideBits;
        if (!avail) return;
      }
    } else if (row == dl - 1) {
      const uint32_t miss = g_sideBits & ~col;
      if (miss) {
        if (miss == g_sideBits) return;
        avail &= miss;
        if (!avail) return;
      }
    }
  }

  if (row == g_endRow) {
    const uint32_t lastBase = g_lastMask & ~(col | (d1 << 1) | (d2 >> 1));
    if (!lastBase) return;
    if ((lastBase & (lastBase - 1u)) == 0u) {
      const uint32_t b = avail & ~(lastBase | (lastBase << 1) | (lastBase >> 1));
      if (b) {
        g_rowBit[row] = b;
        g_rowBit[row + 1] = lastBase;
        onInteriorLeaf();
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      const uint32_t last = lastBase & ~(b | (b << 1) | (b >> 1));
      if (last) {
        g_rowBit[row] = b;
        g_rowBit[row + 1] = last;
        onInteriorLeaf();
      }
    }
    return;
  }

  while (avail) {
    const uint32_t b = avail & -avail;
    avail ^= b;
    g_rowBit[row] = b;
    dfsInterior(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1);
  }
}

template <bool Debug>
std::vector<std::vector<int>> materialize(const std::vector<Fundamental>& spillBuf) {
  std::vector<std::vector<int>> out;
  out.reserve(g_totalSols);
  const int n = g_n;
  const int m = g_m;

  auto emit = [&](const Fundamental& f) {
    const uint8_t* src = f.cols;
    int buf[kMaxN];
    if (f.mask == 0xFFu) {
      for (int r = 0; r < n; ++r) buf[r] = src[r];
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));

      for (int r = 0; r < n; ++r) buf[r] = m - src[r];
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));

      for (int r = 0; r < n; ++r) buf[m - r] = src[r];
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));

      for (int r = 0; r < n; ++r) buf[m - r] = m - src[r];
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));

      for (int r = 0; r < n; ++r) buf[src[r]] = r;
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));

      for (int r = 0; r < n; ++r) buf[src[r]] = m - r;
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));

      for (int r = 0; r < n; ++r) buf[m - src[r]] = r;
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));

      for (int r = 0; r < n; ++r) buf[m - src[r]] = m - r;
      out.emplace_back(buf, buf + n);
      if constexpr (Debug) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
    } else {
      uint8_t tmp[kMaxN];
      for (int k = 0; k < 8; ++k) {
        if (!((f.mask >> k) & 1u)) continue;
        applyD4(k, src, tmp, n);
        for (int r = 0; r < n; ++r) buf[r] = tmp[r];
        out.emplace_back(buf, buf + n);
        if constexpr (Debug) {
          snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        }
      }
    }
  };

  for (int i = 0; i < g_fundCount; ++i) emit(g_fundBuf[i]);
  for (const auto& f : spillBuf) emit(f);
  return out;
}

}

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n <= 0 || n > kMaxN) return {};
  if (n == 1) {
    std::vector<std::vector<int>> out;
    out.reserve(1);
    out.emplace_back(1, 0);
    NQ_SNAPSHOT(nq::queensOf(out[0]), "solution 1");
    return out;
  }
  if (n < 4) return {};

  std::vector<Fundamental> spillBuf;
  g_n = n;
  g_m = n - 1;
  g_endRow = n - 2;
  g_fundCount = 0;
  g_totalSols = 0;
  g_spillPtr = &spillBuf;

  const uint32_t full = (1u << n) - 1u;
  g_sideBits = 1u | (1u << g_m);

  // Simetri dihedral D4 (8x): ratu sudut (0,0) lalu non-sudut berjarak tepi minimum c0.
  g_rowBit[0] = 1u;
  g_lastMask = full;
  for (int c1 = 2; c1 < n; ++c1) {
    g_keyCol = c1;
    g_rowBit[1] = 1u << c1;
    for (int r = 2; r < n; ++r) g_rowMask[r] = (r < c1) ? (full & ~2u) : full;
    const uint32_t b0 = 1u;
    const uint32_t b1 = 1u << c1;
    dfsCorner(2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1);
  }

  const uint32_t noSides = full & ~g_sideBits;
  const int maxC0 = (n - 2) >> 1;
  for (int c0 = 1; c0 <= maxC0; ++c0) {
    const uint32_t b0 = 1u << c0;
    g_keyCol = c0;
    g_sideDeadline = n - c0;
    g_rowBit[0] = b0;
    for (int r = 1; r < n - 1; ++r) {
      g_rowMask[r] = (r < c0 || r >= n - c0) ? noSides : full;
    }
    g_lastMask = ((1u << (n - 2 * c0)) - 1u) << c0;
    g_rowMask[n - 1] = g_lastMask;
    dfsInterior(1, b0, b0 << 1, b0 >> 1);
  }

  if (snapshotsEnabled()) return materialize<true>(spillBuf);
  return materialize<false>(spillBuf);
}
