#include <algorithm>
#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

constexpr int kMaxN = 16;
constexpr int kFundCap = 2048;
constexpr size_t kSolBufCap = 262144;
constexpr long long kSnapshotEvery = 500;

struct Fundamental {
  uint8_t cols[kMaxN];
  uint8_t mask;
};

Fundamental g_fundBuf[kFundCap];
uint8_t g_solBuf[kSolBufCap];

inline void applyD4(int k, const uint8_t* src, uint8_t* dst, int n) {
  const int m = n - 1;
  switch (k) {
    case 0: for (int r = 0; r < n; ++r) dst[r] = src[r]; break;
    case 1: for (int r = 0; r < n; ++r) dst[r] = static_cast<uint8_t>(m - src[r]); break;
    case 2: for (int r = 0; r < n; ++r) dst[m - r] = src[r]; break;
    case 3: for (int r = 0; r < n; ++r) dst[m - r] = static_cast<uint8_t>(m - src[r]); break;
    case 4: for (int r = 0; r < n; ++r) dst[src[r]] = static_cast<uint8_t>(r); break;
    case 5: for (int r = 0; r < n; ++r) dst[src[r]] = static_cast<uint8_t>(m - r); break;
    case 6: for (int r = 0; r < n; ++r) dst[m - src[r]] = static_cast<uint8_t>(r); break;
    default: for (int r = 0; r < n; ++r) dst[m - src[r]] = static_cast<uint8_t>(m - r); break;
  }
}

inline int cmpBoard(const uint8_t* a, const uint8_t* b, int n) {
  for (int r = 0; r < n; ++r) {
    if (a[r] != b[r]) return a[r] < b[r] ? -1 : 1;
  }
  return 0;
}

class HolesSolver {
 public:
  HolesSolver(int n, const std::vector<std::string>& grid)
      : n_(n), m_(n - 1), full_(n > 0 ? ((1u << n) - 1u) : 0u), grid_(grid) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0 || n_ > kMaxN || static_cast<int>(grid_.size()) != n_) return {};

    int holeCount = 0;
    int minLineFree = n_;
    for (int c = 0; c < n_; ++c) colAllowed_[c] = 0u;

    for (int r = 0; r < n_; ++r) {
      if (static_cast<int>(grid_[r].size()) != n_) return {};
      uint32_t mask = 0u;
      const std::string& row = grid_[r];
      for (int c = 0; c < n_; ++c) {
        if (row[c] != 'H') {
          mask |= (1u << c);
          colAllowed_[c] |= (1u << r);
        } else {
          ++holeCount;
        }
      }
      if (!mask) return {};
      rowAllowed_[r] = mask;
      const int cnt = __builtin_popcount(mask);
      if (cnt < minLineFree) minLineFree = cnt;
    }

    for (int c = 0; c < n_; ++c) {
      if (!colAllowed_[c]) return {};
      const int cnt = __builtin_popcount(colAllowed_[c]);
      if (cnt < minLineFree) minLineFree = cnt;
    }

    if (holeCount == 0) return solveNormalD4();

    // Teorema Hall: kegagalan matching saat semua baris/kolom tidak kosong butuh >= 2n - 2 lubang.
    if (holeCount >= 2 * n_ - 2 && !hasPerfectMatching()) return {};

    solCount_ = 0;
    spilled_ = false;
    spilledSols_.clear();
    const bool debug = snapshotsEnabled();

    if (n_ >= 4 && holeCount * 5 < n_ * n_ && minLineFree >= n_ - 3 && !debug) {
      runSparseShift();
      return materializeSolutions();
    }

    for (int r = 0; r < n_; ++r) {
      cur_[r] = -1;
      remRows_[r] = r;
    }

    if (debug) {
      dfsBiAlgX<true>(n_, 0u, 0u, 0u, 0u, 0u);
    } else {
      dfsBiAlgX<false>(n_, 0u, 0u, 0u, 0u, 0u);
    }
    return materializeSolutions();
  }

 private:
  int n_;
  int m_;
  uint32_t full_;
  const std::vector<std::string>& grid_;

  uint32_t rowAllowed_[kMaxN];
  uint32_t colAllowed_[kMaxN];
  uint32_t shiftAllowed_[kMaxN];
  int cur_[kMaxN];
  int remRows_[kMaxN];

  size_t solCount_ = 0;
  bool spilled_ = false;
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> spilledSols_;

  uint32_t rowMask_[kMaxN];
  uint32_t rowBit_[kMaxN];
  uint32_t sideBits_ = 0;
  uint32_t lastMask_ = 0;
  int endRow_ = 0;
  int keyCol_ = 0;
  int sideDeadline_ = 0;
  int fundCount_ = 0;
  size_t totalSols_ = 0;

  bool kuhnAugment(int r, uint32_t& visited, int matchCol[kMaxN]) const {
    uint32_t avail = rowAllowed_[r] & ~visited;
    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      visited |= bit;
      const int c = __builtin_ctz(bit);
      if (matchCol[c] == -1 || kuhnAugment(matchCol[c], visited, matchCol)) {
        matchCol[c] = r;
        return true;
      }
    }
    return false;
  }

  bool hasPerfectMatching() const {
    int matchCol[kMaxN];
    for (int c = 0; c < n_; ++c) matchCol[c] = -1;
    for (int r = 0; r < n_; ++r) {
      uint32_t visited = 0;
      if (!kuhnAugment(r, visited, matchCol)) return false;
    }
    return true;
  }

  void spillToVector() {
    const size_t n = static_cast<size_t>(n_);
    spilledSols_.reserve(solCount_ + 64);
    int buf[kMaxN];
    for (size_t i = 0; i < solCount_; ++i) {
      const uint8_t* src = g_solBuf + i * n;
      for (int r = 0; r < n_; ++r) buf[r] = src[r];
      spilledSols_.emplace_back(buf, buf + n_);
    }
    spilled_ = true;
    solCount_ = 0;
  }

  template <bool Debug>
  inline void recordSolution() {
    const size_t n = static_cast<size_t>(n_);
    if (__builtin_expect(!spilled_, 1)) {
      if (__builtin_expect((solCount_ + 1) * n <= kSolBufCap, 1)) {
        uint8_t* dst = g_solBuf + solCount_ * n;
        for (int r = 0; r < n_; ++r) dst[r] = static_cast<uint8_t>(cur_[r]);
        ++solCount_;
        if constexpr (Debug) {
          std::vector<std::pair<int, int>> qs;
          qs.reserve(n);
          for (int r = 0; r < n_; ++r) qs.emplace_back(r, cur_[r]);
          snapshot(qs, "solution " + std::to_string(solCount_));
        }
        return;
      }
      spillToVector();
    }
    spilledSols_.emplace_back(cur_, cur_ + n_);
    if constexpr (Debug) {
      snapshot(nq::queensOf(spilledSols_.back()),
               "solution " + std::to_string(spilledSols_.size()));
    }
  }

  std::vector<std::vector<int>> materializeSolutions() {
    if (spilled_) return std::move(spilledSols_);
    std::vector<std::vector<int>> out;
    out.reserve(solCount_);
    const int n = n_;
    int buf[kMaxN];
    for (size_t i = 0; i < solCount_; ++i) {
      const uint8_t* src = g_solBuf + i * static_cast<size_t>(n);
      for (int r = 0; r < n; ++r) buf[r] = src[r];
      out.emplace_back(buf, buf + n);
    }
    return out;
  }

  void recordDeadEnd(const std::string& reason) {
    if (++deadEnds_ == 1 || deadEnds_ % kSnapshotEvery == 0) {
      std::vector<std::pair<int, int>> partial;
      partial.reserve(static_cast<size_t>(n_));
      for (int r = 0; r < n_; ++r) {
        if (cur_[r] >= 0) partial.emplace_back(r, cur_[r]);
      }
      snapshot(partial, reason);
    }
  }

  template <int Orient>
  void dfsShift(int step, uint32_t used, uint32_t d1, uint32_t d2) {
    uint32_t avail = shiftAllowed_[step] & ~(used | d1 | d2);
    if (!avail) return;
    if (step == n_ - 2) {
      const uint32_t lastBase = shiftAllowed_[n_ - 1] & ~(used | (d1 << 1) | (d2 >> 1));
      if (!lastBase) return;
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last = lastBase & ~(b | (b << 1) | (b >> 1));
        if (last) {
          const int v0 = __builtin_ctz(b);
          const int v1 = __builtin_ctz(last);
          if constexpr (Orient == 0) {
            cur_[n_ - 2] = v0;
            cur_[n_ - 1] = v1;
          } else if constexpr (Orient == 1) {
            cur_[1] = v0;
            cur_[0] = v1;
          } else if constexpr (Orient == 2) {
            cur_[v0] = n_ - 2;
            cur_[v1] = n_ - 1;
          } else {
            cur_[v0] = 1;
            cur_[v1] = 0;
          }
          recordSolution<false>();
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      const int v = __builtin_ctz(b);
      if constexpr (Orient == 0) cur_[step] = v;
      else if constexpr (Orient == 1) cur_[m_ - step] = v;
      else if constexpr (Orient == 2) cur_[v] = step;
      else cur_[v] = m_ - step;
      dfsShift<Orient>(step + 1, used | b, (d1 | b) << 1, (d2 | b) >> 1);
    }
  }

  void runSparseShift() {
    auto score = [&](int o) -> int {
      auto lineAt = [&](int s) -> uint32_t {
        if (o == 0) return rowAllowed_[s];
        if (o == 1) return rowAllowed_[m_ - s];
        if (o == 2) return colAllowed_[s];
        return colAllowed_[m_ - s];
      };
      return 4 * __builtin_popcount(lineAt(0)) + 2 * __builtin_popcount(lineAt(1)) +
             __builtin_popcount(lineAt(2));
    };
    int bestO = 0, bestSc = score(0);
    for (int o = 1; o < 4; ++o) {
      const int sc = score(o);
      if (sc < bestSc) {
        bestSc = sc;
        bestO = o;
      }
    }
    for (int s = 0; s < n_; ++s) {
      if (bestO == 0) shiftAllowed_[s] = rowAllowed_[s];
      else if (bestO == 1) shiftAllowed_[s] = rowAllowed_[m_ - s];
      else if (bestO == 2) shiftAllowed_[s] = colAllowed_[s];
      else shiftAllowed_[s] = colAllowed_[m_ - s];
    }
    if (bestO == 0) dfsShift<0>(0, 0u, 0u, 0u);
    else if (bestO == 1) dfsShift<1>(0, 0u, 0u, 0u);
    else if (bestO == 2) dfsShift<2>(0, 0u, 0u, 0u);
    else dfsShift<3>(0, 0u, 0u, 0u);
  }

  inline uint32_t availRow(int r, uint32_t colMask, uint32_t diagSum, uint32_t diagDiffRow) const {
    return rowAllowed_[r] & ~(colMask | (diagSum >> r) | (diagDiffRow >> (m_ - r)));
  }

  inline uint32_t availCol(int c, uint32_t rowMask, uint32_t diagSum, uint32_t diagDiffCol) const {
    return colAllowed_[c] & ~(rowMask | (diagSum >> c) | (diagDiffCol >> (m_ - c)));
  }

  // Bidirectional Bitmask Algorithm X: propagasi unit baris/kolom dan MRV dua arah.
  template <bool Debug>
  void dfsBiAlgX(int rem, uint32_t rowMask, uint32_t colMask, uint32_t diagSum,
                 uint32_t diagDiffRow, uint32_t diagDiffCol) {
    if (rem == 1) {
      const int r = remRows_[0];
      const uint32_t a = availRow(r, colMask, diagSum, diagDiffRow);
      if (a) {
        cur_[r] = __builtin_ctz(a);
        recordSolution<Debug>();
        if constexpr (Debug) cur_[r] = -1;
      } else if constexpr (Debug) {
        recordDeadEnd("dead end at row " + std::to_string(r));
      }
      return;
    }

    if (rem == 2) {
      const int r0 = remRows_[0];
      const int r1 = remRows_[1];
      const int d1s0 = m_ - r0;
      const int d1s1 = m_ - r1;
      uint32_t a0 = availRow(r0, colMask, diagSum, diagDiffRow);
      if (!a0) return;
      const uint32_t a1Base = availRow(r1, colMask, diagSum, diagDiffRow);
      if (!a1Base) return;
      while (a0) {
        const uint32_t b0 = a0 & -a0;
        a0 ^= b0;
        const uint32_t a1 =
            a1Base & ~(b0 | ((b0 << d1s0) >> d1s1) | ((b0 << r0) >> r1));
        if (a1) {
          cur_[r0] = __builtin_ctz(b0);
          cur_[r1] = __builtin_ctz(a1);
          recordSolution<Debug>();
        }
      }
      if constexpr (Debug) {
        cur_[r0] = -1;
        cur_[r1] = -1;
      }
      return;
    }

    uint32_t rowAvail[kMaxN];
    int bestRowIdx = 0;
    int bestCnt = 33;
    uint32_t once = 0u;
    uint32_t twice = 0u;

    for (int i = 0; i < rem; ++i) {
      const int r = remRows_[i];
      const uint32_t a = availRow(r, colMask, diagSum, diagDiffRow);
      if (!a) {
        if constexpr (Debug) {
          recordDeadEnd("pruned: row " + std::to_string(r) + " has 0 legal cells");
        }
        return;
      }
      rowAvail[i] = a;
      const int cnt = __builtin_popcount(a);
      if (cnt < bestCnt) {
        bestCnt = cnt;
        bestRowIdx = i;
        if (cnt == 1) {
          const int c = __builtin_ctz(a);
          cur_[r] = c;
          remRows_[i] = remRows_[rem - 1];
          dfsBiAlgX<Debug>(rem - 1, rowMask | (1u << r), colMask | a,
                           diagSum | (1u << (r + c)),
                           diagDiffRow | (1u << (c - r + m_)),
                           diagDiffCol | (1u << (r - c + m_)));
          if constexpr (Debug) cur_[r] = -1;
          remRows_[i] = r;
          return;
        }
      }
      twice |= (once & a);
      once |= a;
    }

    if ((once | colMask) != full_) {
      if constexpr (Debug) {
        recordDeadEnd("pruned: an unassigned column has no reachable cell");
      }
      return;
    }

    const uint32_t uniqueCols = once & ~twice;
    if (uniqueCols) {
      const uint32_t colBit = uniqueCols & -uniqueCols;
      const int c = __builtin_ctz(colBit);
      int idx = 0;
      while (!(rowAvail[idx] & colBit)) ++idx;
      const int r = remRows_[idx];
      cur_[r] = c;
      remRows_[idx] = remRows_[rem - 1];
      dfsBiAlgX<Debug>(rem - 1, rowMask | (1u << r), colMask | colBit,
                       diagSum | (1u << (r + c)),
                       diagDiffRow | (1u << (c - r + m_)),
                       diagDiffCol | (1u << (r - c + m_)));
      if constexpr (Debug) cur_[r] = -1;
      remRows_[idx] = r;
      return;
    }

    int bestCol = -1;
    uint32_t bestColAvail = 0u;
    if (bestCnt >= 3) {
      uint32_t freeCols = full_ & ~colMask;
      while (freeCols) {
        const uint32_t cb = freeCols & -freeCols;
        freeCols ^= cb;
        const int c = __builtin_ctz(cb);
        const uint32_t ca = availCol(c, rowMask, diagSum, diagDiffCol);
        const int cnt = __builtin_popcount(ca);
        if (cnt < bestCnt) {
          bestCnt = cnt;
          bestCol = c;
          bestColAvail = ca;
          if (cnt == 2) break;
        }
      }
    }

    if (bestCol >= 0) {
      const int c = bestCol;
      const uint32_t cb = 1u << c;
      uint32_t avail = bestColAvail;
      while (avail) {
        const uint32_t rb = avail & -avail;
        avail ^= rb;
        const int r = __builtin_ctz(rb);
        int idx = 0;
        while (remRows_[idx] != r) ++idx;
        cur_[r] = c;
        remRows_[idx] = remRows_[rem - 1];
        dfsBiAlgX<Debug>(rem - 1, rowMask | rb, colMask | cb,
                         diagSum | (1u << (r + c)),
                         diagDiffRow | (1u << (c - r + m_)),
                         diagDiffCol | (1u << (r - c + m_)));
        if constexpr (Debug) cur_[r] = -1;
        remRows_[idx] = r;
      }
      return;
    }

    const int r = remRows_[bestRowIdx];
    const uint32_t rb = 1u << r;
    uint32_t avail = rowAvail[bestRowIdx];
    remRows_[bestRowIdx] = remRows_[rem - 1];
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      const int c = __builtin_ctz(b);
      cur_[r] = c;
      dfsBiAlgX<Debug>(rem - 1, rowMask | rb, colMask | b,
                       diagSum | (1u << (r + c)),
                       diagDiffRow | (1u << (c - r + m_)),
                       diagDiffCol | (1u << (r - c + m_)));
    }
    if constexpr (Debug) cur_[r] = -1;
    remRows_[bestRowIdx] = r;
  }

  inline void storeDecoded(uint8_t mask, int orbitSize, std::vector<Fundamental>& spill) {
    Fundamental* dst = nullptr;
    if (__builtin_expect(fundCount_ < kFundCap, 1)) {
      dst = &g_fundBuf[fundCount_++];
    } else {
      spill.emplace_back();
      dst = &spill.back();
    }
    for (int r = 0; r < n_; ++r) dst->cols[r] = static_cast<uint8_t>(__builtin_ctz(rowBit_[r]));
    dst->mask = mask;
    totalSols_ += static_cast<size_t>(orbitSize);
  }

  inline void storeCols(const uint8_t* cols, uint8_t mask, int orbitSize,
                        std::vector<Fundamental>& spill) {
    Fundamental* dst = nullptr;
    if (__builtin_expect(fundCount_ < kFundCap, 1)) {
      dst = &g_fundBuf[fundCount_++];
    } else {
      spill.emplace_back();
      dst = &spill.back();
    }
    for (int r = 0; r < n_; ++r) dst->cols[r] = cols[r];
    dst->mask = mask;
    totalSols_ += static_cast<size_t>(orbitSize);
  }

  __attribute__((noinline)) void onCornerLeaf(std::vector<Fundamental>& spill) {
    const int c1 = keyCol_;
    if (rowBit_[c1] != 2u) {
      storeDecoded(0xFFu, 8, spill);
      return;
    }
    uint8_t cols[kMaxN], inv[kMaxN];
    for (int r = 0; r < n_; ++r) {
      const uint8_t c = static_cast<uint8_t>(__builtin_ctz(rowBit_[r]));
      cols[r] = c;
      inv[c] = static_cast<uint8_t>(r);
    }
    const int cmp = cmpBoard(cols, inv, n_);
    if (cmp > 0) return;
    storeCols(cols, cmp == 0 ? 0x69u : 0xFFu, cmp == 0 ? 4 : 8, spill);
  }

  __attribute__((noinline)) void onInteriorLeaf(std::vector<Fundamental>& spill) {
    const int c0 = keyCol_;
    const uint32_t tieBot = (1u << c0) | (1u << (m_ - c0));
    if (((rowBit_[m_] & tieBot) | ((rowBit_[c0] | rowBit_[m_ - c0]) & sideBits_)) == 0u) {
      storeDecoded(0xFFu, 8, spill);
      return;
    }
    uint8_t imgs[8][kMaxN];
    for (int r = 0; r < n_; ++r) imgs[0][r] = static_cast<uint8_t>(__builtin_ctz(rowBit_[r]));
    for (int k = 1; k < 8; ++k) {
      applyD4(k, imgs[0], imgs[k], n_);
      if (cmpBoard(imgs[k], imgs[0], n_) < 0) return;
    }
    uint8_t mask = 1u;
    int orbitSize = 1;
    for (int k = 1; k < 8; ++k) {
      bool dup = false;
      for (int j = 0; j < k; ++j) {
        if (((mask >> j) & 1u) && cmpBoard(imgs[k], imgs[j], n_) == 0) {
          dup = true;
          break;
        }
      }
      if (!dup) {
        mask |= static_cast<uint8_t>(1u << k);
        ++orbitSize;
      }
    }
    storeCols(imgs[0], mask, orbitSize, spill);
  }

  void dfsCorner(int row, uint32_t col, uint32_t d1, uint32_t d2,
                 std::vector<Fundamental>& spill) {
    uint32_t avail = rowMask_[row] & ~(col | d1 | d2);
    if (row == endRow_) {
      if (!avail) return;
      const uint32_t lastBase = lastMask_ & ~(col | (d1 << 1) | (d2 >> 1));
      if (!lastBase) return;
      if ((lastBase & (lastBase - 1u)) == 0u) {
        const uint32_t b = avail & ~(lastBase | (lastBase << 1) | (lastBase >> 1));
        if (b) {
          rowBit_[row] = b;
          rowBit_[row + 1] = lastBase;
          onCornerLeaf(spill);
        }
        return;
      }
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last = lastBase & ~(b | (b << 1) | (b >> 1));
        if (last) {
          rowBit_[row] = b;
          rowBit_[row + 1] = last;
          onCornerLeaf(spill);
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      rowBit_[row] = b;
      dfsCorner(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1, spill);
    }
  }

  void dfsInterior(int row, uint32_t col, uint32_t d1, uint32_t d2,
                   std::vector<Fundamental>& spill) {
    uint32_t avail = rowMask_[row] & ~(col | d1 | d2);
    if (!avail) return;
    if (row >= sideDeadline_ - 2) {
      if (row == sideDeadline_ - 2) {
        if ((col & sideBits_) == 0u) {
          avail &= sideBits_;
          if (!avail) return;
        }
      } else if (row == sideDeadline_ - 1) {
        const uint32_t miss = sideBits_ & ~col;
        if (miss) {
          if (miss == sideBits_) return;
          avail &= miss;
          if (!avail) return;
        }
      }
    }
    if (row == endRow_) {
      const uint32_t lastBase = lastMask_ & ~(col | (d1 << 1) | (d2 >> 1));
      if (!lastBase) return;
      if ((lastBase & (lastBase - 1u)) == 0u) {
        const uint32_t b = avail & ~(lastBase | (lastBase << 1) | (lastBase >> 1));
        if (b) {
          rowBit_[row] = b;
          rowBit_[row + 1] = lastBase;
          onInteriorLeaf(spill);
        }
        return;
      }
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last = lastBase & ~(b | (b << 1) | (b >> 1));
        if (last) {
          rowBit_[row] = b;
          rowBit_[row + 1] = last;
          onInteriorLeaf(spill);
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      rowBit_[row] = b;
      dfsInterior(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1, spill);
    }
  }

  std::vector<std::vector<int>> solveNormalD4() {
    if (n_ == 1) {
      std::vector<std::vector<int>> out;
      out.reserve(1);
      out.emplace_back(1, 0);
      NQ_SNAPSHOT(nq::queensOf(out[0]), "solution 1");
      return out;
    }
    if (n_ < 4) return {};

    std::vector<Fundamental> spill;
    endRow_ = n_ - 2;
    sideBits_ = 1u | (1u << m_);
    fundCount_ = 0;
    totalSols_ = 0;

    rowBit_[0] = 1u;
    lastMask_ = full_;
    for (int c1 = 2; c1 < n_; ++c1) {
      keyCol_ = c1;
      rowBit_[1] = 1u << c1;
      for (int r = 2; r < n_; ++r) rowMask_[r] = (r < c1) ? (full_ & ~2u) : full_;
      const uint32_t b0 = 1u;
      const uint32_t b1 = 1u << c1;
      dfsCorner(2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1, spill);
    }

    const uint32_t noSides = full_ & ~sideBits_;
    const int maxC0 = (n_ - 2) >> 1;
    for (int c0 = 1; c0 <= maxC0; ++c0) {
      const uint32_t b0 = 1u << c0;
      keyCol_ = c0;
      sideDeadline_ = n_ - c0;
      rowBit_[0] = b0;
      for (int r = 1; r < n_ - 1; ++r) {
        rowMask_[r] = (r < c0 || r >= n_ - c0) ? noSides : full_;
      }
      lastMask_ = ((1u << (n_ - 2 * c0)) - 1u) << c0;
      rowMask_[n_ - 1] = lastMask_;
      dfsInterior(1, b0, b0 << 1, b0 >> 1, spill);
    }

    std::vector<std::vector<int>> out;
    out.reserve(totalSols_);
    const bool debug = snapshotsEnabled();
    const int n = n_;
    const int m = m_;
    int buf[kMaxN];
    uint8_t tmp[kMaxN];

    auto emit = [&](const Fundamental& f) {
      const uint8_t* src = f.cols;
      if (f.mask == 0xFFu) {
        for (int r = 0; r < n; ++r) buf[r] = src[r];
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[r] = m - src[r];
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - r] = src[r];
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - r] = m - src[r];
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[src[r]] = r;
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[src[r]] = m - r;
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - src[r]] = r;
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
        for (int r = 0; r < n; ++r) buf[m - src[r]] = m - r;
        out.emplace_back(buf, buf + n);
        if (__builtin_expect(debug, 0)) snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
      } else {
        for (int k = 0; k < 8; ++k) {
          if (!((f.mask >> k) & 1u)) continue;
          applyD4(k, src, tmp, n);
          for (int r = 0; r < n; ++r) buf[r] = tmp[r];
          out.emplace_back(buf, buf + n);
          if (__builtin_expect(debug, 0)) {
            snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()));
          }
        }
      }
    };
    for (int i = 0; i < fundCount_; ++i) emit(g_fundBuf[i]);
    for (const auto& f : spill) emit(f);
    return out;
  }
};

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  return HolesSolver(n, grid).solve();
}
