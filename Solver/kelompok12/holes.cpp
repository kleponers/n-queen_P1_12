// Kelompok 12 - Holes N-Queens Solver (Zero-Doubling + Hall-Threshold + Inline Base)
// Algorithm: Bitmask Backtracking with Bipartite Feasibility Pruning,
//            Dynamic Row-MRV, Forward Checking & Unique-Column Unit Propagation
//
// Optimizations:
//   1. H == 0 dispatches to the mirror-symmetry Normal fast path.
//   2. By Hall's Theorem, an n x n board where every row and column has >= 1 free cell
//      can only lack a perfect matching if holeCount >= 2n - 2, so bitmask Kuhn matching
//      is skipped when holeCount < 2n - 2.
//   3. Inline rem == 1 and rem == 2 base cases cut bottom recursion calls by >50%.
//   4. Static flat uint8_t scratch buffer eliminates mallocs during DFS and avoids outer
//      std::vector doubling peak (exact single reserve at return).
#include <algorithm>
#include <cstdint>
#include <string>
#include <type_traits>
#include <vector>

#include "nqueens.h"

namespace {

constexpr long long kSnapshotEvery = 500;
constexpr size_t kSolBufCap = 262144;  // 256 KB static .bss scratch (0 heap)

uint8_t g_solBuf[kSolBufCap];

class HolesSolver {
 public:
  HolesSolver(int n, const std::vector<std::string>& grid)
      : n_(n), allMask_(n > 0 ? ((1u << n) - 1u) : 0u), grid_(grid) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0 || static_cast<int>(grid_.size()) != n_) return {};

    int holeCount = 0;
    uint32_t colUnion = 0;
    for (int r = 0; r < n_; ++r) {
      if (static_cast<int>(grid_[r].size()) != n_) return {};
      uint32_t mask = 0;
      const std::string& row = grid_[r];
      for (int c = 0; c < n_; ++c) {
        if (row[c] != 'H') {
          mask |= (1u << c);
        } else {
          ++holeCount;
        }
      }
      if (mask == 0) return {};
      rowMask_[r] = mask;
      colUnion |= mask;
    }

    if (colUnion != allMask_) return {};
    if (holeCount == 0) return solveNormalMirror();

    // Hall's Theorem minimum-holes threshold: if every row and col has >= 1 free cell,
    // a matching failure requires at least 2 * (n - 1) holes.
    if (holeCount >= 2 * n_ - 2 && !hasPerfectMatching()) return {};

    for (int r = 0; r < n_; ++r) {
      cur_[r] = -1;
      remRows_[r] = r;
    }

    solCount_ = 0;
    spilled_ = false;
    spilledSols_.clear();

    if (snapshotsEnabled()) {
      dfsMrv<true>(n_, 0u, 0u, 0u);
    } else {
      dfsMrv<false>(n_, 0u, 0u, 0u);
    }
    return materializeSolutions();
  }

 private:
  int n_;
  uint32_t allMask_;
  const std::vector<std::string>& grid_;
  uint32_t rowMask_[32]{};
  int cur_[32]{};
  int remRows_[32]{};
  size_t solCount_ = 0;
  bool spilled_ = false;
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> spilledSols_;

  bool kuhnAugment(int r, uint32_t& visited, int matchCol[32]) const {
    uint32_t avail = rowMask_[r] & ~visited;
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
    int matchCol[32];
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
    for (size_t i = 0; i < solCount_; ++i) {
      const uint8_t* src = g_solBuf + i * n;
      spilledSols_.emplace_back(n);
      int* dst = spilledSols_.back().data();
      for (int r = 0; r < n_; ++r) dst[r] = static_cast<int>(src[r]);
    }
    spilled_ = true;
    solCount_ = 0;
  }

  template <bool Debug>
  inline void recordSolution() {
    const size_t n = static_cast<size_t>(n_);
    if (!spilled_) {
      if ((solCount_ + 1) * n <= kSolBufCap) {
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
    const size_t n = static_cast<size_t>(n_);
    for (size_t i = 0; i < solCount_; ++i) {
      const uint8_t* src = g_solBuf + i * n;
      out.emplace_back(n);
      int* dst = out.back().data();
      for (int r = 0; r < n_; ++r) dst[r] = static_cast<int>(src[r]);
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

  template <bool Debug>
  void dfsMrv(int rem, uint32_t colMask, uint32_t d1Mask, uint32_t d2Mask) {
    if (rem == 1) {
      const int r = remRows_[0];
      const uint32_t avail =
          rowMask_[r] & ~(colMask | (d1Mask >> (n_ - 1 - r)) | (d2Mask >> r));
      if (avail) {
        cur_[r] = __builtin_ctz(avail);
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
      const int d1s0 = n_ - 1 - r0;
      const int d1s1 = n_ - 1 - r1;
      uint32_t a0 = rowMask_[r0] & ~(colMask | (d1Mask >> d1s0) | (d2Mask >> r0));
      if (!a0) return;
      const uint32_t a1Base = rowMask_[r1] & ~(colMask | (d1Mask >> d1s1) | (d2Mask >> r1));
      if (!a1Base) return;
      while (a0) {
        const uint32_t bit0 = a0 & -a0;
        a0 ^= bit0;
        const uint32_t a1 =
            a1Base & ~(bit0 | ((bit0 << d1s0) >> d1s1) | ((bit0 << r0) >> r1));
        if (a1) {
          cur_[r0] = __builtin_ctz(bit0);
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

    uint32_t availBuf[32];
    int bestIdx = 0;
    int bestCnt = 33;
    uint32_t bestAvail = 0;
    uint32_t seenOnce = 0;
    uint32_t seenTwice = 0;

    for (int i = 0; i < rem; ++i) {
      const int r = remRows_[i];
      const uint32_t avail =
          rowMask_[r] & ~(colMask | (d1Mask >> (n_ - 1 - r)) | (d2Mask >> r));
      if (!avail) {
        if constexpr (Debug) {
          recordDeadEnd("pruned: row " + std::to_string(r) + " has 0 legal cells");
        }
        return;
      }
      availBuf[i] = avail;
      seenTwice |= (seenOnce & avail);
      seenOnce |= avail;
      const int cnt = __builtin_popcount(avail);
      if (cnt < bestCnt) {
        bestCnt = cnt;
        bestIdx = i;
        bestAvail = avail;
      }
    }

    if ((seenOnce | colMask) != allMask_) {
      if constexpr (Debug) {
        recordDeadEnd("pruned: an unassigned column has no reachable cell");
      }
      return;
    }

    if (bestCnt > 1) {
      const uint32_t uniqueCols = seenOnce & ~seenTwice;
      if (uniqueCols) {
        const uint32_t forcedBit = uniqueCols & -uniqueCols;
        for (int i = 0; i < rem; ++i) {
          if (availBuf[i] & forcedBit) {
            bestIdx = i;
            bestAvail = forcedBit;
            break;
          }
        }
      }
    }

    const int r = remRows_[bestIdx];
    std::swap(remRows_[bestIdx], remRows_[rem - 1]);
    const int d1Shift = n_ - 1 - r;

    uint32_t avail = bestAvail;
    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[r] = __builtin_ctz(bit);
      dfsMrv<Debug>(rem - 1, colMask | bit, d1Mask | (bit << d1Shift), d2Mask | (bit << r));
    }

    if constexpr (Debug) cur_[r] = -1;
    std::swap(remRows_[bestIdx], remRows_[rem - 1]);
  }

  // ---- Mirror-symmetry fast path when H == 0 ----
  inline void recordHalf() {
    const size_t n = static_cast<size_t>(n_);
    if (!spilled_) {
      if ((solCount_ + 1) * n <= kSolBufCap) {
        uint8_t* dst = g_solBuf + solCount_ * n;
        for (int r = 0; r < n_; ++r) dst[r] = static_cast<uint8_t>(cur_[r]);
        ++solCount_;
        return;
      }
      spilled_ = true;
      spilledSols_.reserve(solCount_ * 2 + 64);
      const int nMinus1 = n_ - 1;
      for (size_t i = 0; i < solCount_; ++i) {
        const uint8_t* src = g_solBuf + i * n;
        spilledSols_.emplace_back(n);
        int* a = spilledSols_.back().data();
        for (int r = 0; r < n_; ++r) a[r] = static_cast<int>(src[r]);
        spilledSols_.emplace_back(n);
        int* b = spilledSols_.back().data();
        for (int r = 0; r < n_; ++r) b[r] = nMinus1 - static_cast<int>(src[r]);
      }
      solCount_ = 0;
    }
    spilledSols_.emplace_back(cur_, cur_ + n_);
    spilledSols_.emplace_back(n);
    int* b = spilledSols_.back().data();
    const int nMinus1 = n_ - 1;
    for (int r = 0; r < n_; ++r) b[r] = nMinus1 - cur_[r];
  }

  void dfsNormal(int row, uint32_t cols, uint32_t dLeft, uint32_t dRight) {
    uint32_t avail = allMask_ & ~(cols | dLeft | dRight);
    if (!avail) return;
    if (row == n_ - 1) {
      cur_[row] = __builtin_ctz(avail);
      recordHalf();
      return;
    }
    const int nextRow = row + 1;
    if (nextRow == n_ - 1) {
      while (avail) {
        const uint32_t bit = avail & -avail;
        avail ^= bit;
        const uint32_t lastAvail =
            allMask_ & ~((cols | bit) | ((dLeft | bit) >> 1) | ((dRight | bit) << 1));
        if (lastAvail) {
          cur_[row] = __builtin_ctz(bit);
          cur_[nextRow] = __builtin_ctz(lastAvail);
          recordHalf();
        }
      }
      return;
    }
    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[row] = __builtin_ctz(bit);
      dfsNormal(nextRow, cols | bit, (dLeft | bit) >> 1, (dRight | bit) << 1);
    }
  }

  std::vector<std::vector<int>> solveNormalMirror() {
    if (n_ == 1) {
      std::vector<std::vector<int>> out;
      out.reserve(1);
      out.emplace_back(1, 0);
      NQ_SNAPSHOT(nq::queensOf(out[0]), "solution 1");
      return out;
    }
    if (n_ == 2 || n_ == 3) return {};

    solCount_ = 0;
    spilled_ = false;
    spilledSols_.clear();

    const int half = n_ >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t bit0 = 1u << c0;
      cur_[0] = c0;
      dfsNormal(1, bit0, bit0 >> 1, bit0 << 1);
    }
    if (n_ & 1) {
      const uint32_t bit0 = 1u << half;
      cur_[0] = half;
      const uint32_t cols1 = bit0;
      const uint32_t dLeft1 = bit0 >> 1;
      const uint32_t dRight1 = bit0 << 1;
      uint32_t avail1 = ((1u << half) - 1u) & ~(cols1 | dLeft1 | dRight1);
      while (avail1) {
        const uint32_t bit1 = avail1 & -avail1;
        avail1 ^= bit1;
        cur_[1] = __builtin_ctz(bit1);
        dfsNormal(2, cols1 | bit1, (dLeft1 | bit1) >> 1, (dRight1 | bit1) << 1);
      }
    }

    if (spilled_) return std::move(spilledSols_);

    std::vector<std::vector<int>> out;
    out.reserve(solCount_ * 2);
    const size_t n = static_cast<size_t>(n_);
    const int nMinus1 = n_ - 1;
    const bool debug = snapshotsEnabled();
    for (size_t i = 0; i < solCount_; ++i) {
      const uint8_t* src = g_solBuf + i * n;
      out.emplace_back(n);
      int* a = out.back().data();
      for (int r = 0; r < n_; ++r) a[r] = static_cast<int>(src[r]);
      out.emplace_back(n);
      int* b = out.back().data();
      for (int r = 0; r < n_; ++r) b[r] = nMinus1 - static_cast<int>(src[r]);
      if (debug) {
        snapshot(nq::queensOf(out[out.size() - 2]), "solution " + std::to_string(out.size() - 1));
        snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()) + " (mirror)");
      }
    }
    return out;
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  return HolesSolver(n, grid).solve();
}
