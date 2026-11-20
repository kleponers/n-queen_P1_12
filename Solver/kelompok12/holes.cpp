// Kelompok 12 - Holes N-Queens Solver
// Algorithm: Bitmask Backtracking with Bipartite Feasibility Pruning,
//            Dynamic Row-MRV, Forward Checking & Unique-Column Unit Propagation
//
// Pre-check:
//   1. H == 0 dispatches to the mirror-symmetry Normal fast path.
//   2. Row/column emptiness check + bitmask Kuhn perfect matching rejects unsolvable
//      boards violating Hall's Marriage Theorem in microseconds.
// Search:
//   Each remaining row computes its legal column bitmask in 3 bitwise ops:
//     avail = rowMask[r] & ~(colMask | (d1Mask >> (n - 1 - r)) | (d2Mask >> r))
//   A single pass tracks:
//     - Forward Checking: any row with avail == 0 prunes immediately.
//     - Column-Cover Check: any free column unreachable by all remaining rows prunes.
//     - Dual Unit Propagation: a row with 1 legal column OR a free column reachable by
//       only 1 remaining row (detected via seenOnce & ~seenTwice) forces a single move.
//     - Otherwise, branch on the row with minimum popcount(avail) (Dynamic MRV).
#include <algorithm>
#include <cstdint>
#include <string>
#include <type_traits>
#include <vector>

#include "nqueens.h"

namespace {

constexpr long long kSnapshotEvery = 500;

class HolesSolver {
 public:
  HolesSolver(int n, const std::vector<std::string>& grid)
      : n_(n), allMask_(n > 0 ? ((1u << n) - 1u) : 0u), grid_(grid) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0) return {};

    int holeCount = 0;
    uint32_t colUnion = 0;
    for (int r = 0; r < n_; ++r) {
      uint32_t mask = 0;
      for (int c = 0; c < n_; ++c) {
        if (grid_[r][c] != 'H') {
          mask |= (1u << c);
        } else {
          ++holeCount;
        }
      }
      if (mask == 0) return {};  // row is completely blocked by holes
      rowMask_[r] = mask;
      colUnion |= mask;
    }

    if (colUnion != allMask_) return {};  // at least one column is all holes

    if (holeCount == 0) {
      return solveNormalMirror();
    }

    if (!hasPerfectMatching()) return {};

    for (int r = 0; r < n_; ++r) {
      cur_[r] = -1;
      remRows_[r] = r;
    }

    if (snapshotsEnabled()) {
      dfsMrv<true>(n_, 0u, 0u, 0u);
    } else {
      dfsMrv<false>(n_, 0u, 0u, 0u);
    }
    return std::move(solutions_);
  }

 private:
  int n_;
  uint32_t allMask_;
  const std::vector<std::string>& grid_;
  uint32_t rowMask_[32]{};
  int cur_[32]{};
  int mir_[32]{};
  int remRows_[32]{};
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> solutions_;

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
        solutions_.emplace_back(cur_, cur_ + n_);
        if constexpr (Debug) {
          snapshot(nq::queensOf(solutions_.back()),
                   "solution " + std::to_string(solutions_.size()));
          cur_[r] = -1;
        }
      } else if constexpr (Debug) {
        recordDeadEnd("dead end at row " + std::to_string(r));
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

    // Column-side unit propagation: if an unassigned column can only be placed in one row,
    // force that (row, col) immediately when no row already has branching factor 1.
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
  template <bool Debug>
  inline void emitPair() {
    solutions_.emplace_back(cur_, cur_ + n_);
    for (int r = 0; r < n_; ++r) mir_[r] = n_ - 1 - cur_[r];
    solutions_.emplace_back(mir_, mir_ + n_);
    if constexpr (Debug) {
      snapshot(nq::queensOf(solutions_[solutions_.size() - 2]),
               "solution " + std::to_string(solutions_.size() - 1));
      snapshot(nq::queensOf(solutions_.back()),
               "solution " + std::to_string(solutions_.size()) + " (mirror)");
    }
  }

  template <bool Debug>
  void dfsNormal(int row, uint32_t cols, uint32_t dLeft, uint32_t dRight) {
    uint32_t avail = allMask_ & ~(cols | dLeft | dRight);
    if (!avail) return;
    if (row == n_ - 1) {
      cur_[row] = __builtin_ctz(avail);
      emitPair<Debug>();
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
          emitPair<Debug>();
        }
      }
      return;
    }
    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[row] = __builtin_ctz(bit);
      dfsNormal<Debug>(nextRow, cols | bit, (dLeft | bit) >> 1, (dRight | bit) << 1);
    }
  }

  std::vector<std::vector<int>> solveNormalMirror() {
    if (n_ == 1) {
      solutions_.push_back({0});
      NQ_SNAPSHOT(nq::queensOf(solutions_[0]), "solution 1");
      return std::move(solutions_);
    }
    if (n_ == 2 || n_ == 3) return {};
    const auto run = [&](auto debugTag) {
      constexpr bool Debug = decltype(debugTag)::value;
      const int half = n_ >> 1;
      for (int c0 = 0; c0 < half; ++c0) {
        const uint32_t bit0 = 1u << c0;
        cur_[0] = c0;
        dfsNormal<Debug>(1, bit0, bit0 >> 1, bit0 << 1);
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
          dfsNormal<Debug>(2, cols1 | bit1, (dLeft1 | bit1) >> 1, (dRight1 | bit1) << 1);
        }
      }
    };
    if (snapshotsEnabled()) {
      run(std::true_type{});
    } else {
      run(std::false_type{});
    }
    return std::move(solutions_);
  }
};

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  return HolesSolver(n, grid).solve();
}
