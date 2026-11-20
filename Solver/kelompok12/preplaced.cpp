// Kelompok 12 - Pre-placed N-Queens Solver
// Algorithm: Bitmask Backtracking with Dynamic MRV, Forward Checking & Column-Cover Pruning
//
// Each attack line uses a single 32-bit mask:
//   - colMask: bit c marks occupied column c
//   - d1Mask:  bit (c + (n - 1 - r)) marks occupied main diagonal (r - c = const)
//   - d2Mask:  bit (c + r) marks occupied anti-diagonal (r + c = const)
// For any row r in any order, valid columns are computed in 3 bitwise ops:
//   avail = allMask & ~(colMask | (d1Mask >> (n - 1 - r)) | (d2Mask >> r))
// At each search node, remaining rows are scanned for Forward Checking (avail == 0),
// Column-Cover pruning (every unassigned column must still be reachable), and
// Dynamic MRV (branch on the most constrained row first). P = 0 dispatches to the
// mirror-symmetry Normal fast path.
#include <algorithm>
#include <cstdint>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

constexpr long long kSnapshotEvery = 500;

class PreplacedSolver {
 public:
  PreplacedSolver(int n, const std::vector<std::pair<int, int>>& preplaced)
      : n_(n), allMask_(n > 0 ? ((1u << n) - 1u) : 0u), preplaced_(preplaced) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0) return {};
    if (preplaced_.empty()) {
      return solveNormalMirror();
    }

    for (int r = 0; r < n_; ++r) cur_[r] = -1;

    uint32_t colMask = 0;
    uint32_t d1Mask = 0;
    uint32_t d2Mask = 0;

    for (const auto& q : preplaced_) {
      const int r = q.first;
      const int c = q.second;
      if (r < 0 || r >= n_ || c < 0 || c >= n_) return {};
      if (cur_[r] != -1) {
        if (cur_[r] != c) return {};  // two distinct locked queens in the same row
        continue;                     // ignore identical duplicate entry
      }
      const uint32_t bit = 1u << c;
      const uint32_t b1 = bit << (n_ - 1 - r);
      const uint32_t b2 = bit << r;
      if ((colMask & bit) || (d1Mask & b1) || (d2Mask & b2)) return {};
      cur_[r] = c;
      colMask |= bit;
      d1Mask |= b1;
      d2Mask |= b2;
    }

    int rem = 0;
    for (int r = 0; r < n_; ++r) {
      if (cur_[r] == -1) remRows_[rem++] = r;
    }

    if (rem == 0) {
      solutions_.emplace_back(cur_, cur_ + n_);
      NQ_SNAPSHOT(nq::queensOf(solutions_.back()), "solution 1");
      return std::move(solutions_);
    }

    if (snapshotsEnabled()) {
      dfsMrv<true>(rem, colMask, d1Mask, d2Mask);
    } else {
      dfsMrv<false>(rem, colMask, d1Mask, d2Mask);
    }
    return std::move(solutions_);
  }

 private:
  int n_;
  uint32_t allMask_;
  const std::vector<std::pair<int, int>>& preplaced_;
  int cur_[32]{};
  int mir_[32]{};
  int remRows_[32]{};
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> solutions_;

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
          allMask_ & ~(colMask | (d1Mask >> (n_ - 1 - r)) | (d2Mask >> r));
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

    int bestIdx = 0;
    int bestCnt = 33;
    uint32_t bestAvail = 0;
    uint32_t coveredCols = colMask;

    for (int i = 0; i < rem; ++i) {
      const int r = remRows_[i];
      const uint32_t avail =
          allMask_ & ~(colMask | (d1Mask >> (n_ - 1 - r)) | (d2Mask >> r));
      if (!avail) {
        if constexpr (Debug) {
          recordDeadEnd("pruned: row " + std::to_string(r) + " has 0 legal columns");
        }
        return;
      }
      coveredCols |= avail;
      const int cnt = __builtin_popcount(avail);
      if (cnt < bestCnt) {
        bestCnt = cnt;
        bestIdx = i;
        bestAvail = avail;
      }
    }

    if (coveredCols != allMask_) {
      if constexpr (Debug) {
        recordDeadEnd("pruned: an unassigned column has no reachable row");
      }
      return;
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

  // ---- Mirror-symmetry fast path when P == 0 ----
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

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  return PreplacedSolver(n, preplaced).solve();
}
