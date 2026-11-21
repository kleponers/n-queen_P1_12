#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

constexpr long long kSnapshotEvery = 500;

class NormalSolver {
 public:
  explicit NormalSolver(int n) : n_(n), allMask_((1u << n) - 1u) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0) return {};
    if (n_ == 1) {
      std::vector<std::vector<int>> out;
      out.push_back({0});
      NQ_SNAPSHOT(nq::queensOf(out[0]), "solution 1");
      return out;
    }
    if (n_ == 2 || n_ == 3) return {};

    if (snapshotsEnabled()) {
      runSearch<true>();
    } else {
      runSearch<false>();
    }
    return std::move(solutions_);
  }

 private:
  int n_;
  uint32_t allMask_;
  int cur_[32]{};
  int mir_[32]{};
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> solutions_;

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
  void dfs(int row, uint32_t cols, uint32_t dLeft, uint32_t dRight) {
    uint32_t avail = allMask_ & ~(cols | dLeft | dRight);
    if (!avail) {
      if constexpr (Debug) {
        if (++deadEnds_ == 1 || deadEnds_ % kSnapshotEvery == 0) {
          std::vector<std::pair<int, int>> partial;
          partial.reserve(static_cast<size_t>(row));
          for (int r = 0; r < row; ++r) partial.emplace_back(r, cur_[r]);
          snapshot(partial, "dead end at row " + std::to_string(row));
        }
      }
      return;
    }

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
      dfs<Debug>(nextRow, cols | bit, (dLeft | bit) >> 1, (dRight | bit) << 1);
    }
  }

  template <bool Debug>
  void runSearch() {
    // Simetri cermin: cari setengah kiri baris 0 (dan baris 1 untuk kolom tengah saat n ganjil).
    const int half = n_ >> 1;

    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t bit0 = 1u << c0;
      cur_[0] = c0;
      dfs<Debug>(1, bit0, bit0 >> 1, bit0 << 1);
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
        dfs<Debug>(2, cols1 | bit1, (dLeft1 | bit1) >> 1, (dRight1 | bit1) << 1);
      }
    }
  }
};

}

std::vector<std::vector<int>> solveNQueens(int n) {
  return NormalSolver(n).solve();
}
