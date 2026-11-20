// Kelompok 12 - Normal N-Queens Solver (Zero-Doubling Flat-Buffer Optimized)
// Algorithm: Bitmask Backtracking with Horizontal Mirror Symmetry
//
// Optimizations:
//   1. Horizontal mirror symmetry halves the search tree with zero duplicate generation
//      (row 0 restricted to [0, n/2 - 1]; odd n also searches center column with row 1 < n/2).
//   2. Last two rows (n - 2 and n - 1) are unrolled inline to eliminate bottom recursion overhead.
//   3. Solutions discovered during DFS are written compactly as uint8_t bytes into a static
//      scratch buffer (zero mallocs during recursion), then materialized once into an
//      exact-capacity std::vector<std::vector<int>> (zero outer-vector doubling peak).
#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

constexpr long long kSnapshotEvery = 500;
constexpr size_t kHalfBufCap = 262144;  // 256 KB static .bss scratch (0 heap)

uint8_t g_halfBuf[kHalfBufCap];

class NormalSolver {
 public:
  explicit NormalSolver(int n) : n_(n), allMask_(n > 0 ? ((1u << n) - 1u) : 0u) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0) return {};
    if (n_ == 1) {
      std::vector<std::vector<int>> out;
      out.reserve(1);
      out.emplace_back(1, 0);
      NQ_SNAPSHOT(nq::queensOf(out[0]), "solution 1");
      return out;
    }
    if (n_ == 2 || n_ == 3) return {};

    halfCount_ = 0;
    spilled_ = false;
    spilledSols_.clear();

    if (snapshotsEnabled()) {
      runSearch<true>();
    } else {
      runSearch<false>();
    }

    if (spilled_) return std::move(spilledSols_);

    std::vector<std::vector<int>> out;
    out.reserve(halfCount_ * 2);
    const int n = n_;
    const int nMinus1 = n - 1;
    const bool debug = snapshotsEnabled();

    for (size_t i = 0; i < halfCount_; ++i) {
      const uint8_t* src = g_halfBuf + i * static_cast<size_t>(n);
      out.emplace_back(static_cast<size_t>(n));
      int* dstA = out.back().data();
      for (int r = 0; r < n; ++r) dstA[r] = static_cast<int>(src[r]);

      out.emplace_back(static_cast<size_t>(n));
      int* dstB = out.back().data();
      for (int r = 0; r < n; ++r) dstB[r] = nMinus1 - static_cast<int>(src[r]);

      if (debug) {
        snapshot(nq::queensOf(out[out.size() - 2]), "solution " + std::to_string(out.size() - 1));
        snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()) + " (mirror)");
      }
    }
    return out;
  }

 private:
  int n_;
  uint32_t allMask_;
  uint8_t cur_[32]{};
  size_t halfCount_ = 0;
  bool spilled_ = false;
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> spilledSols_;

  void spillToVector() {
    const int n = n_;
    const int nMinus1 = n - 1;
    spilledSols_.reserve(halfCount_ * 2 + 64);
    for (size_t i = 0; i < halfCount_; ++i) {
      const uint8_t* src = g_halfBuf + i * static_cast<size_t>(n);
      spilledSols_.emplace_back(static_cast<size_t>(n));
      int* a = spilledSols_.back().data();
      for (int r = 0; r < n; ++r) a[r] = static_cast<int>(src[r]);
      spilledSols_.emplace_back(static_cast<size_t>(n));
      int* b = spilledSols_.back().data();
      for (int r = 0; r < n; ++r) b[r] = nMinus1 - static_cast<int>(src[r]);
    }
    spilled_ = true;
    halfCount_ = 0;
  }

  inline void recordHalf() {
    const size_t n = static_cast<size_t>(n_);
    if (!spilled_) {
      if ((halfCount_ + 1) * n <= kHalfBufCap) {
        uint8_t* dst = g_halfBuf + halfCount_ * n;
        for (int r = 0; r < n_; ++r) dst[r] = cur_[r];
        ++halfCount_;
        return;
      }
      spillToVector();
    }
    spilledSols_.emplace_back(n);
    int* a = spilledSols_.back().data();
    for (int r = 0; r < n_; ++r) a[r] = static_cast<int>(cur_[r]);
    spilledSols_.emplace_back(n);
    int* b = spilledSols_.back().data();
    const int nMinus1 = n_ - 1;
    for (int r = 0; r < n_; ++r) b[r] = nMinus1 - static_cast<int>(cur_[r]);
  }

  template <bool Debug>
  void dfs(int row, uint32_t cols, uint32_t dLeft, uint32_t dRight) {
    uint32_t avail = allMask_ & ~(cols | dLeft | dRight);
    if (!avail) {
      if constexpr (Debug) {
        if (++deadEnds_ == 1 || deadEnds_ % kSnapshotEvery == 0) {
          std::vector<std::pair<int, int>> partial;
          partial.reserve(static_cast<size_t>(row));
          for (int r = 0; r < row; ++r) partial.emplace_back(r, static_cast<int>(cur_[r]));
          snapshot(partial, "dead end at row " + std::to_string(row));
        }
      }
      return;
    }

    if (row == n_ - 1) {
      cur_[row] = static_cast<uint8_t>(__builtin_ctz(avail));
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
          cur_[row] = static_cast<uint8_t>(__builtin_ctz(bit));
          cur_[nextRow] = static_cast<uint8_t>(__builtin_ctz(lastAvail));
          recordHalf();
        }
      }
      return;
    }

    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[row] = static_cast<uint8_t>(__builtin_ctz(bit));
      dfs<Debug>(nextRow, cols | bit, (dLeft | bit) >> 1, (dRight | bit) << 1);
    }
  }

  template <bool Debug>
  void runSearch() {
    const int half = n_ >> 1;

    // Half 1: row 0 in [0, half - 1]; mirrors cover [n - half, n - 1].
    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t bit0 = 1u << c0;
      cur_[0] = static_cast<uint8_t>(c0);
      dfs<Debug>(1, bit0, bit0 >> 1, bit0 << 1);
    }

    // Half 2 (odd n): row 0 at center column, row 1 restricted to [0, half - 1].
    if (n_ & 1) {
      const uint32_t bit0 = 1u << half;
      cur_[0] = static_cast<uint8_t>(half);
      const uint32_t cols1 = bit0;
      const uint32_t dLeft1 = bit0 >> 1;
      const uint32_t dRight1 = bit0 << 1;
      uint32_t avail1 = ((1u << half) - 1u) & ~(cols1 | dLeft1 | dRight1);
      while (avail1) {
        const uint32_t bit1 = avail1 & -avail1;
        avail1 ^= bit1;
        cur_[1] = static_cast<uint8_t>(__builtin_ctz(bit1));
        dfs<Debug>(2, cols1 | bit1, (dLeft1 | bit1) >> 1, (dRight1 | bit1) << 1);
      }
    }
  }
};

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  return NormalSolver(n).solve();
}
