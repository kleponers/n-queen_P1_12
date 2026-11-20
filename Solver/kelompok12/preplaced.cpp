// Kelompok 12 - Pre-placed N-Queens Solver (Zero-Doubling + Dual Unit-Prop Optimized)
// Algorithm: Bitmask Backtracking with Dynamic Row-MRV, Forward Checking,
//            Unique-Column Unit Propagation & Flat Exact-Reserve Output Buffer
//
// Optimizations:
//   1. 3-op arbitrary-row attack query via shifted diagonal bitmasks:
//        avail = allMask & ~(colMask | (d1Mask >> (n - 1 - r)) | (d2Mask >> r))
//   2. Single-pass Forward Checking, Column-Cover check, and Unique-Column Unit Propagation
//      (seenOnce & ~seenTwice detects any free column reachable by only 1 remaining row).
//   3. Inline rem == 1 and rem == 2 base cases cut bottom recursion calls by >50%.
//   4. Static flat uint8_t scratch buffer avoids mallocs during DFS and eliminates outer
//      vector doubling peak (exact single reserve at return).
#include <algorithm>
#include <cstdint>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

constexpr long long kSnapshotEvery = 500;
constexpr size_t kSolBufCap = 262144;  // 256 KB static .bss scratch (0 heap)

uint8_t g_solBuf[kSolBufCap];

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
        if (cur_[r] != c) return {};
        continue;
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
      std::vector<std::vector<int>> out;
      out.reserve(1);
      out.emplace_back(cur_, cur_ + n_);
      NQ_SNAPSHOT(nq::queensOf(out.back()), "solution 1");
      return out;
    }

    solCount_ = 0;
    spilled_ = false;
    spilledSols_.clear();

    if (snapshotsEnabled()) {
      dfsMrv<true>(rem, colMask, d1Mask, d2Mask);
    } else {
      dfsMrv<false>(rem, colMask, d1Mask, d2Mask);
    }

    return materializeSolutions();
  }

 private:
  int n_;
  uint32_t allMask_;
  const std::vector<std::pair<int, int>>& preplaced_;
  int cur_[32]{};
  int remRows_[32]{};
  size_t solCount_ = 0;
  bool spilled_ = false;
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> spilledSols_;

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
          allMask_ & ~(colMask | (d1Mask >> (n_ - 1 - r)) | (d2Mask >> r));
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
      uint32_t a0 = allMask_ & ~(colMask | (d1Mask >> d1s0) | (d2Mask >> r0));
      if (!a0) return;
      const uint32_t a1Base = allMask_ & ~(colMask | (d1Mask >> d1s1) | (d2Mask >> r1));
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
          allMask_ & ~(colMask | (d1Mask >> (n_ - 1 - r)) | (d2Mask >> r));
      if (!avail) {
        if constexpr (Debug) {
          recordDeadEnd("pruned: row " + std::to_string(r) + " has 0 legal columns");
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
        recordDeadEnd("pruned: an unassigned column has no reachable row");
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

  // ---- Mirror-symmetry fast path when P == 0 ----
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

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  return PreplacedSolver(n, preplaced).solve();
}
