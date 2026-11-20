// Kelompok 12 - Unified N-Queens Solver (All Four Problem Cases, Zero-Doubling Optimized)
//
// Single self-contained C++17 solver defining all four tester entry points:
//   1. solveNQueens   - Bitmask Backtracking + Horizontal Mirror Symmetry + Flat Exact-Reserve Buffer
//   2. solvePreplaced - 3-op Diagonal Bitshift + Dynamic MRV + Unique-Col Prop + Inline rem==2
//   3. solveHoles     - Hall-Threshold Bitmask Kuhn + Dual Row-MRV / Unique-Col Prop + Inline rem==2
//   4. solveWalled    - Zero-Temp-Heap O(V*N) Segment Graph + Bitset Components + Adaptive Warm-Start
//                       + Active-Segment Tracking + Hybrid 5-Cover Clique B&B + Flat Exact-Reserve Buffer
#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Cell = std::pair<int, int>;
using Board = std::vector<Cell>;

constexpr long long kSnapshotEvery = 500;
constexpr int kMaxCells = 192;
constexpr size_t kFlatBufCap = 262144;  // 256 KB static .bss scratch (0 heap)

uint8_t g_flatBuf[kFlatBufCap];

// ============================================================================
// 1. Shared Normal Mirror-Symmetry Core (Normal, P=0, H=0, W=0)
// ============================================================================

class NormalMirrorSolver {
 public:
  explicit NormalMirrorSolver(int n) : n_(n), allMask_(n > 0 ? ((1u << n) - 1u) : 0u) {}

  std::vector<std::vector<int>> solveCols() {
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
    spilledCols_.clear();

    if (snapshotsEnabled()) {
      runSearch<true, false>();
    } else {
      runSearch<false, false>();
    }

    if (spilled_) return std::move(spilledCols_);

    std::vector<std::vector<int>> out;
    out.reserve(halfCount_ * 2);
    const int n = n_;
    const int nMinus1 = n - 1;
    const bool debug = snapshotsEnabled();
    for (size_t i = 0; i < halfCount_; ++i) {
      const uint8_t* src = g_flatBuf + i * static_cast<size_t>(n);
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

  std::vector<Board> solveCells() {
    halfCount_ = 0;
    spilled_ = false;
    spilledCells_.clear();

    if (snapshotsEnabled()) {
      runSearch<true, true>();
    } else {
      runSearch<false, true>();
    }

    if (spilled_) return std::move(spilledCells_);

    std::vector<Board> out;
    out.reserve(halfCount_ * 2);
    const int n = n_;
    const int nMinus1 = n - 1;
    const bool debug = snapshotsEnabled();
    for (size_t i = 0; i < halfCount_; ++i) {
      const uint8_t* src = g_flatBuf + i * static_cast<size_t>(n);
      out.emplace_back();
      Board& a = out.back();
      a.reserve(static_cast<size_t>(n));
      for (int r = 0; r < n; ++r) a.emplace_back(r, static_cast<int>(src[r]));

      out.emplace_back();
      Board& b = out.back();
      b.reserve(static_cast<size_t>(n));
      for (int r = 0; r < n; ++r) b.emplace_back(r, nMinus1 - static_cast<int>(src[r]));

      if (debug) {
        snapshot(a, "board " + std::to_string(out.size() - 1));
        snapshot(b, "board " + std::to_string(out.size()) + " (mirror)");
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
  std::vector<std::vector<int>> spilledCols_;
  std::vector<Board> spilledCells_;

  template <bool AsCells>
  void spillHalf() {
    const int n = n_;
    const int nMinus1 = n - 1;
    if constexpr (AsCells) {
      spilledCells_.reserve(halfCount_ * 2 + 64);
      for (size_t i = 0; i < halfCount_; ++i) {
        const uint8_t* src = g_flatBuf + i * static_cast<size_t>(n);
        spilledCells_.emplace_back();
        Board& a = spilledCells_.back();
        a.reserve(static_cast<size_t>(n));
        for (int r = 0; r < n; ++r) a.emplace_back(r, static_cast<int>(src[r]));
        spilledCells_.emplace_back();
        Board& b = spilledCells_.back();
        b.reserve(static_cast<size_t>(n));
        for (int r = 0; r < n; ++r) b.emplace_back(r, nMinus1 - static_cast<int>(src[r]));
      }
    } else {
      spilledCols_.reserve(halfCount_ * 2 + 64);
      for (size_t i = 0; i < halfCount_; ++i) {
        const uint8_t* src = g_flatBuf + i * static_cast<size_t>(n);
        spilledCols_.emplace_back(static_cast<size_t>(n));
        int* a = spilledCols_.back().data();
        for (int r = 0; r < n; ++r) a[r] = static_cast<int>(src[r]);
        spilledCols_.emplace_back(static_cast<size_t>(n));
        int* b = spilledCols_.back().data();
        for (int r = 0; r < n; ++r) b[r] = nMinus1 - static_cast<int>(src[r]);
      }
    }
    spilled_ = true;
    halfCount_ = 0;
  }

  template <bool AsCells>
  inline void recordHalf() {
    const size_t n = static_cast<size_t>(n_);
    if (!spilled_) {
      if ((halfCount_ + 1) * n <= kFlatBufCap) {
        uint8_t* dst = g_flatBuf + halfCount_ * n;
        for (int r = 0; r < n_; ++r) dst[r] = cur_[r];
        ++halfCount_;
        return;
      }
      spillHalf<AsCells>();
    }
    const int nMinus1 = n_ - 1;
    if constexpr (AsCells) {
      spilledCells_.emplace_back();
      Board& a = spilledCells_.back();
      a.reserve(n);
      for (int r = 0; r < n_; ++r) a.emplace_back(r, static_cast<int>(cur_[r]));
      spilledCells_.emplace_back();
      Board& b = spilledCells_.back();
      b.reserve(n);
      for (int r = 0; r < n_; ++r) b.emplace_back(r, nMinus1 - static_cast<int>(cur_[r]));
    } else {
      spilledCols_.emplace_back(n);
      int* a = spilledCols_.back().data();
      for (int r = 0; r < n_; ++r) a[r] = static_cast<int>(cur_[r]);
      spilledCols_.emplace_back(n);
      int* b = spilledCols_.back().data();
      for (int r = 0; r < n_; ++r) b[r] = nMinus1 - static_cast<int>(cur_[r]);
    }
  }

  template <bool Debug, bool AsCells>
  void dfs(int row, uint32_t cols, uint32_t dLeft, uint32_t dRight) {
    uint32_t avail = allMask_ & ~(cols | dLeft | dRight);
    if (!avail) {
      if constexpr (Debug && !AsCells) {
        if (++deadEnds_ == 1 || deadEnds_ % kSnapshotEvery == 0) {
          Board partial;
          partial.reserve(static_cast<size_t>(row));
          for (int r = 0; r < row; ++r) partial.emplace_back(r, static_cast<int>(cur_[r]));
          snapshot(partial, "dead end at row " + std::to_string(row));
        }
      }
      return;
    }

    if (row == n_ - 1) {
      cur_[row] = static_cast<uint8_t>(__builtin_ctz(avail));
      recordHalf<AsCells>();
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
          recordHalf<AsCells>();
        }
      }
      return;
    }

    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[row] = static_cast<uint8_t>(__builtin_ctz(bit));
      dfs<Debug, AsCells>(nextRow, cols | bit, (dLeft | bit) >> 1, (dRight | bit) << 1);
    }
  }

  template <bool Debug, bool AsCells>
  void runSearch() {
    const int half = n_ >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t bit0 = 1u << c0;
      cur_[0] = static_cast<uint8_t>(c0);
      dfs<Debug, AsCells>(1, bit0, bit0 >> 1, bit0 << 1);
    }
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
        dfs<Debug, AsCells>(2, cols1 | bit1, (dLeft1 | bit1) >> 1, (dRight1 | bit1) << 1);
      }
    }
  }
};

// ============================================================================
// 2. Pre-placed N-Queens Solver
// ============================================================================

class PreplacedSolver {
 public:
  PreplacedSolver(int n, const std::vector<Cell>& preplaced)
      : n_(n), allMask_(n > 0 ? ((1u << n) - 1u) : 0u), preplaced_(preplaced) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0) return {};
    if (preplaced_.empty()) return NormalMirrorSolver(n_).solveCols();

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
  const std::vector<Cell>& preplaced_;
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
      const uint8_t* src = g_flatBuf + i * n;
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
      if ((solCount_ + 1) * n <= kFlatBufCap) {
        uint8_t* dst = g_flatBuf + solCount_ * n;
        for (int r = 0; r < n_; ++r) dst[r] = static_cast<uint8_t>(cur_[r]);
        ++solCount_;
        if constexpr (Debug) {
          Board qs;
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
      const uint8_t* src = g_flatBuf + i * n;
      out.emplace_back(n);
      int* dst = out.back().data();
      for (int r = 0; r < n_; ++r) dst[r] = static_cast<int>(src[r]);
    }
    return out;
  }

  void recordDeadEnd(const std::string& reason) {
    if (++deadEnds_ == 1 || deadEnds_ % kSnapshotEvery == 0) {
      Board partial;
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
};

// ============================================================================
// 3. Holes N-Queens Solver
// ============================================================================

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
    if (holeCount == 0) return NormalMirrorSolver(n_).solveCols();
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
      const uint8_t* src = g_flatBuf + i * n;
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
      if ((solCount_ + 1) * n <= kFlatBufCap) {
        uint8_t* dst = g_flatBuf + solCount_ * n;
        for (int r = 0; r < n_; ++r) dst[r] = static_cast<uint8_t>(cur_[r]);
        ++solCount_;
        if constexpr (Debug) {
          Board qs;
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
      const uint8_t* src = g_flatBuf + i * n;
      out.emplace_back(n);
      int* dst = out.back().data();
      for (int r = 0; r < n_; ++r) dst[r] = static_cast<int>(src[r]);
    }
    return out;
  }

  void recordDeadEnd(const std::string& reason) {
    if (++deadEnds_ == 1 || deadEnds_ % kSnapshotEvery == 0) {
      Board partial;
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
};

// ============================================================================
// 4. Walled N-Queens Solver (Zero-Temp-Heap Hybrid Clique-Cover B&B)
// ============================================================================

struct Bits64 {
  static constexpr int kMaxBits = 64;
  uint64_t a;

  static inline constexpr Bits64 zero() { return {0}; }
  inline bool empty() const { return a == 0; }
  inline bool any() const { return a != 0; }
  inline void set(int i) { a |= (1ULL << i); }
  inline void clear(int i) { a &= ~(1ULL << i); }
  inline bool test(int i) const { return (a >> i) & 1ULL; }
  inline int lsb() const { return __builtin_ctzll(a); }
  inline int popcount() const { return __builtin_popcountll(a); }

  inline Bits64 operator&(const Bits64& o) const { return {a & o.a}; }
  inline Bits64 operator|(const Bits64& o) const { return {a | o.a}; }
  inline Bits64 operator~() const { return {~a}; }
  inline Bits64& operator&=(const Bits64& o) {
    a &= o.a;
    return *this;
  }
  inline Bits64& operator|=(const Bits64& o) {
    a |= o.a;
    return *this;
  }
  inline bool operator==(const Bits64& o) const { return a == o.a; }
};

struct Bits128 {
  static constexpr int kMaxBits = 128;
  uint64_t a, b;

  static inline constexpr Bits128 zero() { return {0, 0}; }
  inline bool empty() const { return (a | b) == 0; }
  inline bool any() const { return (a | b) != 0; }
  inline void set(int i) {
    if (i < 64)
      a |= (1ULL << i);
    else
      b |= (1ULL << (i - 64));
  }
  inline void clear(int i) {
    if (i < 64)
      a &= ~(1ULL << i);
    else
      b &= ~(1ULL << (i - 64));
  }
  inline bool test(int i) const { return i < 64 ? ((a >> i) & 1ULL) : ((b >> (i - 64)) & 1ULL); }
  inline int lsb() const { return a ? __builtin_ctzll(a) : 64 + __builtin_ctzll(b); }
  inline int popcount() const { return __builtin_popcountll(a) + __builtin_popcountll(b); }

  inline Bits128 operator&(const Bits128& o) const { return {a & o.a, b & o.b}; }
  inline Bits128 operator|(const Bits128& o) const { return {a | o.a, b | o.b}; }
  inline Bits128 operator~() const { return {~a, ~b}; }
  inline Bits128& operator&=(const Bits128& o) {
    a &= o.a;
    b &= o.b;
    return *this;
  }
  inline Bits128& operator|=(const Bits128& o) {
    a |= o.a;
    b |= o.b;
    return *this;
  }
  inline bool operator==(const Bits128& o) const { return a == o.a && b == o.b; }
};

struct Bits192 {
  static constexpr int kMaxBits = 192;
  uint64_t a, b, c;

  static inline constexpr Bits192 zero() { return {0, 0, 0}; }
  inline bool empty() const { return (a | b | c) == 0; }
  inline bool any() const { return (a | b | c) != 0; }
  inline void set(int i) {
    if (i < 64)
      a |= (1ULL << i);
    else if (i < 128)
      b |= (1ULL << (i - 64));
    else
      c |= (1ULL << (i - 128));
  }
  inline void clear(int i) {
    if (i < 64)
      a &= ~(1ULL << i);
    else if (i < 128)
      b &= ~(1ULL << (i - 64));
    else
      c &= ~(1ULL << (i - 128));
  }
  inline bool test(int i) const {
    if (i < 64) return (a >> i) & 1ULL;
    if (i < 128) return (b >> (i - 64)) & 1ULL;
    return (c >> (i - 128)) & 1ULL;
  }
  inline int lsb() const {
    if (a) return __builtin_ctzll(a);
    if (b) return 64 + __builtin_ctzll(b);
    return 128 + __builtin_ctzll(c);
  }
  inline int popcount() const {
    return __builtin_popcountll(a) + __builtin_popcountll(b) + __builtin_popcountll(c);
  }

  inline Bits192 operator&(const Bits192& o) const { return {a & o.a, b & o.b, c & o.c}; }
  inline Bits192 operator|(const Bits192& o) const { return {a | o.a, b | o.b, c | o.c}; }
  inline Bits192 operator~() const { return {~a, ~b, ~c}; }
  inline Bits192& operator&=(const Bits192& o) {
    a &= o.a;
    b &= o.b;
    c &= o.c;
    return *this;
  }
  inline Bits192& operator|=(const Bits192& o) {
    a |= o.a;
    b |= o.b;
    c |= o.c;
    return *this;
  }
  inline bool operator==(const Bits192& o) const { return a == o.a && b == o.b && c == o.c; }
};

struct VertexInfo {
  uint8_t r;
  uint8_t c;
  uint8_t seg[4];
};

template <typename Bits>
class WalledComponentSolver {
 public:
  static constexpr int kMaxV = Bits::kMaxBits;
  using SegBits = std::conditional_t<kMaxV <= 64, Bits64, Bits128>;
  static constexpr int kMaxSegs = SegBits::kMaxBits;

  WalledComponentSolver(const VertexInfo* allVerts, const Bits192* globalAdj,
                        const int totalGlobalSegs[4], Bits192 compMask, bool recordSnapshots)
      : recordSnapshots_(recordSnapshots) {
    uint8_t globalIds[kMaxV];
    uint8_t deg[kMaxV];
    m_ = 0;
    Bits192 it = compMask;
    while (!it.empty()) {
      const int gId = it.lsb();
      it.clear(gId);
      globalIds[m_] = static_cast<uint8_t>(gId);
      deg[m_] = static_cast<uint8_t>(globalAdj[gId].popcount());
      ++m_;
    }

    uint8_t perm[kMaxV];
    for (int i = 0; i < m_; ++i) perm[i] = static_cast<uint8_t>(i);
    std::sort(perm, perm + m_, [&](uint8_t a, uint8_t b) {
      if (deg[a] != deg[b]) return deg[a] < deg[b];
      const VertexInfo& va = allVerts[globalIds[a]];
      const VertexInfo& vb = allVerts[globalIds[b]];
      if (va.r != vb.r) return va.r < vb.r;
      return va.c < vb.c;
    });

    allBits_ = Bits{};
    for (int i = 0; i < m_; ++i) {
      allBits_.set(i);
      const VertexInfo& v = allVerts[globalIds[perm[i]]];
      coordR_[i] = v.r;
      coordC_[i] = v.c;
      adj_[i] = Bits{};
      adj_[i].set(i);
    }

    int segMap[kMaxCells];
    for (int d = 0; d < 4; ++d) {
      const int lim = totalGlobalSegs[d];
      for (int s = 0; s < lim; ++s) segMap[s] = -1;
      segCount_[d] = 0;
      initActiveSeg_[d] = SegBits{};

      for (int i = 0; i < m_; ++i) {
        const int gSeg = allVerts[globalIds[perm[i]]].seg[d];
        int localSeg = segMap[gSeg];
        if (localSeg < 0) {
          localSeg = segCount_[d]++;
          segMap[gSeg] = localSeg;
          segMasks_[d][localSeg] = Bits{};
          initActiveSeg_[d].set(localSeg);
        }
        segMasks_[d][localSeg].set(i);
      }

      for (int s = 0; s < segCount_[d]; ++s) {
        Bits tmp = segMasks_[d][s];
        while (!tmp.empty()) {
          const int u = tmp.lsb();
          tmp.clear(u);
          adj_[u] |= segMasks_[d][s];
        }
      }
    }

    for (int i = 0; i < m_; ++i) {
      nonAdj_[i] = allBits_ & (~adj_[i]);
    }
  }

  std::vector<Board> solve(const uint8_t* extraR = nullptr, const uint8_t* extraC = nullptr,
                           int extraCnt = 0) {
    bestSize_ = computeWarmStartLowerBound();
    flatCount_ = 0;
    spilled_ = false;
    spilledBoards_.clear();

    if (recordSnapshots_) {
      dfs<true>(0, allBits_, initActiveSeg_);
    } else {
      dfs<false>(0, allBits_, initActiveSeg_);
    }

    if (spilled_) {
      if (extraCnt > 0) {
        for (Board& b : spilledBoards_) {
          b.reserve(b.size() + static_cast<size_t>(extraCnt));
          for (int k = 0; k < extraCnt; ++k) {
            b.emplace_back(static_cast<int>(extraR[k]), static_cast<int>(extraC[k]));
          }
        }
      }
      return std::move(spilledBoards_);
    }

    std::vector<Board> out;
    out.reserve(flatCount_);
    const int q = bestSize_;
    const size_t stride = static_cast<size_t>(q) * 2;
    const size_t totalQ = static_cast<size_t>(q + extraCnt);
    for (size_t i = 0; i < flatCount_; ++i) {
      out.emplace_back();
      Board& b = out.back();
      b.reserve(totalQ);
      for (int k = 0; k < extraCnt; ++k) {
        b.emplace_back(static_cast<int>(extraR[k]), static_cast<int>(extraC[k]));
      }
      const uint8_t* ptr = g_flatBuf + i * stride;
      for (int k = 0; k < q; ++k) {
        b.emplace_back(static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1]));
      }
    }
    return out;
  }

 private:
  int m_ = 0;
  bool recordSnapshots_ = false;
  Bits allBits_{};
  uint8_t coordR_[kMaxV];
  uint8_t coordC_[kMaxV];
  Bits adj_[kMaxV];
  Bits nonAdj_[kMaxV];
  Bits segMasks_[4][kMaxSegs];
  int segCount_[4];
  SegBits initActiveSeg_[4];

  Bits greedyCliques_[kMaxV];
  uint8_t greedySizes_[kMaxV];
  Bits chosenCliques_[kMaxV];
  uint8_t chosenSizes_[kMaxV];

  uint8_t cur_[kMaxV];
  int bestSize_ = 0;
  size_t flatCount_ = 0;
  bool spilled_ = false;
  long long snapCounter_ = 0;
  std::vector<Board> spilledBoards_;

  static inline uint32_t xorshift32(uint32_t& state) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
  }

  int computeWarmStartLowerBound() const {
    const int trials = (m_ <= 24) ? 1 : (m_ <= 64) ? 2 : 16;
    uint32_t rng = 0x243F6A88u ^ static_cast<uint32_t>(m_ * 2654435761u);

    int bestSz = 0;
    uint8_t chosen[kMaxV];
    uint8_t bestChosen[kMaxV];

    auto runPolish = [&](uint8_t* arr, int sz) -> int {
      uint8_t coverCnt[kMaxV]{};
      for (int i = 0; i < sz; ++i) {
        Bits att = adj_[arr[i]];
        while (!att.empty()) {
          const int u = att.lsb();
          att.clear(u);
          ++coverCnt[u];
        }
      }

      bool improved = true;
      while (improved) {
        improved = false;
        for (int idx = 0; idx < sz; ++idx) {
          const int u = arr[idx];
          Bits excl{};
          Bits nb = adj_[u];
          nb.clear(u);
          while (!nb.empty()) {
            const int x = nb.lsb();
            nb.clear(x);
            if (coverCnt[x] == 1) excl.set(x);
          }
          if (excl.popcount() < 2) continue;

          int rx = -1, ry = -1;
          Bits it = excl;
          while (!it.empty()) {
            const int x = it.lsb();
            it.clear(x);
            Bits compat = excl & nonAdj_[x];
            if (compat.any()) {
              rx = x;
              ry = compat.lsb();
              break;
            }
          }
          if (rx >= 0) {
            Bits dec = adj_[u];
            while (!dec.empty()) {
              const int w = dec.lsb();
              dec.clear(w);
              --coverCnt[w];
            }
            arr[idx] = static_cast<uint8_t>(rx);
            arr[sz++] = static_cast<uint8_t>(ry);
            Bits inc1 = adj_[rx];
            while (!inc1.empty()) {
              const int w = inc1.lsb();
              inc1.clear(w);
              ++coverCnt[w];
            }
            Bits inc2 = adj_[ry];
            while (!inc2.empty()) {
              const int w = inc2.lsb();
              inc2.clear(w);
              ++coverCnt[w];
            }
            improved = true;
            break;
          }
        }
      }
      return sz;
    };

    for (int t = 0; t < trials; ++t) {
      Bits rem = allBits_;
      int sz = 0;

      while (!rem.empty()) {
        int bestV = -1;
        int bestDeg = kMaxV + 1;
        int ties = 0;
        Bits it = rem;
        while (!it.empty()) {
          const int v = it.lsb();
          it.clear(v);
          const int d = (adj_[v] & rem).popcount();
          if (d < bestDeg) {
            bestDeg = d;
            bestV = v;
            ties = 1;
          } else if (d == bestDeg && t > 0) {
            ++ties;
            if ((xorshift32(rng) % static_cast<uint32_t>(ties)) == 0) bestV = v;
          }
        }
        chosen[sz++] = static_cast<uint8_t>(bestV);
        rem &= nonAdj_[bestV];
      }

      if (m_ > 64 && sz >= bestSz - 1) {
        sz = runPolish(chosen, sz);
      }
      if (sz > bestSz) {
        bestSz = sz;
        if (m_ > 24 && m_ <= 64) {
          for (int i = 0; i < sz; ++i) bestChosen[i] = chosen[i];
        }
      }
    }

    if (m_ > 24 && m_ <= 64 && bestSz > 0) {
      bestSz = runPolish(bestChosen, bestSz);
    }
    return bestSz;
  }

  void spillFlatToVector() {
    const int q = bestSize_;
    const size_t stride = static_cast<size_t>(q) * 2;
    spilledBoards_.reserve(flatCount_ + 64);
    for (size_t i = 0; i < flatCount_; ++i) {
      spilledBoards_.emplace_back();
      Board& b = spilledBoards_.back();
      b.reserve(static_cast<size_t>(q));
      const uint8_t* ptr = g_flatBuf + i * stride;
      for (int k = 0; k < q; ++k) {
        b.emplace_back(static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1]));
      }
    }
    spilled_ = true;
    flatCount_ = 0;
  }

  template <bool Debug>
  inline void recordBoard(int placed, const char* tag) {
    if (placed < bestSize_) return;
    if (placed > bestSize_) {
      bestSize_ = placed;
      flatCount_ = 0;
      if (spilled_) {
        spilled_ = false;
        spilledBoards_.clear();
      }
    }

    if constexpr (Debug) {
      if (++snapCounter_ <= 50 || snapCounter_ % kSnapshotEvery == 0) {
        Board b;
        b.reserve(static_cast<size_t>(placed));
        for (int i = 0; i < placed; ++i) b.emplace_back(coordR_[cur_[i]], coordC_[cur_[i]]);
        snapshot(b, std::string(tag) + ": " + std::to_string(placed) + " queens");
      }
    }

    const size_t stride = static_cast<size_t>(placed) * 2;
    if (!spilled_) {
      if ((flatCount_ + 1) * stride <= kFlatBufCap) {
        uint8_t* dst = g_flatBuf + flatCount_ * stride;
        for (int i = 0; i < placed; ++i) {
          dst[2 * i] = coordR_[cur_[i]];
          dst[2 * i + 1] = coordC_[cur_[i]];
        }
        ++flatCount_;
        return;
      }
      spillFlatToVector();
    }

    spilledBoards_.emplace_back();
    Board& b = spilledBoards_.back();
    b.reserve(static_cast<size_t>(placed));
    for (int i = 0; i < placed; ++i) b.emplace_back(coordR_[cur_[i]], coordC_[cur_[i]]);
  }

  template <bool Debug>
  void dfs(int placed, Bits P, const SegBits activeSeg[4]) {
    if (P.empty()) {
      recordBoard<Debug>(placed, "optimal board");
      return;
    }

    const int remVerts = P.popcount();
    const int need = bestSize_ - placed;
    if (remVerts < need) return;

    if (remVerts == 1) {
      cur_[placed] = static_cast<uint8_t>(P.lsb());
      recordBoard<Debug>(placed + 1, "optimal board");
      return;
    }
    if (remVerts == 2) {
      const int u = P.lsb();
      Bits tmp = P;
      tmp.clear(u);
      const int v = tmp.lsb();
      if (!adj_[u].test(v)) {
        cur_[placed] = static_cast<uint8_t>(u);
        cur_[placed + 1] = static_cast<uint8_t>(v);
        recordBoard<Debug>(placed + 2, "optimal board");
      } else if (placed + 1 >= bestSize_) {
        cur_[placed] = static_cast<uint8_t>(u);
        recordBoard<Debug>(placed + 1, "optimal board");
        cur_[placed] = static_cast<uint8_t>(v);
        recordBoard<Debug>(placed + 1, "optimal board");
      }
      return;
    }

    SegBits nextActive[4];
    int bestDir = 0;
    int structK = kMaxV + 1;
    int structMinSz = kMaxV + 1;
    int forcedUnitV = -1;

    for (int d = 0; d < 4; ++d) {
      SegBits alive = activeSeg[d];
      SegBits kept{};
      int cnt = 0;
      int minSz = kMaxV + 1;
      int unitV = -1;
      while (!alive.empty()) {
        const int s = alive.lsb();
        alive.clear(s);
        const Bits inter = segMasks_[d][s] & P;
        if (inter.any()) {
          kept.set(s);
          ++cnt;
          const int sz = inter.popcount();
          if (sz < minSz) {
            minSz = sz;
            if (sz == 1) unitV = inter.lsb();
          }
        }
      }
      if (cnt < need) return;
      nextActive[d] = kept;
      if (cnt < structK || (cnt == structK && minSz < structMinSz)) {
        structK = cnt;
        structMinSz = minSz;
        bestDir = d;
        forcedUnitV = (minSz == 1) ? unitV : -1;
      }
    }

    if (structK == need && forcedUnitV >= 0) {
      cur_[placed] = static_cast<uint8_t>(forcedUnitV);
      dfs<Debug>(placed + 1, P & nonAdj_[forcedUnitV], nextActive);
      return;
    }

    int greedyK = 0;
    int greedyMinSz = kMaxV + 1;
    {
      Bits rem = P;
      while (!rem.empty()) {
        Bits avail = rem;
        Bits clique{};
        int sz = 0;
        while (!avail.empty()) {
          const int v = avail.lsb();
          avail.clear(v);
          rem.clear(v);
          clique.set(v);
          ++sz;
          avail &= adj_[v];
        }
        greedyCliques_[greedyK] = clique;
        greedySizes_[greedyK] = static_cast<uint8_t>(sz);
        if (sz < greedyMinSz) greedyMinSz = sz;
        ++greedyK;
      }
    }
    if (greedyK < need) return;

    int K = 0;
    const bool useGreedy =
        (greedyK < structK) || (greedyK == structK && greedyMinSz <= structMinSz);
    if (useGreedy) {
      K = greedyK;
      for (int i = 0; i < K; ++i) {
        chosenCliques_[i] = greedyCliques_[i];
        chosenSizes_[i] = greedySizes_[i];
      }
    } else {
      SegBits alive = nextActive[bestDir];
      while (!alive.empty()) {
        const int s = alive.lsb();
        alive.clear(s);
        const Bits inter = segMasks_[bestDir][s] & P;
        chosenCliques_[K] = inter;
        chosenSizes_[K] = static_cast<uint8_t>(inter.popcount());
        ++K;
      }
    }

    int writeIdx = 0;
    for (int i = 0; i < K; ++i) {
      if (chosenSizes_[i] == 1) {
        const int v = chosenCliques_[i].lsb();
        if ((adj_[v] & P) == chosenCliques_[i]) {
          cur_[placed++] = static_cast<uint8_t>(v);
          P.clear(v);
          continue;
        }
      }
      chosenCliques_[writeIdx] = chosenCliques_[i];
      chosenSizes_[writeIdx] = chosenSizes_[i];
      ++writeIdx;
    }
    K = writeIdx;

    if (K == 0) {
      recordBoard<Debug>(placed, "optimal board");
      return;
    }
    if (placed + K < bestSize_) return;

    constexpr int kMaxBucket = 16;
    int bucketHead[kMaxBucket + 1];
    int nextInBucket[kMaxV];
    for (int b = 0; b <= kMaxBucket; ++b) bucketHead[b] = -1;
    int maxSz = 1;
    for (int i = 0; i < K; ++i) {
      int sz = chosenSizes_[i];
      if (sz > kMaxBucket) sz = kMaxBucket;
      if (sz > maxSz) maxSz = sz;
      nextInBucket[i] = bucketHead[sz];
      bucketHead[sz] = i;
    }

    uint8_t order[kMaxV];
    uint8_t bound[kMaxV];
    int mOrder = 0;
    int cliqueColor = 0;
    for (int sz = maxSz; sz >= 1; --sz) {
      for (int idx = bucketHead[sz]; idx != -1; idx = nextInBucket[idx]) {
        ++cliqueColor;
        Bits cl = chosenCliques_[idx];
        while (!cl.empty()) {
          const int v = cl.lsb();
          cl.clear(v);
          order[mOrder] = static_cast<uint8_t>(v);
          bound[mOrder] = static_cast<uint8_t>(cliqueColor);
          ++mOrder;
        }
      }
    }

    Bits prefix = P;
    for (int i = mOrder - 1; i >= 0; --i) {
      if (placed + static_cast<int>(bound[i]) < bestSize_) break;
      const int v = static_cast<int>(order[i]);
      prefix.clear(v);
      cur_[placed] = static_cast<uint8_t>(v);
      dfs<Debug>(placed + 1, prefix & nonAdj_[v], nextActive);
    }
  }
};

std::vector<Board> solveWalledImpl(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) != n) return {};
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) != n) return {};
  }

  int cellId[kMaxCells];
  VertexInfo verts[kMaxCells];
  int freeCount = 0;
  int wallCount = 0;

  for (int r = 0; r < n; ++r) {
    const std::string& row = grid[r];
    for (int c = 0; c < n; ++c) {
      if (row[c] == 'W') {
        cellId[r * n + c] = -1;
        ++wallCount;
      } else {
        cellId[r * n + c] = freeCount;
        verts[freeCount] = {static_cast<uint8_t>(r), static_cast<uint8_t>(c), {0, 0, 0, 0}};
        ++freeCount;
      }
    }
  }

  if (freeCount == 0) {
    std::vector<Board> out(1);
    NQ_SNAPSHOT(out[0], "empty optimal board (all walls)");
    return out;
  }

  if (wallCount == 0 && n >= 4) {
    return NormalMirrorSolver(n).solveCells();
  }

  Bits192 globalAdj[kMaxCells];
  Bits192 allGlobalBits{};
  for (int i = 0; i < freeCount; ++i) {
    globalAdj[i] = Bits192{};
    allGlobalBits.set(i);
  }

  int totalSegs[4] = {0, 0, 0, 0};
  int runBuf[32];

  auto flushRun = [&](int dir, int len) {
    if (len == 0) return;
    const uint8_t sid = static_cast<uint8_t>(totalSegs[dir]++);
    Bits192 mask{};
    for (int k = 0; k < len; ++k) {
      const int id = runBuf[k];
      verts[id].seg[dir] = sid;
      mask.set(id);
    }
    for (int k = 0; k < len; ++k) {
      globalAdj[runBuf[k]] |= mask;
    }
  };

  for (int r = 0; r < n; ++r) {
    int len = 0;
    for (int c = 0; c < n; ++c) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(0, len);
        len = 0;
      }
    }
    flushRun(0, len);
  }

  for (int c = 0; c < n; ++c) {
    int len = 0;
    for (int r = 0; r < n; ++r) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(1, len);
        len = 0;
      }
    }
    flushRun(1, len);
  }

  for (int diff = -(n - 1); diff <= n - 1; ++diff) {
    int r = diff >= 0 ? diff : 0;
    int c = diff >= 0 ? 0 : -diff;
    int len = 0;
    while (r < n && c < n) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(2, len);
        len = 0;
      }
      ++r;
      ++c;
    }
    flushRun(2, len);
  }

  for (int sum = 0; sum <= 2 * (n - 1); ++sum) {
    int r = sum < n ? 0 : sum - (n - 1);
    int c = sum - r;
    int len = 0;
    while (r < n && c >= 0) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        runBuf[len++] = id;
      } else if (len > 0) {
        flushRun(3, len);
        len = 0;
      }
      ++r;
      --c;
    }
    flushRun(3, len);
  }

  uint8_t forcedR[kMaxCells];
  uint8_t forcedC[kMaxCells];
  int forcedCount = 0;

  Bits192 cliqueComps[kMaxCells];
  int cliqueCompCount = 0;

  Bits192 complexComps[64];
  int complexCompSizes[64];
  int complexCompCount = 0;

  Bits192 unvisited = allGlobalBits;
  while (!unvisited.empty()) {
    const int start = unvisited.lsb();
    unvisited.clear(start);
    Bits192 comp{};
    comp.set(start);
    Bits192 frontier = globalAdj[start] & unvisited;
    while (!frontier.empty()) {
      const int u = frontier.lsb();
      frontier.clear(u);
      unvisited.clear(u);
      comp.set(u);
      frontier |= (globalAdj[u] & unvisited);
    }

    const int compSize = comp.popcount();
    if (compSize == 1) {
      forcedR[forcedCount] = verts[start].r;
      forcedC[forcedCount] = verts[start].c;
      ++forcedCount;
      continue;
    }

    bool isClique = true;
    Bits192 it = comp;
    while (!it.empty()) {
      const int u = it.lsb();
      it.clear(u);
      if (!(globalAdj[u] == comp)) {
        isClique = false;
        break;
      }
    }
    if (isClique) {
      cliqueComps[cliqueCompCount++] = comp;
      continue;
    }

    complexComps[complexCompCount] = comp;
    complexCompSizes[complexCompCount] = compSize;
    ++complexCompCount;
  }

  const bool debug = snapshotsEnabled();
  const bool singleComplexNoCliques = (cliqueCompCount == 0 && complexCompCount == 1);

  if (singleComplexNoCliques) {
    const int m = complexCompSizes[0];
    const bool recSnap = debug && forcedCount == 0;
    std::vector<Board> sol;
    if (m <= 64) {
      sol = WalledComponentSolver<Bits64>(verts, globalAdj, totalSegs, complexComps[0], recSnap)
                .solve(forcedR, forcedC, forcedCount);
    } else if (m <= 128) {
      sol = WalledComponentSolver<Bits128>(verts, globalAdj, totalSegs, complexComps[0], recSnap)
                .solve(forcedR, forcedC, forcedCount);
    } else {
      sol = WalledComponentSolver<Bits192>(verts, globalAdj, totalSegs, complexComps[0], recSnap)
                .solve(forcedR, forcedC, forcedCount);
    }
    if (debug && forcedCount > 0) {
      for (size_t i = 0; i < sol.size(); ++i) {
        if (i < 50 || (i + 1) % kSnapshotEvery == 0) {
          snapshot(sol[i], "optimal board " + std::to_string(i + 1) + " (" +
                               std::to_string(sol[i].size()) + " queens)");
        }
      }
    }
    return sol;
  }

  std::vector<std::vector<Board>> compSolutions;
  compSolutions.reserve(static_cast<size_t>(cliqueCompCount + complexCompCount));

  for (int i = 0; i < cliqueCompCount; ++i) {
    std::vector<Board> cb;
    cb.reserve(static_cast<size_t>(cliqueComps[i].popcount()));
    Bits192 it = cliqueComps[i];
    while (!it.empty()) {
      const int u = it.lsb();
      it.clear(u);
      cb.push_back({{static_cast<int>(verts[u].r), static_cast<int>(verts[u].c)}});
    }
    compSolutions.push_back(std::move(cb));
  }

  for (int i = 0; i < complexCompCount; ++i) {
    const int m = complexCompSizes[i];
    if (m <= 64) {
      compSolutions.push_back(
          WalledComponentSolver<Bits64>(verts, globalAdj, totalSegs, complexComps[i], false).solve());
    } else if (m <= 128) {
      compSolutions.push_back(
          WalledComponentSolver<Bits128>(verts, globalAdj, totalSegs, complexComps[i], false).solve());
    } else {
      compSolutions.push_back(
          WalledComponentSolver<Bits192>(verts, globalAdj, totalSegs, complexComps[i], false).solve());
    }
  }

  size_t totalBoards = 1;
  for (const auto& cs : compSolutions) totalBoards *= cs.size();

  std::vector<Board> result;
  result.reserve(totalBoards);

  Cell acc[kMaxCells];
  for (int i = 0; i < forcedCount; ++i) {
    acc[i] = {static_cast<int>(forcedR[i]), static_cast<int>(forcedC[i])};
  }

  auto combine = [&](auto&& self, size_t compIdx, size_t curLen) -> void {
    if (compIdx == compSolutions.size()) {
      result.emplace_back(acc, acc + curLen);
      if (debug && (result.size() <= 50 || result.size() % kSnapshotEvery == 0)) {
        snapshot(result.back(), "optimal board " + std::to_string(result.size()) + " (" +
                                    std::to_string(curLen) + " queens)");
      }
      return;
    }
    for (const auto& b : compSolutions[compIdx]) {
      size_t k = curLen;
      for (const auto& cell : b) acc[k++] = cell;
      self(self, compIdx + 1, k);
    }
  };
  combine(combine, 0, static_cast<size_t>(forcedCount));

  return result;
}

}  // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  return NormalMirrorSolver(n).solveCols();
}

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  return PreplacedSolver(n, preplaced).solve();
}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  return HolesSolver(n, grid).solve();
}

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  return solveWalledImpl(n, grid);
}
