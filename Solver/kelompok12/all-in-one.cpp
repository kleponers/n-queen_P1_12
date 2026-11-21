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
constexpr size_t kPoolCap = 1u << 22;
constexpr size_t kFlatBufCap = 262144;

uint8_t g_pool[kPoolCap];
size_t g_poolUsed = 0;
uint8_t g_flatBuf[kFlatBufCap];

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
    const uint8_t nMinus1 = static_cast<uint8_t>(n - 1);
    const bool debug = snapshotsEnabled();
    uint8_t mir[32];
    for (size_t i = 0; i < halfCount_; ++i) {
      const uint8_t* src = g_flatBuf + i * static_cast<size_t>(n);
      out.emplace_back(src, src + n);
      for (int r = 0; r < n; ++r) mir[r] = nMinus1 - src[r];
      out.emplace_back(mir, mir + n);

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
    const uint8_t nMinus1 = static_cast<uint8_t>(n - 1);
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
        for (int r = 0; r < n; ++r) b.emplace_back(r, static_cast<int>(nMinus1 - src[r]));
      }
    } else {
      uint8_t mir[32];
      spilledCols_.reserve(halfCount_ * 2 + 64);
      for (size_t i = 0; i < halfCount_; ++i) {
        const uint8_t* src = g_flatBuf + i * static_cast<size_t>(n);
        spilledCols_.emplace_back(src, src + n);
        for (int r = 0; r < n; ++r) mir[r] = nMinus1 - src[r];
        spilledCols_.emplace_back(mir, mir + n);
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
    const uint8_t nMinus1 = static_cast<uint8_t>(n_ - 1);
    if constexpr (AsCells) {
      spilledCells_.emplace_back();
      Board& a = spilledCells_.back();
      a.reserve(n);
      for (int r = 0; r < n_; ++r) a.emplace_back(r, static_cast<int>(cur_[r]));
      spilledCells_.emplace_back();
      Board& b = spilledCells_.back();
      b.reserve(n);
      for (int r = 0; r < n_; ++r) b.emplace_back(r, static_cast<int>(nMinus1 - cur_[r]));
    } else {
      uint8_t mir[32];
      for (int r = 0; r < n_; ++r) mir[r] = nMinus1 - cur_[r];
      spilledCols_.emplace_back(cur_, cur_ + n_);
      spilledCols_.emplace_back(mir, mir + n_);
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
      spilledSols_.emplace_back(src, src + n);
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
      out.emplace_back(src, src + n);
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
};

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
    // Teorema Hall: kegagalan matching saat semua baris/kolom tidak kosong butuh >= 2n - 2 lubang.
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
      spilledSols_.emplace_back(src, src + n);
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
      out.emplace_back(src, src + n);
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

    uint32_t availBuf[16];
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

struct CompOut {
  int q = 0;
  size_t off = 0;
  size_t count = 0;
  bool spilled = false;
  std::vector<Board> spill;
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

    allBits_ = Bits::zero();
    for (int i = 0; i < m_; ++i) {
      allBits_.set(i);
      const VertexInfo& v = allVerts[globalIds[perm[i]]];
      coordR_[i] = v.r;
      coordC_[i] = v.c;
      adj_[i] = Bits::zero();
      adj_[i].set(i);
    }

    int segMap[kMaxCells];
    for (int d = 0; d < 4; ++d) {
      const int lim = totalGlobalSegs[d];
      for (int s = 0; s < lim; ++s) segMap[s] = -1;
      segCount_[d] = 0;
      initActiveSeg_[d] = SegBits::zero();

      for (int i = 0; i < m_; ++i) {
        const int gSeg = allVerts[globalIds[perm[i]]].seg[d];
        int localSeg = segMap[gSeg];
        if (localSeg < 0) {
          localSeg = segCount_[d]++;
          segMap[gSeg] = localSeg;
          segMasks_[d][localSeg] = Bits::zero();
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

  void solveInto(CompOut& out) {
    best_ = computeWarmStartLowerBound();
    ub_ = computeRootUpperBound();

    // 2-fase: cari alpha eksak dengan pruning ketat target = best + 1, lalu enumerasi ke static pool.
    if (best_ < ub_) {
      target_ = best_ + 1;
      stop_ = false;
      dfs<false, false>(0, allBits_, initActiveSeg_);
    }

    out.q = best_;
    out.off = g_poolUsed;
    out.count = 0;
    out.spilled = false;
    out.spill.clear();
    out_ = &out;
    target_ = best_;
    stop_ = false;

    if (recordSnapshots_) {
      dfs<true, true>(0, allBits_, initActiveSeg_);
    } else {
      dfs<false, true>(0, allBits_, initActiveSeg_);
    }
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

  Bits chosenCliques_[kMaxV];
  uint8_t chosenSizes_[kMaxV];

  uint8_t cur_[kMaxV];
  int best_ = 0;
  int ub_ = 0;
  int target_ = 0;
  bool stop_ = false;
  long long snapCounter_ = 0;
  CompOut* out_ = nullptr;

  static inline uint32_t xorshift32(uint32_t& state) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
  }

  int computeRootUpperBound() const {
    int ub = segCount_[0];
    for (int d = 1; d < 4; ++d) {
      if (segCount_[d] < ub) ub = segCount_[d];
    }
    int gK = 0;
    Bits rem = allBits_;
    while (!rem.empty()) {
      Bits avail = rem;
      while (!avail.empty()) {
        const int v = avail.lsb();
        avail.clear(v);
        rem.clear(v);
        avail &= adj_[v];
      }
      ++gK;
      if (gK >= ub) return ub;
    }
    return gK;
  }

  int computeWarmStartLowerBound() const {
    const int trials = (m_ <= 96) ? 1 : 3;
    uint32_t rng = 0x243F6A88u ^ static_cast<uint32_t>(m_ * 2654435761u);

    int bestSz = 0;
    uint8_t chosen[kMaxV];
    uint8_t bestChosen[kMaxV];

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

      if (sz > bestSz) {
        bestSz = sz;
        if (m_ > 96) {
          for (int i = 0; i < sz; ++i) bestChosen[i] = chosen[i];
        }
      }
    }

    if (m_ <= 96 || bestSz == 0) return bestSz;

    uint8_t coverCnt[kMaxV];
    for (int i = 0; i < m_; ++i) coverCnt[i] = 0;
    for (int i = 0; i < bestSz; ++i) {
      Bits att = adj_[bestChosen[i]];
      while (!att.empty()) {
        const int u = att.lsb();
        att.clear(u);
        ++coverCnt[u];
      }
    }

    bool improved = true;
    while (improved) {
      improved = false;
      for (int idx = 0; idx < bestSz; ++idx) {
        const int u = bestChosen[idx];
        Bits excl = Bits::zero();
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
          bestChosen[idx] = static_cast<uint8_t>(rx);
          bestChosen[bestSz++] = static_cast<uint8_t>(ry);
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
    return bestSz;
  }

  void spillComponentPool() {
    CompOut& out = *out_;
    const int q = out.q;
    const size_t stride = static_cast<size_t>(q) * 2;
    out.spill.reserve(out.count + 64);
    for (size_t i = 0; i < out.count; ++i) {
      out.spill.emplace_back();
      Board& b = out.spill.back();
      b.reserve(static_cast<size_t>(q));
      const uint8_t* ptr = g_pool + out.off + i * stride;
      for (int k = 0; k < q; ++k) {
        b.emplace_back(static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1]));
      }
    }
    g_poolUsed = out.off;
    out.spilled = true;
    out.count = 0;
  }

  template <bool Debug, bool Enum>
  inline void onLeaf(int placed) {
    if constexpr (!Enum) {
      if (placed > best_) {
        best_ = placed;
        target_ = best_ + 1;
        if (best_ >= ub_) stop_ = true;
      }
    } else {
      if (placed != target_) return;
      CompOut& out = *out_;
      if constexpr (Debug) {
        if (++snapCounter_ <= 50 || snapCounter_ % kSnapshotEvery == 0) {
          Board b;
          b.reserve(static_cast<size_t>(placed));
          for (int i = 0; i < placed; ++i) b.emplace_back(coordR_[cur_[i]], coordC_[cur_[i]]);
          snapshot(b, "optimal board " + std::to_string(snapCounter_) + ": " +
                          std::to_string(placed) + " queens");
        }
      }
      const size_t stride = static_cast<size_t>(placed) * 2;
      if (!out.spilled) {
        if (g_poolUsed + stride <= kPoolCap) {
          uint8_t* dst = g_pool + g_poolUsed;
          for (int i = 0; i < placed; ++i) {
            dst[2 * i] = coordR_[cur_[i]];
            dst[2 * i + 1] = coordC_[cur_[i]];
          }
          g_poolUsed += stride;
          ++out.count;
          return;
        }
        spillComponentPool();
      }
      out.spill.emplace_back();
      Board& b = out.spill.back();
      b.reserve(static_cast<size_t>(placed));
      for (int i = 0; i < placed; ++i) b.emplace_back(coordR_[cur_[i]], coordC_[cur_[i]]);
    }
  }

  template <bool Debug, bool Enum>
  void dfs(int placed, Bits P, const SegBits activeSeg[4]) {
    if constexpr (!Enum) {
      if (stop_) return;
    }

    if (P.empty()) {
      onLeaf<Debug, Enum>(placed);
      return;
    }

    const int remVerts = P.popcount();
    const int need = target_ - placed;
    if (remVerts < need) return;

    if (remVerts == 1) {
      cur_[placed] = static_cast<uint8_t>(P.lsb());
      onLeaf<Debug, Enum>(placed + 1);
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
        onLeaf<Debug, Enum>(placed + 2);
      } else if (placed + 1 >= target_) {
        cur_[placed] = static_cast<uint8_t>(u);
        onLeaf<Debug, Enum>(placed + 1);
        if constexpr (Enum) {
          cur_[placed] = static_cast<uint8_t>(v);
          onLeaf<Debug, Enum>(placed + 1);
        }
      }
      return;
    }

    SegBits nextActive[4];
    int bestDir = 0;
    int structK = kMaxV + 1;

    for (int d = 0; d < 4; ++d) {
      SegBits alive = activeSeg[d];
      SegBits kept = SegBits::zero();
      int cnt = 0;
      while (!alive.empty()) {
        const int s = alive.lsb();
        alive.clear(s);
        if ((segMasks_[d][s] & P).any()) {
          kept.set(s);
          ++cnt;
        }
      }
      if (cnt < need) return;
      nextActive[d] = kept;
      if (cnt < structK) {
        structK = cnt;
        bestDir = d;
      }
    }

    int greedyK = 0;
    {
      Bits rem = P;
      while (!rem.empty()) {
        Bits avail = rem;
        Bits clique = Bits::zero();
        int sz = 0;
        while (!avail.empty()) {
          const int v = avail.lsb();
          avail.clear(v);
          rem.clear(v);
          clique.set(v);
          ++sz;
          avail &= adj_[v];
        }
        chosenCliques_[greedyK] = clique;
        chosenSizes_[greedyK] = static_cast<uint8_t>(sz);
        ++greedyK;
      }
    }
    if (greedyK < need) return;

    int K = greedyK;
    if (structK < greedyK) {
      K = 0;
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
      onLeaf<Debug, Enum>(placed);
      return;
    }

    const int need2 = target_ - placed;
    if (K < need2) return;

    if (K == need2) {
      int bi = 0;
      for (int i = 1; i < K; ++i) {
        if (chosenSizes_[i] < chosenSizes_[bi]) bi = i;
      }
      Bits cl = chosenCliques_[bi];
      while (!cl.empty()) {
        const int v = cl.lsb();
        cl.clear(v);
        cur_[placed] = static_cast<uint8_t>(v);
        dfs<Debug, Enum>(placed + 1, P & nonAdj_[v], nextActive);
        if constexpr (!Enum) {
          if (stop_ || placed + K < target_) return;
        }
      }
      return;
    }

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
      if (placed + static_cast<int>(bound[i]) < target_) break;
      const int v = static_cast<int>(order[i]);
      prefix.clear(v);
      cur_[placed] = static_cast<uint8_t>(v);
      dfs<Debug, Enum>(placed + 1, prefix & nonAdj_[v], nextActive);
      if constexpr (!Enum) {
        if (stop_) return;
      }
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

  g_poolUsed = 0;

  Bits192 globalAdj[kMaxCells];
  Bits192 allGlobalBits = Bits192::zero();
  for (int i = 0; i < freeCount; ++i) {
    globalAdj[i] = Bits192::zero();
    allGlobalBits.set(i);
  }

  int totalSegs[4] = {0, 0, 0, 0};
  int runBuf[32];

  auto flushRun = [&](int dir, int len) {
    if (len == 0) return;
    const uint8_t sid = static_cast<uint8_t>(totalSegs[dir]++);
    Bits192 mask = Bits192::zero();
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
    Bits192 comp = Bits192::zero();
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
  const int numComps = cliqueCompCount + complexCompCount;
  CompOut outs[kMaxCells];
  int outIdx = 0;

  for (int i = 0; i < cliqueCompCount; ++i) {
    CompOut& o = outs[outIdx++];
    o.q = 1;
    o.off = g_poolUsed;
    o.count = 0;
    o.spilled = false;
    Bits192 it = cliqueComps[i];
    while (!it.empty()) {
      const int u = it.lsb();
      it.clear(u);
      g_pool[g_poolUsed++] = verts[u].r;
      g_pool[g_poolUsed++] = verts[u].c;
      ++o.count;
    }
  }

  const bool snapInside = debug && numComps == 1 && forcedCount == 0;
  for (int i = 0; i < complexCompCount; ++i) {
    CompOut& o = outs[outIdx++];
    const int m = complexCompSizes[i];
    if (m <= 64) {
      WalledComponentSolver<Bits64>(verts, globalAdj, totalSegs, complexComps[i], snapInside)
          .solveInto(o);
    } else if (m <= 128) {
      WalledComponentSolver<Bits128>(verts, globalAdj, totalSegs, complexComps[i], snapInside)
          .solveInto(o);
    } else {
      WalledComponentSolver<Bits192>(verts, globalAdj, totalSegs, complexComps[i], snapInside)
          .solveInto(o);
    }
  }

  size_t totalBoards = 1;
  size_t totalQueens = static_cast<size_t>(forcedCount);
  for (int i = 0; i < numComps; ++i) {
    const size_t cnt = outs[i].spilled ? outs[i].spill.size() : outs[i].count;
    totalBoards *= cnt;
    totalQueens += static_cast<size_t>(outs[i].q);
  }

  std::vector<Board> result;
  result.reserve(totalBoards);

  size_t idx[kMaxCells]{};
  for (size_t t = 0; t < totalBoards; ++t) {
    result.emplace_back();
    Board& b = result.back();
    b.reserve(totalQueens);
    for (int k = 0; k < forcedCount; ++k) {
      b.emplace_back(static_cast<int>(forcedR[k]), static_cast<int>(forcedC[k]));
    }
    for (int i = 0; i < numComps; ++i) {
      if (outs[i].spilled) {
        const Board& sb = outs[i].spill[idx[i]];
        b.insert(b.end(), sb.begin(), sb.end());
      } else {
        const size_t q = static_cast<size_t>(outs[i].q);
        const uint8_t* ptr = g_pool + outs[i].off + idx[i] * 2 * q;
        for (size_t k = 0; k < q; ++k) {
          b.emplace_back(static_cast<int>(ptr[2 * k]), static_cast<int>(ptr[2 * k + 1]));
        }
      }
    }
    if (debug && !snapInside && (result.size() <= 50 || result.size() % kSnapshotEvery == 0)) {
      snapshot(b, "optimal board " + std::to_string(result.size()) + " (" +
                      std::to_string(b.size()) + " queens)");
    }
    for (int i = numComps - 1; i >= 0; --i) {
      const size_t cnt = outs[i].spilled ? outs[i].spill.size() : outs[i].count;
      if (++idx[i] < cnt) break;
      idx[i] = 0;
    }
  }

  return result;
}

}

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
