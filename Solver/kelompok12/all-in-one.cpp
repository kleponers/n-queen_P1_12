// Kelompok 12 - Unified N-Queens Solver (All Four Problem Cases)
//
// Single self-contained C++17 solver defining all four tester entry points:
//   1. solveNQueens   - Bitmask Backtracking + Horizontal Mirror Symmetry
//   2. solvePreplaced - Bitmask Backtracking + Dynamic MRV + Forward Checking + Column-Cover
//   3. solveHoles     - Bipartite Perfect Matching Pre-check + Dual Row-MRV / Unique-Column Propagation
//   4. solveWalled    - Segment Decomposition + Connected Component Splitting + Warm-Start +
//                       Hybrid Structural & Bitset Clique-Cover Branch-and-Bound (All-MIS)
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

// ============================================================================
// 1. Shared Normal Mirror-Symmetry Core (used by Normal, P=0, H=0, W=0)
// ============================================================================

class NormalMirrorSolver {
 public:
  explicit NormalMirrorSolver(int n) : n_(n), allMask_(n > 0 ? ((1u << n) - 1u) : 0u) {}

  std::vector<std::vector<int>> solveCols() {
    if (n_ <= 0) return {};
    if (n_ == 1) {
      std::vector<std::vector<int>> out;
      out.push_back({0});
      NQ_SNAPSHOT(nq::queensOf(out[0]), "solution 1");
      return out;
    }
    if (n_ == 2 || n_ == 3) return {};

    if (snapshotsEnabled()) {
      runSearch<true, false>();
    } else {
      runSearch<false, false>();
    }
    return std::move(colSolutions_);
  }

  std::vector<Board> solveCells() {
    if (snapshotsEnabled()) {
      runSearch<true, true>();
    } else {
      runSearch<false, true>();
    }
    return std::move(cellSolutions_);
  }

 private:
  int n_;
  uint32_t allMask_;
  int cur_[32]{};
  int mir_[32]{};
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> colSolutions_;
  std::vector<Board> cellSolutions_;

  template <bool Debug, bool AsCells>
  inline void emitPair() {
    if constexpr (AsCells) {
      Board a;
      a.reserve(static_cast<size_t>(n_));
      Board b;
      b.reserve(static_cast<size_t>(n_));
      for (int r = 0; r < n_; ++r) {
        a.emplace_back(r, cur_[r]);
        b.emplace_back(r, n_ - 1 - cur_[r]);
      }
      if constexpr (Debug) {
        snapshot(a, "board " + std::to_string(cellSolutions_.size() + 1));
        snapshot(b, "board " + std::to_string(cellSolutions_.size() + 2) + " (mirror)");
      }
      cellSolutions_.push_back(std::move(a));
      cellSolutions_.push_back(std::move(b));
    } else {
      colSolutions_.emplace_back(cur_, cur_ + n_);
      for (int r = 0; r < n_; ++r) mir_[r] = n_ - 1 - cur_[r];
      colSolutions_.emplace_back(mir_, mir_ + n_);
      if constexpr (Debug) {
        snapshot(nq::queensOf(colSolutions_[colSolutions_.size() - 2]),
                 "solution " + std::to_string(colSolutions_.size() - 1));
        snapshot(nq::queensOf(colSolutions_.back()),
                 "solution " + std::to_string(colSolutions_.size()) + " (mirror)");
      }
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
          for (int r = 0; r < row; ++r) partial.emplace_back(r, cur_[r]);
          snapshot(partial, "dead end at row " + std::to_string(row));
        }
      }
      return;
    }

    if (row == n_ - 1) {
      cur_[row] = __builtin_ctz(avail);
      emitPair<Debug, AsCells>();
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
          emitPair<Debug, AsCells>();
        }
      }
      return;
    }

    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[row] = __builtin_ctz(bit);
      dfs<Debug, AsCells>(nextRow, cols | bit, (dLeft | bit) >> 1, (dRight | bit) << 1);
    }
  }

  template <bool Debug, bool AsCells>
  void runSearch() {
    const int half = n_ >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t bit0 = 1u << c0;
      cur_[0] = c0;
      dfs<Debug, AsCells>(1, bit0, bit0 >> 1, bit0 << 1);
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
  const std::vector<Cell>& preplaced_;
  int cur_[32]{};
  int remRows_[32]{};
  long long deadEnds_ = 0;
  std::vector<std::vector<int>> solutions_;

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
};

// ============================================================================
// 3. Holes N-Queens Solver
// ============================================================================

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
      if (mask == 0) return {};
      rowMask_[r] = mask;
      colUnion |= mask;
    }

    if (colUnion != allMask_) return {};
    if (holeCount == 0) return NormalMirrorSolver(n_).solveCols();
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
// 4. Walled N-Queens Solver (Hybrid Clique-Cover Branch-and-Bound All-MIS)
// ============================================================================

struct Bits64 {
  static constexpr int kMaxBits = 64;
  uint64_t a = 0;

  inline bool empty() const { return a == 0; }
  inline bool any() const { return a != 0; }
  inline void set(int i) { a |= (1ULL << i); }
  inline void clear(int i) { a &= ~(1ULL << i); }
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
  uint64_t a = 0, b = 0;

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
  uint64_t a = 0, b = 0, c = 0;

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
  int r;
  int c;
  int seg[4];
};

template <typename Bits>
class WalledComponentSolver {
 public:
  static constexpr int kMaxV = Bits::kMaxBits;

  WalledComponentSolver(const std::vector<VertexInfo>& verts, bool recordSnapshots)
      : m_(static_cast<int>(verts.size())), recordSnapshots_(recordSnapshots) {
    std::vector<int> deg(m_, 0);
    for (int i = 0; i < m_; ++i) {
      for (int j = i + 1; j < m_; ++j) {
        if (verts[i].seg[0] == verts[j].seg[0] || verts[i].seg[1] == verts[j].seg[1] ||
            verts[i].seg[2] == verts[j].seg[2] || verts[i].seg[3] == verts[j].seg[3]) {
          ++deg[i];
          ++deg[j];
        }
      }
    }

    std::vector<int> perm(m_);
    for (int i = 0; i < m_; ++i) perm[i] = i;
    std::sort(perm.begin(), perm.end(), [&](int a, int b) {
      if (deg[a] != deg[b]) return deg[a] < deg[b];
      if (verts[a].r != verts[b].r) return verts[a].r < verts[b].r;
      return verts[a].c < verts[b].c;
    });

    allBits_ = Bits{};
    for (int i = 0; i < m_; ++i) {
      allBits_.set(i);
      coords_[i] = {verts[perm[i]].r, verts[perm[i]].c};
      adj_[i] = Bits{};
      adj_[i].set(i);
    }

    for (int d = 0; d < 4; ++d) {
      segCount_[d] = 0;
      std::vector<std::pair<int, int>> pairs;
      pairs.reserve(static_cast<size_t>(m_));
      for (int i = 0; i < m_; ++i) pairs.emplace_back(verts[perm[i]].seg[d], i);
      std::sort(pairs.begin(), pairs.end());

      int idx = 0;
      while (idx < m_) {
        const int sid = pairs[idx].first;
        Bits mask{};
        while (idx < m_ && pairs[idx].first == sid) {
          mask.set(pairs[idx].second);
          ++idx;
        }
        segMasks_[d][segCount_[d]++] = mask;
        Bits tmp = mask;
        while (!tmp.empty()) {
          const int u = tmp.lsb();
          tmp.clear(u);
          adj_[u] |= mask;
        }
      }
    }

    for (int i = 0; i < m_; ++i) {
      nonAdj_[i] = allBits_ & (~adj_[i]);
    }
  }

  std::vector<Board> solve() {
    bestSize_ = computeWarmStartLowerBound();
    if (recordSnapshots_) {
      dfs<true>(0, allBits_);
    } else {
      dfs<false>(0, allBits_);
    }
    return std::move(bestBoards_);
  }

 private:
  int m_;
  bool recordSnapshots_;
  Bits allBits_{};
  Cell coords_[kMaxV];
  Bits adj_[kMaxV];
  Bits nonAdj_[kMaxV];
  Bits segMasks_[4][kMaxV];
  int segCount_[4]{};

  Bits greedyCliques_[kMaxV];
  int greedySizes_[kMaxV];
  Bits chosenCliques_[kMaxV];
  int chosenSizes_[kMaxV];

  int cur_[kMaxV]{};
  int bestSize_ = 0;
  long long snapCounter_ = 0;
  std::vector<Board> bestBoards_;

  static inline uint32_t xorshift32(uint32_t& state) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
  }

  int computeWarmStartLowerBound() const {
    int best = 0;
    uint32_t rng = 0x243F6A88u ^ static_cast<uint32_t>(m_ * 2654435761u);
    const int trials = m_ <= 32 ? 12 : 28;

    int chosen[kMaxV];
    int coverCnt[kMaxV];

    for (int t = 0; t < trials; ++t) {
      Bits rem = allBits_;
      int sz = 0;
      for (int i = 0; i < m_; ++i) coverCnt[i] = 0;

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
        chosen[sz++] = bestV;
        Bits attacked = adj_[bestV];
        while (!attacked.empty()) {
          const int u = attacked.lsb();
          attacked.clear(u);
          ++coverCnt[u];
        }
        rem &= nonAdj_[bestV];
      }

      bool improved = true;
      while (improved) {
        improved = false;
        for (int idx = 0; idx < sz; ++idx) {
          const int u = chosen[idx];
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
            chosen[idx] = rx;
            chosen[sz++] = ry;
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

      if (sz > best) best = sz;
    }
    return best;
  }

  template <bool Debug>
  inline void emitBoard(int placed, const char* tag) {
    Board b;
    b.reserve(static_cast<size_t>(placed));
    for (int i = 0; i < placed; ++i) b.push_back(coords_[cur_[i]]);
    if constexpr (Debug) {
      if (++snapCounter_ <= 50 || snapCounter_ % kSnapshotEvery == 0) {
        snapshot(b, std::string(tag) + ": " + std::to_string(placed) + " queens");
      }
    }
    bestBoards_.push_back(std::move(b));
  }

  template <bool Debug>
  void dfs(int placed, Bits P) {
    if (P.empty()) {
      if (placed > bestSize_) {
        bestSize_ = placed;
        bestBoards_.clear();
        emitBoard<Debug>(placed, "new record");
      } else if (placed == bestSize_) {
        emitBoard<Debug>(placed, "optimal board");
      }
      return;
    }

    const int need = bestSize_ - placed;
    if (P.popcount() < need) return;

    int bestDir = 0;
    int structK = kMaxV + 1;
    int structMinSz = kMaxV + 1;

    for (int d = 0; d < 4; ++d) {
      int cnt = 0;
      int minSz = kMaxV + 1;
      const int sc = segCount_[d];
      for (int s = 0; s < sc; ++s) {
        const Bits inter = segMasks_[d][s] & P;
        if (inter.any()) {
          ++cnt;
          const int sz = inter.popcount();
          if (sz < minSz) minSz = sz;
        }
      }
      if (cnt < need) return;
      if (cnt < structK || (cnt == structK && minSz < structMinSz)) {
        structK = cnt;
        structMinSz = minSz;
        bestDir = d;
      }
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
        greedySizes_[greedyK] = sz;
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
      const int sc = segCount_[bestDir];
      for (int s = 0; s < sc; ++s) {
        const Bits inter = segMasks_[bestDir][s] & P;
        if (inter.any()) {
          chosenCliques_[K] = inter;
          chosenSizes_[K] = inter.popcount();
          ++K;
        }
      }
    }

    int writeIdx = 0;
    for (int i = 0; i < K; ++i) {
      if (chosenSizes_[i] == 1) {
        const int v = chosenCliques_[i].lsb();
        if ((adj_[v] & P) == chosenCliques_[i]) {
          cur_[placed++] = v;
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
      if (placed > bestSize_) {
        bestSize_ = placed;
        bestBoards_.clear();
        emitBoard<Debug>(placed, "new record");
      } else if (placed == bestSize_) {
        emitBoard<Debug>(placed, "optimal board");
      }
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
      cur_[placed] = v;
      dfs<Debug>(placed + 1, prefix & nonAdj_[v]);
    }
  }
};

std::vector<Board> solveWalledImpl(int n, const std::vector<std::string>& grid) {
  if (n <= 0) return {};

  int wallCount = 0;
  int freeCount = 0;
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'W')
        ++wallCount;
      else
        ++freeCount;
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

  std::vector<int> cellId(static_cast<size_t>(n * n), -1);
  std::vector<VertexInfo> verts;
  verts.reserve(static_cast<size_t>(freeCount));
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] != 'W') {
        cellId[r * n + c] = static_cast<int>(verts.size());
        verts.push_back({r, c, {-1, -1, -1, -1}});
      }
    }
  }

  int segId = 0;
  for (int r = 0; r < n; ++r) {
    bool inSeg = false;
    for (int c = 0; c < n; ++c) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        if (!inSeg) {
          ++segId;
          inSeg = true;
        }
        verts[id].seg[0] = segId - 1;
      } else {
        inSeg = false;
      }
    }
  }

  segId = 0;
  for (int c = 0; c < n; ++c) {
    bool inSeg = false;
    for (int r = 0; r < n; ++r) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        if (!inSeg) {
          ++segId;
          inSeg = true;
        }
        verts[id].seg[1] = segId - 1;
      } else {
        inSeg = false;
      }
    }
  }

  segId = 0;
  for (int diff = -(n - 1); diff <= n - 1; ++diff) {
    int r = diff >= 0 ? diff : 0;
    int c = diff >= 0 ? 0 : -diff;
    bool inSeg = false;
    while (r < n && c < n) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        if (!inSeg) {
          ++segId;
          inSeg = true;
        }
        verts[id].seg[2] = segId - 1;
      } else {
        inSeg = false;
      }
      ++r;
      ++c;
    }
  }

  segId = 0;
  for (int sum = 0; sum <= 2 * (n - 1); ++sum) {
    int r = sum < n ? 0 : sum - (n - 1);
    int c = sum - r;
    bool inSeg = false;
    while (r < n && c >= 0) {
      const int id = cellId[r * n + c];
      if (id >= 0) {
        if (!inSeg) {
          ++segId;
          inSeg = true;
        }
        verts[id].seg[3] = segId - 1;
      } else {
        inSeg = false;
      }
      ++r;
      --c;
    }
  }

  const int V = static_cast<int>(verts.size());
  std::vector<std::vector<int>> adjList(static_cast<size_t>(V));
  for (int i = 0; i < V; ++i) {
    for (int j = i + 1; j < V; ++j) {
      if (verts[i].seg[0] == verts[j].seg[0] || verts[i].seg[1] == verts[j].seg[1] ||
          verts[i].seg[2] == verts[j].seg[2] || verts[i].seg[3] == verts[j].seg[3]) {
        adjList[i].push_back(j);
        adjList[j].push_back(i);
      }
    }
  }

  std::vector<char> vis(static_cast<size_t>(V), 0);
  Board forcedQueens;
  std::vector<std::vector<Board>> compSolutions;
  std::vector<std::vector<VertexInfo>> complexComps;
  std::vector<int> q;
  q.reserve(static_cast<size_t>(V));

  for (int start = 0; start < V; ++start) {
    if (vis[start]) continue;
    q.clear();
    q.push_back(start);
    vis[start] = 1;
    for (size_t qi = 0; qi < q.size(); ++qi) {
      const int u = q[qi];
      for (int w : adjList[u]) {
        if (!vis[w]) {
          vis[w] = 1;
          q.push_back(w);
        }
      }
    }

    const int compSize = static_cast<int>(q.size());
    if (compSize == 1) {
      forcedQueens.emplace_back(verts[q[0]].r, verts[q[0]].c);
      continue;
    }

    bool isClique = true;
    for (int u : q) {
      if (static_cast<int>(adjList[u].size()) != compSize - 1) {
        isClique = false;
        break;
      }
    }
    if (isClique) {
      std::vector<Board> cliqueBoards;
      cliqueBoards.reserve(static_cast<size_t>(compSize));
      for (int u : q) cliqueBoards.push_back({{verts[u].r, verts[u].c}});
      compSolutions.push_back(std::move(cliqueBoards));
      continue;
    }

    std::vector<VertexInfo> subVerts;
    subVerts.reserve(static_cast<size_t>(compSize));
    for (int u : q) subVerts.push_back(verts[u]);
    complexComps.push_back(std::move(subVerts));
  }

  const bool singleWholeComponent =
      forcedQueens.empty() && compSolutions.empty() && complexComps.size() == 1;
  const bool debug = snapshotsEnabled();

  for (const auto& subVerts : complexComps) {
    const int m = static_cast<int>(subVerts.size());
    std::vector<Board> sol;
    if (m <= 64) {
      sol = WalledComponentSolver<Bits64>(subVerts, debug && singleWholeComponent).solve();
    } else if (m <= 128) {
      sol = WalledComponentSolver<Bits128>(subVerts, debug && singleWholeComponent).solve();
    } else {
      sol = WalledComponentSolver<Bits192>(subVerts, debug && singleWholeComponent).solve();
    }
    if (singleWholeComponent) return sol;
    compSolutions.push_back(std::move(sol));
  }

  size_t totalBoards = 1;
  size_t totalQueens = forcedQueens.size();
  for (const auto& cs : compSolutions) {
    totalBoards *= cs.size();
    if (!cs.empty()) totalQueens += cs[0].size();
  }

  std::vector<Board> result;
  result.reserve(totalBoards);

  Board acc = forcedQueens;
  acc.reserve(totalQueens);

  auto combine = [&](auto&& self, size_t compIdx) -> void {
    if (compIdx == compSolutions.size()) {
      result.push_back(acc);
      if (debug && (result.size() <= 50 || result.size() % kSnapshotEvery == 0)) {
        snapshot(acc, "optimal board " + std::to_string(result.size()) + " (" +
                          std::to_string(acc.size()) + " queens)");
      }
      return;
    }
    const size_t baseLen = acc.size();
    for (const auto& b : compSolutions[compIdx]) {
      acc.insert(acc.end(), b.begin(), b.end());
      self(self, compIdx + 1);
      acc.resize(baseLen);
    }
  };
  combine(combine, 0);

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
