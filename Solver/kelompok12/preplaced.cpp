#include <algorithm>
#include <cstdint>
#include <string>
#include <utility>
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

class PreplacedSolver {
 public:
  PreplacedSolver(int n, const std::vector<std::pair<int, int>>& preplaced)
      : n_(n), m_(n - 1), full_(n > 0 ? ((1u << n) - 1u) : 0u), preplaced_(preplaced) {}

  std::vector<std::vector<int>> solve() {
    if (n_ <= 0 || n_ > kMaxN) return {};
    if (preplaced_.empty()) return solveNormalD4();

    for (int r = 0; r < n_; ++r) cur_[r] = -1;

    uint32_t colMask = 0;
    uint32_t d1Mask = 0;
    uint32_t d2Mask = 0;
    int uniqPre = 0;
    int pr0 = 0, pc0 = 0;

    for (const auto& q : preplaced_) {
      const int r = q.first;
      const int c = q.second;
      if (r < 0 || r >= n_ || c < 0 || c >= n_) return {};
      if (cur_[r] != -1) {
        if (cur_[r] != c) return {};
        continue;
      }
      const uint32_t bit = 1u << c;
      const uint32_t b1 = bit << (m_ - r);
      const uint32_t b2 = bit << r;
      if ((colMask & bit) || (d1Mask & b1) || (d2Mask & b2)) return {};
      cur_[r] = c;
      colMask |= bit;
      d1Mask |= b1;
      d2Mask |= b2;
      pr0 = r;
      pc0 = c;
      ++uniqPre;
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
    const bool debug = snapshotsEnabled();

    // Adaptif: P == 1 memakai gap-shift bitmask 4 arah; P >= 2 memakai MRV + propagasi kolom tunggal.
    if (uniqPre == 1 && rem >= 3 && !debug) {
      runGapShiftSingle(pr0, pc0);
      return materializeSolutions();
    }

    if (debug) {
      dfsMrv<true>(rem, colMask, d1Mask, d2Mask);
    } else {
      dfsMrv<false>(rem, colMask, d1Mask, d2Mask);
    }
    return materializeSolutions();
  }

 private:
  int n_;
  int m_;
  uint32_t full_;
  const std::vector<std::pair<int, int>>& preplaced_;

  int cur_[kMaxN];
  int remRows_[kMaxN];
  uint32_t shiftAllowed_[kMaxN];
  int shiftLine_[kMaxN];
  int splitStep_ = -1;
  int freeCount_ = 0;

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
  std::vector<Fundamental> spillFund_;

  void spillToVector() {
    const size_t n = static_cast<size_t>(n_);
    spilledSols_.reserve(solCount_ + 64);
    for (size_t i = 0; i < solCount_; ++i) {
      const uint8_t* src = g_solBuf + i * n;
      spilledSols_.emplace_back(src, src + n);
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

  template <bool RowMode>
  void dfsGapShift(int step, uint32_t used, uint32_t d1, uint32_t d2) {
    uint32_t avail = shiftAllowed_[step] & ~(used | d1 | d2);
    if (!avail) return;
    const int line = shiftLine_[step];

    if (step == freeCount_ - 2) {
      const int g = (step == splitStep_) ? 2 : 1;
      const int lastLine = shiftLine_[step + 1];
      const uint32_t lastBase = shiftAllowed_[step + 1] & ~(used | (d1 << g) | (d2 >> g));
      if (!lastBase) return;
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const uint32_t last = lastBase & ~(b | (b << g) | (b >> g));
        if (last) {
          const int v0 = __builtin_ctz(b);
          const int v1 = __builtin_ctz(last);
          if constexpr (RowMode) {
            cur_[line] = v0;
            cur_[lastLine] = v1;
          } else {
            cur_[v0] = line;
            cur_[v1] = lastLine;
          }
          recordSolution<false>();
        }
      }
      return;
    }

    if (step == splitStep_) {
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const int v = __builtin_ctz(b);
        if constexpr (RowMode) cur_[line] = v;
        else cur_[v] = line;
        dfsGapShift<RowMode>(step + 1, used | b, (d1 | b) << 2, (d2 | b) >> 2);
      }
    } else {
      while (avail) {
        const uint32_t b = avail & -avail;
        avail ^= b;
        const int v = __builtin_ctz(b);
        if constexpr (RowMode) cur_[line] = v;
        else cur_[v] = line;
        dfsGapShift<RowMode>(step + 1, used | b, (d1 | b) << 1, (d2 | b) >> 1);
      }
    }
  }

  void runGapShiftSingle(int pr, int pc) {
    const int dRow = std::min(pr, m_ - pr);
    const int dCol = std::min(pc, m_ - pc);
    freeCount_ = n_ - 1;
    splitStep_ = -1;

    if (dRow <= dCol) {
      const bool rev = (pr > m_ - pr);
      int idx = 0;
      for (int k = 0; k < n_; ++k) {
        const int r = rev ? (m_ - k) : k;
        if (r == pr) {
          splitStep_ = idx - 1;
          continue;
        }
        const int dist = r > pr ? (r - pr) : (pr - r);
        uint32_t ban = 1u << pc;
        if (pc + dist < n_) ban |= (1u << (pc + dist));
        if (pc - dist >= 0) ban |= (1u << (pc - dist));
        const uint32_t allow = full_ & ~ban;
        if (!allow) return;
        shiftLine_[idx] = r;
        shiftAllowed_[idx] = allow;
        ++idx;
      }
      dfsGapShift<true>(0, 0u, 0u, 0u);
    } else {
      const bool rev = (pc > m_ - pc);
      int idx = 0;
      for (int k = 0; k < n_; ++k) {
        const int c = rev ? (m_ - k) : k;
        if (c == pc) {
          splitStep_ = idx - 1;
          continue;
        }
        const int dist = c > pc ? (c - pc) : (pc - c);
        uint32_t ban = 1u << pr;
        if (pr + dist < n_) ban |= (1u << (pr + dist));
        if (pr - dist >= 0) ban |= (1u << (pr - dist));
        const uint32_t allow = full_ & ~ban;
        if (!allow) return;
        shiftLine_[idx] = c;
        shiftAllowed_[idx] = allow;
        ++idx;
      }
      dfsGapShift<false>(0, 0u, 0u, 0u);
    }
  }

  template <bool Debug>
  void dfsMrv(int rem, uint32_t colMask, uint32_t d1Mask, uint32_t d2Mask) {
    if (rem == 1) {
      const int r = remRows_[0];
      const uint32_t avail = full_ & ~(colMask | (d1Mask >> (m_ - r)) | (d2Mask >> r));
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
      const int d1s0 = m_ - r0;
      const int d1s1 = m_ - r1;
      uint32_t a0 = full_ & ~(colMask | (d1Mask >> d1s0) | (d2Mask >> r0));
      if (!a0) return;
      const uint32_t a1Base = full_ & ~(colMask | (d1Mask >> d1s1) | (d2Mask >> r1));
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

    uint32_t rowAvail[kMaxN];
    int bestIdx = 0;
    int bestCnt = 33;
    uint32_t once = 0;
    uint32_t twice = 0;

    for (int i = 0; i < rem; ++i) {
      const int r = remRows_[i];
      const uint32_t a = full_ & ~(colMask | (d1Mask >> (m_ - r)) | (d2Mask >> r));
      if (!a) {
        if constexpr (Debug) {
          recordDeadEnd("pruned: row " + std::to_string(r) + " has 0 legal columns");
        }
        return;
      }
      rowAvail[i] = a;
      const int cnt = __builtin_popcount(a);
      if (cnt < bestCnt) {
        bestCnt = cnt;
        bestIdx = i;
        if (cnt == 1) {
          const int c = __builtin_ctz(a);
          cur_[r] = c;
          remRows_[i] = remRows_[rem - 1];
          dfsMrv<Debug>(rem - 1, colMask | a, d1Mask | (a << (m_ - r)), d2Mask | (a << r));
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
        recordDeadEnd("pruned: an unassigned column has no reachable row");
      }
      return;
    }

    const uint32_t uniqueCols = once & ~twice;
    if (uniqueCols) {
      const uint32_t colBit = uniqueCols & -uniqueCols;
      int idx = 0;
      while (!(rowAvail[idx] & colBit)) ++idx;
      const int r = remRows_[idx];
      cur_[r] = __builtin_ctz(colBit);
      remRows_[idx] = remRows_[rem - 1];
      dfsMrv<Debug>(rem - 1, colMask | colBit, d1Mask | (colBit << (m_ - r)),
                    d2Mask | (colBit << r));
      if constexpr (Debug) cur_[r] = -1;
      remRows_[idx] = r;
      return;
    }

    const int r = remRows_[bestIdx];
    const int d1Shift = m_ - r;
    uint32_t avail = rowAvail[bestIdx];
    remRows_[bestIdx] = remRows_[rem - 1];
    while (avail) {
      const uint32_t bit = avail & -avail;
      avail ^= bit;
      cur_[r] = __builtin_ctz(bit);
      dfsMrv<Debug>(rem - 1, colMask | bit, d1Mask | (bit << d1Shift), d2Mask | (bit << r));
    }
    if constexpr (Debug) cur_[r] = -1;
    remRows_[bestIdx] = r;
  }

  inline void storeDecoded(uint8_t mask, int orbitSize) {
    Fundamental* dst = nullptr;
    if (__builtin_expect(fundCount_ < kFundCap, 1)) {
      dst = &g_fundBuf[fundCount_++];
    } else {
      spillFund_.emplace_back();
      dst = &spillFund_.back();
    }
    for (int r = 0; r < n_; ++r) dst->cols[r] = static_cast<uint8_t>(__builtin_ctz(rowBit_[r]));
    dst->mask = mask;
    totalSols_ += static_cast<size_t>(orbitSize);
  }

  inline void storeCols(const uint8_t* cols, uint8_t mask, int orbitSize) {
    Fundamental* dst = nullptr;
    if (__builtin_expect(fundCount_ < kFundCap, 1)) {
      dst = &g_fundBuf[fundCount_++];
    } else {
      spillFund_.emplace_back();
      dst = &spillFund_.back();
    }
    for (int r = 0; r < n_; ++r) dst->cols[r] = cols[r];
    dst->mask = mask;
    totalSols_ += static_cast<size_t>(orbitSize);
  }

  __attribute__((noinline)) void onCornerLeaf() {
    const int c1 = keyCol_;
    if (rowBit_[c1] != 2u) {
      storeDecoded(0xFFu, 8);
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
    storeCols(cols, cmp == 0 ? 0x69u : 0xFFu, cmp == 0 ? 4 : 8);
  }

  __attribute__((noinline)) void onInteriorLeaf() {
    const int c0 = keyCol_;
    const uint32_t tieBot = (1u << c0) | (1u << (m_ - c0));
    if (((rowBit_[m_] & tieBot) | ((rowBit_[c0] | rowBit_[m_ - c0]) & sideBits_)) == 0u) {
      storeDecoded(0xFFu, 8);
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
    storeCols(imgs[0], mask, orbitSize);
  }

  void dfsCorner(int row, uint32_t col, uint32_t d1, uint32_t d2) {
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
          onCornerLeaf();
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
          onCornerLeaf();
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      rowBit_[row] = b;
      dfsCorner(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1);
    }
  }

  void dfsInterior(int row, uint32_t col, uint32_t d1, uint32_t d2) {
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
          onInteriorLeaf();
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
          onInteriorLeaf();
        }
      }
      return;
    }
    while (avail) {
      const uint32_t b = avail & -avail;
      avail ^= b;
      rowBit_[row] = b;
      dfsInterior(row + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1);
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

    // Jalur cepat P == 0: simetri dihedral D4 (8x) + batas kolom tepi ke static buffer.
    endRow_ = n_ - 2;
    sideBits_ = 1u | (1u << m_);
    fundCount_ = 0;
    totalSols_ = 0;
    spillFund_.clear();

    rowBit_[0] = 1u;
    lastMask_ = full_;
    for (int c1 = 2; c1 < n_; ++c1) {
      keyCol_ = c1;
      rowBit_[1] = 1u << c1;
      for (int r = 2; r < n_; ++r) rowMask_[r] = (r < c1) ? (full_ & ~2u) : full_;
      const uint32_t b0 = 1u;
      const uint32_t b1 = 1u << c1;
      dfsCorner(2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1);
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
      dfsInterior(1, b0, b0 << 1, b0 >> 1);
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
    for (const auto& f : spillFund_) emit(f);
    return out;
  }
};

}

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  return PreplacedSolver(n, preplaced).solve();
}
