#include <cstdint>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

constexpr size_t kKnown[15] = {
    0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200, 73712, 365596};

struct PreplacedSolver {
  int n;
  uint32_t all;
  int cur[32]{}, mir[32]{}, rem[32]{};
  std::vector<std::vector<int>> res;

  explicit PreplacedSolver(int sz) : n(sz), all((1u << sz) - 1u) {}

  inline uint32_t getAvail(int r, uint32_t fc, uint64_t d1, uint64_t d2) const {
    return fc & ~static_cast<uint32_t>(d1 >> (n - 1 - r)) & ~static_cast<uint32_t>(d2 >> r);
  }

  inline void emitMirror() {
    res.emplace_back(cur, cur + n);
    for (int r = 0; r < n; ++r) mir[r] = n - 1 - cur[r];
    res.emplace_back(mir, mir + n);
  }

  void dfsEmpty(int row, uint32_t cols, uint32_t dl, uint32_t dr) {
    uint32_t avail = all & ~(cols | dl | dr);
    if (!avail) return;
    int next = row + 1;
    if (next == n - 1) {
      while (avail) {
        uint32_t b = avail & -avail; avail ^= b;
        uint32_t last = all & ~((cols | b) | ((dl | b) >> 1) | ((dr | b) << 1));
        if (last) { cur[row] = __builtin_ctz(b); cur[next] = __builtin_ctz(last); emitMirror(); }
      }
      return;
    }
    while (avail) {
      uint32_t b = avail & -avail; avail ^= b;
      cur[row] = __builtin_ctz(b);
      dfsEmpty(next, cols | b, (dl | b) >> 1, (dr | b) << 1);
    }
  }

  void solveEmpty() {
    if (n == 1) { res.push_back({0}); return; }
    if (n == 2 || n == 3) return;
    if (n <= 14) res.reserve(kKnown[n]);
    int half = n >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      uint32_t b0 = 1u << c0; cur[0] = c0;
      dfsEmpty(1, b0, b0 >> 1, b0 << 1);
    }
    if (n & 1) {
      uint32_t b0 = 1u << half; cur[0] = half;
      uint32_t a1 = ((1u << half) - 1u) & ~(b0 | (b0 >> 1) | (b0 << 1));
      while (a1) {
        uint32_t b1 = a1 & -a1; a1 ^= b1; cur[1] = __builtin_ctz(b1);
        dfsEmpty(2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1);
      }
    }
  }

  void dfsMRV(int k, uint32_t fc, uint64_t d1, uint64_t d2) {
    if (k == 1) {
      int r = rem[0];
      uint32_t a = getAvail(r, fc, d1, d2);
      if (a) { cur[r] = __builtin_ctz(a); res.emplace_back(cur, cur + n); }
      return;
    }
    if (k == 2) {
      int r0 = rem[0], r1 = rem[1];
      uint32_t a0 = getAvail(r0, fc, d1, d2), a1 = getAvail(r1, fc, d1, d2);
      if (!a0 || !a1) return;
      while (a0) {
        uint32_t b = a0 & -a0; a0 ^= b;
        int c0 = __builtin_ctz(b), c1 = __builtin_ctz(fc ^ b);
        if ((a1 & (fc ^ b)) && (c0 - r0 != c1 - r1) && (c0 + r0 != c1 + r1)) {
          cur[r0] = c0; cur[r1] = c1; res.emplace_back(cur, cur + n);
        }
      }
      return;
    }
    int bestIdx = -1, bestCnt = 64;
    uint32_t bestMask = 0, seen = 0, multi = 0;
    for (int i = 0; i < k; ++i) {
      uint32_t a = getAvail(rem[i], fc, d1, d2);
      if (!a) return;
      multi |= (seen & a); seen |= a;
      int cnt = __builtin_popcount(a);
      if (cnt < bestCnt) { bestCnt = cnt; bestIdx = i; bestMask = a; }
    }
    if (seen != fc) return;
    if (bestCnt > 1) {
      uint32_t forced = fc & ~multi;
      if (forced) {
        uint32_t cb = forced & -forced;
        for (int i = 0; i < k; ++i)
          if (getAvail(rem[i], fc, d1, d2) & cb) { bestIdx = i; bestMask = cb; break; }
      }
    }
    int r = rem[bestIdx];
    rem[bestIdx] = rem[k - 1];
    while (bestMask) {
      uint32_t b = bestMask & -bestMask; bestMask ^= b;
      int c = __builtin_ctz(b); cur[r] = c;
      dfsMRV(k - 1, fc ^ b, d1 | (1ULL << (c + n - 1 - r)), d2 | (1ULL << (c + r)));
    }
    rem[bestIdx] = r;
  }
};

}  // namespace

std::vector<std::vector<int>> solvePreplaced(
    int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n <= 0) return {};
  PreplacedSolver solver(n);
  if (preplaced.empty()) { solver.solveEmpty(); return std::move(solver.res); }
  uint32_t usedR = 0, usedC = 0;
  uint64_t d1 = 0, d2 = 0;
  for (const auto& q : preplaced) {
    int r = q.first, c = q.second;
    if (r < 0 || r >= n || c < 0 || c >= n) return {};
    uint32_t rb = 1u << r, cb = 1u << c;
    uint64_t b1 = 1ULL << (c + n - 1 - r), b2 = 1ULL << (c + r);
    if ((usedR & rb) || (usedC & cb) || (d1 & b1) || (d2 & b2)) return {};
    usedR |= rb; usedC |= cb; d1 |= b1; d2 |= b2; solver.cur[r] = c;
  }
  int k = 0;
  for (int r = 0; r < n; ++r) if (!(usedR & (1u << r))) solver.rem[k++] = r;
  if (k == 0) return {std::vector<int>(solver.cur, solver.cur + n)};
  solver.dfsMRV(k, solver.all ^ usedC, d1, d2);
  return std::move(solver.res);
}
