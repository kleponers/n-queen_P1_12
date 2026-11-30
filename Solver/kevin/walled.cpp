#include <algorithm>
#include <cstdint>
#include "nqueens.h"

namespace {

using SolList = std::vector<std::vector<std::pair<int, int>>>;

inline int emptyBoardCap(int n) {
  constexpr uint64_t lo = 2ULL | (10ULL << 8) | (4ULL << 16) | (40ULL << 24) | (92ULL << 32);
  constexpr uint64_t hi = 352ULL | (724ULL << 16) | (2680ULL << 32) | (14200ULL << 48);
  return n <= 8 ? int((lo >> (8 * (n - 4))) & 0xff) : int((hi >> (16 * (n - 9))) & 0xffff);
}

SolList solveNoWalls(int n) {
  SolList res;
  if (n >= 4 && n <= 12) res.reserve(emptyBoardCap(n));
  uint32_t all = (1u << n) - 1u;
  uint8_t cur[12];
  auto dfs = [&](auto& self, int r, uint32_t col, uint32_t dl, uint32_t dr) -> void {
    uint32_t av = all & ~(col | dl | dr);
    if (r == n - 2) {
      uint32_t rem2 = all ^ col, fin = rem2 & ~((dl >> 1) | (dr << 1));
      if ((rem2 & (rem2 << 1)) || !fin) return;
      if (fin != rem2) av &= rem2 ^ fin;
      while (av) {
        uint32_t b = av & -av; av ^= b;
        cur[r] = __builtin_ctz(b); cur[r + 1] = __builtin_ctz(rem2 ^ b);
        auto& a = res.emplace_back(n);
        auto& m = res.emplace_back(n);
        for (int i = 0; i < n; ++i) { a[i] = {i, cur[i]}; m[i] = {i, n - 1 - cur[i]}; }
      }
      return;
    }
    while (av) {
      uint32_t b = av & -av; av ^= b;
      cur[r] = __builtin_ctz(b);
      self(self, r + 1, col | b, (dl | b) >> 1, (dr | b) << 1);
    }
  };
  int half = n >> 1;
  for (int c0 = 0; c0 < half; ++c0) {
    uint32_t b0 = 1u << c0; cur[0] = c0;
    dfs(dfs, 1, b0, b0 >> 1, b0 << 1);
  }
  if (n & 1) {
    uint32_t b0 = 1u << half; cur[0] = half;
    for (uint32_t a1 = ((1u << half) - 1u) & ~(b0 | (b0 >> 1) | (b0 << 1)); a1; ) {
      uint32_t b1 = a1 & -a1; a1 ^= b1; cur[1] = __builtin_ctz(b1);
      dfs(dfs, 2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1);
    }
  }
  return res;
}

struct SingleWallSolver {
  int n, target = 0, plainSuffix = 0;
  bool rev = false, tr = false;
  uint16_t freeM[12], queens[12], seg[12][2];
  uint8_t segCnt[12], rowCap[13], colCap[13];
  SolList res;

  SingleWallSolver(int sz, const std::vector<std::string>& grid, bool swapAxes) : n(sz), tr(swapAxes) {
    for (int r = 0; r < n; ++r) {
      freeM[r] = 0; segCnt[r] = 0; seg[r][0] = seg[r][1] = 0;
      for (int c = 0; c < n; ++c) {
        if ((tr ? grid[c][r] : grid[r][c]) == 'W') continue;
        if (c == 0 || !(freeM[r] & (1u << (c - 1)))) ++segCnt[r];
        freeM[r] |= 1u << c;
        seg[r][segCnt[r] - 1] |= 1u << c;
      }
    }
    uint16_t full = (1u << n) - 1u;
    int pre = 0, suf = 0;
    while (pre < n && freeM[pre] == full) ++pre;
    while (suf < n && freeM[n - 1 - suf] == full) ++suf;
    rev = pre > suf;
    if (rev) {
      for (int i = 0; i < n / 2; ++i) {
        int j = n - 1 - i;
        std::swap(freeM[i], freeM[j]); std::swap(segCnt[i], segCnt[j]);
        std::swap(seg[i][0], seg[j][0]); std::swap(seg[i][1], seg[j][1]);
      }
    }
    plainSuffix = n;
    while (plainSuffix > 0 && freeM[plainSuffix - 1] == full) --plainSuffix;
    rowCap[n] = colCap[n] = 0;
    uint16_t below = 0;
    for (int r = n - 1; r >= 0; --r) {
      rowCap[r] = rowCap[r + 1] + segCnt[r];
      colCap[r] = colCap[r + 1] + __builtin_popcount(freeM[r] & ~below);
      below = freeM[r];
    }
  }

  inline void emit() {
    auto& board = res.emplace_back();
    board.reserve(target);
    if (tr) {
      uint16_t orig[12];
      for (int r = 0; r < n; ++r) orig[r] = 0;
      for (int r = 0; r < n; ++r) {
        int y = rev ? n - 1 - r : r;
        for (uint32_t b = queens[r]; b; b &= b - 1) orig[__builtin_ctz(b)] |= 1u << y;
      }
      for (int r = 0; r < n; ++r)
        for (uint32_t b = orig[r]; b; b &= b - 1) board.emplace_back(r, __builtin_ctz(b));
    } else {
      for (int r = 0; r < n; ++r) {
        int idx = rev ? n - 1 - r : r;
        for (uint32_t b = queens[idx]; b; b &= b - 1) board.emplace_back(r, __builtin_ctz(b));
      }
    }
  }

  void plainRows(int r, uint32_t cols, uint32_t dl, uint32_t dr) {
    uint32_t av = freeM[r] & ~(cols | dl | dr);
    if (r == n - 1) {
      while (av) { uint32_t b = av & -av; av ^= b; queens[r] = b; emit(); }
      return;
    }
    while (av) {
      uint32_t b = av & -av; av ^= b; queens[r] = b;
      plainRows(r + 1, cols | b, (dl | b) >> 1, (dr | b) << 1);
    }
  }

  void choose(int r, int s, uint32_t av, uint32_t placed, uint32_t cols, uint32_t dl, uint32_t dr, int skips) {
    if (s == segCnt[r]) {
      queens[r] = placed;
      dfsRow(r + 1, cols | placed, (dl | placed) >> 1, (dr | placed) << 1, skips);
      return;
    }
    for (uint32_t bits = av & seg[r][s]; bits; ) {
      uint32_t b = bits & -bits; bits ^= b;
      choose(r, s + 1, av, placed | b, cols, dl, dr, skips);
    }
    if (skips > 0) choose(r, s + 1, av, placed, cols, dl, dr, skips - 1);
  }

  void dfsRow(int r, uint32_t cols, uint32_t dl, uint32_t dr, int skips) {
    if (r == n) { if (skips == 0) emit(); return; }
    if (skips == 0 && r >= plainSuffix) { plainRows(r, cols, dl, dr); return; }
    cols &= freeM[r]; dl &= freeM[r]; dr &= freeM[r];
    if (rowCap[r] - skips > colCap[r] - __builtin_popcount(cols)) return;
    uint32_t av = freeM[r] & ~(cols | dl | dr);
    int forced = 0;
    for (int s = 0; s < segCnt[r]; ++s) if (!(av & seg[r][s])) ++forced;
    if (forced > skips) return;
    choose(r, 0, av, 0, cols, dl, dr, skips);
  }

  SolList run() {
    int hi = rowCap[0] < colCap[0] ? rowCap[0] : colCap[0];
    for (target = hi; target >= 0 && res.empty(); --target)
      dfsRow(0, 0, 0, 0, rowCap[0] - target);
    return std::move(res);
  }
};

template <int NW>
struct SwarSegSolver {
  static constexpr int kBits = NW * 64;
  int target;
  uint64_t loMask[NW], sepMask[NW], initW[NW];
  uint64_t segOfSep[kBits];
  uint8_t cellKey[kBits];
  uint64_t atk[kBits][NW];
  uint8_t chosen[72];
  SolList res;

  struct State { uint64_t w[NW]; };

  inline void emit() {
    uint8_t keys[72];
    for (int i = 0; i < target; ++i) {
      uint8_t k = cellKey[chosen[i]];
      int j = i - 1;
      while (j >= 0 && keys[j] > k) { keys[j + 1] = keys[j]; --j; }
      keys[j + 1] = k;
    }
    auto& board = res.emplace_back();
    board.reserve(target);
    for (int i = 0; i < target; ++i) board.emplace_back(keys[i] >> 4, keys[i] & 15);
  }

  void dfs(State st, int need, int depth) {
    for (;;) {
      if (need == 0) { emit(); return; }
      uint64_t am[NW];
      int alive = 0;
      for (int i = 0; i < NW; ++i) {
        am[i] = ((st.w[i] | sepMask[i]) - loMask[i]) & sepMask[i];
        alive += __builtin_popcountll(am[i]);
      }
      if (alive < need) return;

      int bestW = 0, bestPop = 64;
      uint64_t bestM = 0, bestSegM = 0;
      for (int i = 0; i < NW && bestPop > 1; ++i) {
        int base = i << 6;
        for (uint64_t t = am[i]; t; ) {
          uint64_t sb = t & -t; t ^= sb;
          uint64_t sm = segOfSep[base | __builtin_ctzll(sb)];
          uint64_t m = st.w[i] & sm;
          int p = __builtin_popcountll(m);
          if (p < bestPop) {
            bestPop = p; bestW = i; bestM = m; bestSegM = sm;
            if (p == 1) break;
          }
        }
      }

      if (bestPop == 1 && alive == need) {
        int pid = (bestW << 6) | __builtin_ctzll(bestM);
        chosen[depth++] = static_cast<uint8_t>(pid);
        for (int i = 0; i < NW; ++i) st.w[i] &= ~atk[pid][i];
        --need;
        continue;
      }

      int base = bestW << 6;
      while (bestM) {
        uint64_t b = bestM & -bestM; bestM ^= b;
        int pid = base | __builtin_ctzll(b);
        chosen[depth] = static_cast<uint8_t>(pid);
        State ns = st;
        for (int i = 0; i < NW; ++i) ns.w[i] &= ~atk[pid][i];
        dfs(ns, need - 1, depth + 1);
      }
      if (alive > need) {
        st.w[bestW] &= ~bestSegM;
        continue;
      }
      return;
    }
  }
};

struct LayoutInfo {
  int n, hCnt = 0, vCnt = 0, numP = 0, numS = 0, nw = 0, hi = 0;
  bool useCol;
  int16_t cellPid[144];
  uint8_t segWord[72], segLo[72], segLen[72];

  LayoutInfo(int sz, const std::vector<std::string>& grid) : n(sz) {
    int8_t hId[144], vId[144];
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c) {
        int idx = r * n + c;
        if (grid[r][c] == 'W') { hId[idx] = vId[idx] = -1; continue; }
        hId[idx] = (c == 0 || grid[r][c - 1] == 'W') ? static_cast<int8_t>(hCnt++) : hId[idx - 1];
        vId[idx] = (r == 0 || grid[r - 1][c] == 'W') ? static_cast<int8_t>(vCnt++) : vId[idx - n];
      }
    useCol = vCnt < hCnt;
    numP = useCol ? vCnt : hCnt;
    numS = useCol ? hCnt : vCnt;
    uint8_t pSec[72][12], pCells[72][12];
    for (int s = 0; s < numP; ++s) segLen[s] = 0;
    for (int r = 0; r < n; ++r)
      for (int c = 0; c < n; ++c) {
        int idx = r * n + c;
        if (hId[idx] < 0) { cellPid[idx] = -1; continue; }
        int ps = useCol ? vId[idx] : hId[idx];
        int ss = useCol ? hId[idx] : vId[idx];
        pSec[ps][segLen[ps]] = static_cast<uint8_t>(ss);
        pCells[ps][segLen[ps]++] = static_cast<uint8_t>(idx);
      }
    int curW = 0, curB = 0;
    for (int s = 0; s < numP; ++s) {
      int len = segLen[s];
      if (curB + len + 1 > 64) { ++curW; curB = 0; }
      segWord[s] = static_cast<uint8_t>(curW);
      segLo[s] = static_cast<uint8_t>(curB);
      for (int i = 0; i < len; ++i) cellPid[pCells[s][i]] = static_cast<int16_t>((curW << 6) | (curB++));
      ++curB;  // 1-bit separator for SWAR alive count
    }
    nw = curW + 1;
    int8_t matchS[72]; uint8_t vis[72];
    for (int i = 0; i < numS; ++i) { matchS[i] = -1; vis[i] = 0; }
    uint8_t stamp = 0;
    auto aug = [&](auto& self, int p) -> bool {
      for (int i = 0; i < segLen[p]; ++i) {
        int s = pSec[p][i];
        if (vis[s] == stamp) continue;
        vis[s] = stamp;
        if (matchS[s] < 0 || self(self, matchS[s])) { matchS[s] = static_cast<int8_t>(p); return true; }
      }
      return false;
    };
    for (int p = 0; p < numP; ++p) { ++stamp; if (aug(aug, p)) ++hi; }
  }
};

template <int NW>
SolList runPacked(const LayoutInfo& L, const std::vector<std::string>& grid) {
  SwarSegSolver<NW> s;
  for (int i = 0; i < NW; ++i) s.loMask[i] = s.sepMask[i] = s.initW[i] = 0;
  for (int p = 0; p < L.numP; ++p) {
    int w = L.segWord[p], lo = L.segLo[p], len = L.segLen[p];
    uint64_t sm = ((1ULL << len) - 1ULL) << lo;
    s.loMask[w] |= 1ULL << lo;
    s.sepMask[w] |= 1ULL << (lo + len);
    s.initW[w] |= sm;
    s.segOfSep[(w << 6) | (lo + len)] = sm;
  }
  static constexpr int dr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
  static constexpr int dc[8] = {-1, 0, 1, -1, 1, -1, 0, 1};
  const int n = L.n;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c) {
      int pid = L.cellPid[r * n + c];
      if (pid < 0) continue;
      s.cellKey[pid] = static_cast<uint8_t>((r << 4) | c);
      for (int i = 0; i < NW; ++i) s.atk[pid][i] = 0;
      s.atk[pid][pid >> 6] |= 1ULL << (pid & 63);
      for (int d = 0; d < 8; ++d) {
        for (int nr = r + dr[d], nc = c + dc[d]; nr >= 0 && nr < n && nc >= 0 && nc < n; nr += dr[d], nc += dc[d]) {
          if (grid[nr][nc] == 'W') break;
          int np = L.cellPid[nr * n + nc];
          s.atk[pid][np >> 6] |= 1ULL << (np & 63);
        }
      }
    }
  typename SwarSegSolver<NW>::State st;
  for (int i = 0; i < NW; ++i) st.w[i] = s.initW[i];
  for (s.target = L.hi; s.target >= 1 && s.res.empty(); --s.target) s.dfs(st, s.target, 0);
  return std::move(s.res);
}
}  // namespace

SolList solveWalled(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || static_cast<int>(grid.size()) < n) return {};
  int rowSegs = 0, colSegs = 0, walls = 0;
  for (int r = 0; r < n; ++r)
    for (int c = 0; c < n; ++c) {
      if (grid[r][c] == 'W') { ++walls; continue; }
      if (c == 0 || grid[r][c - 1] == 'W') ++rowSegs;
      if (r == 0 || grid[r - 1][c] == 'W') ++colSegs;
    }
  if (walls == n * n) return {{}};
  if (walls == 0 && n >= 4) return solveNoWalls(n);
  if (walls == 1 && n >= 4) return SingleWallSolver(n, grid, colSegs < rowSegs).run();
  LayoutInfo L(n, grid);
  if (L.nw == 1) return runPacked<1>(L, grid);
  if (L.nw == 2) return runPacked<2>(L, grid);
  return runPacked<3>(L, grid);
}
