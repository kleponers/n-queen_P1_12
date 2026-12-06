#include <cstdint>
#include <cstdlib>
#include "nqueens.h"

namespace {

using Mask = uint32_t;
using Word = uint64_t;
using Results = std::vector<std::vector<int>>;

inline Mask revBits(Mask m, int n) {
  m = ((m & 0x5555u) << 1) | ((m >> 1) & 0x5555u);
  m = ((m & 0x3333u) << 2) | ((m >> 2) & 0x3333u);
  m = ((m & 0x0f0fu) << 4) | ((m >> 4) & 0x0f0fu);
  return (((m & 255u) << 8) | (m >> 8)) >> (16 - n);
}

template <int N>
struct Holes4WayMitm {
  static constexpr int M = N - 1, H = N / 2, B = N - H;
  static constexpr Mask kBoard = (1u << N) - 1u, kCross = (1u << (2 * M)) - 1u;
  static constexpr int kB0 = (N == 12) ? 6 : 5, kB1 = kB0, kB2 = (N == 10) ? 4 : 5, kB3 = kB2;

  struct Strip { Word lo, hi[1 + B / 2 - H / 2]; };
  struct Group { Strip it[6]; uint8_t sz; };
  template <int Ht> struct Half {
    static constexpr int Cap = (Ht == 5) ? 120 : 720;
    Mask diag[Cap], path[Cap]; uint8_t om[Cap]; int sz;
  };

  uint8_t oc[N][N], gIdx[1u << N];
  Group grp[1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6];
  Half<H> top; Half<B> bot;
  Word pl[32], t0[1u << kB0], t1[1u << kB1], t2[1u << kB2], t3[1u << kB3], orb[4096];

  void prepStrips() {
    int gc = 0; Word ray[N];
    for (int c = 0; c < N; ++c) ray[c] = (1ULL << (2 * c)) | (2ULL << (2 * (M - c)));
    auto add = [](Group& g, Word atk, Mask cols) {
      auto& s = g.it[g.sz++]; Word p = Word(cols) << 36; s.lo = atk | p;
      for (int i = 0; i <= B / 2 - H / 2; ++i) s.hi[i] = (atk << (2 * (N / 4 + i))) | (p << (4 * (N / 4 + i)));
    };
    for (int a = 0; a < N; ++a)
      for (int b = a + 1; b < N; ++b) {
        Mask ab = (1u << a) | (1u << b);
        if constexpr (N != 12) {
          gIdx[ab] = uint8_t(++gc); grp[gc].sz = 0;
          if (b - a > 1) { add(grp[gc], ray[a] | (ray[b] << 2), a | (b << 4)); add(grp[gc], ray[b] | (ray[a] << 2), b | (a << 4)); }
        }
        for (int c = b + 1; c < N; ++c) {
          gIdx[ab | (1u << c)] = uint8_t(++gc); auto& g = grp[gc]; g.sz = 0;
          auto tri = [&](int l, int mid, int r) {
            if (r - l == 2 || std::abs(l - mid) == 1 || std::abs(r - mid) == 1) return;
            Word cm = ray[mid] << 2;
            add(g, ray[l] | cm | (ray[r] << 4), l | (mid << 4) | (r << 8));
            add(g, ray[r] | cm | (ray[l] << 4), r | (mid << 4) | (l << 8));
          };
          tri(a, b, c); tri(b, a, c); tri(a, c, b);
        }
      }
  }

  template <int Ht>
  void buildHalf(Mask set, Half<Ht>& out, int sh) {
    out.sz = 0;
    Mask sub = (Ht % 2 == 0) ? (set ^ (set & -set)) : set;
    for (Mask f = sub; f; f &= f - 1u)
      for (Mask s = f & (f - 1u); s; s &= s - 1u) {
        Mask a = (f & -f) | (s & -s);
        if constexpr (Ht == 6) a ^= sub;
        const auto &ug = grp[gIdx[a]], &lg = grp[gIdx[set ^ a]];
        constexpr int hiIdx = Ht / 2 - N / 4;
        for (int j = 0; j < lg.sz; j += 2)
          for (int i = 0; i < ug.sz; i += 2) {
            auto comb = [&](int u, int l) {
              Word wu = ug.it[u].lo, wl = lg.it[l].hi[hiIdx], jo = wu | wl;
              int k = out.sz; bool ok = (wu & wl) == 0;
              out.diag[k] = Mask(jo >> (2 * sh)) & kCross; out.path[k] = Mask(jo >> 36);
              if constexpr (Ht % 2 == 0) {
                Word rv = lg.it[l ^ 1].lo | ug.it[u ^ 1].hi[hiIdx];
                out.diag[k + 1] = Mask(rv >> (2 * sh)) & kCross; out.path[k + 1] = Mask(rv >> 36);
                out.sz += 2 * int(ok);
              } else out.sz += int(ok);
            };
            comb(i, j); comb(i + 1, j); comb(i, j + 1); comb(i + 1, j + 1);
          }
      }
  }

  template <int Bits>
  static inline void fillTab(Word* tab, const Word* src) {
    tab[0] = 0;
    for (int b = 0; b < Bits; ++b) for (int m = 0, sp = 1 << b; m < sp; ++m) tab[sp + m] = tab[m] | src[b];
  }

  void indexTop(int st, int len) {
    for (int i = 0; i < 32; ++i) pl[i] = 0;
    for (int i = 0; i < (len < 32 ? len : 32); ++i) pl[i] = top.diag[st + i];
    for (int i = 32; i < len; ++i) pl[i - 32] |= Word(top.diag[st + i]) << 32;
    auto sw = [&](int w, Word m) {
      for (int b = 0; b < 32; b += 2 * w)
        for (int k = b; k < b + w; ++k) { Word x = ((pl[k] >> w) ^ pl[k + w]) & m; pl[k] ^= x << w; pl[k + w] ^= x; }
    };
    sw(1, 0x5555555555555555ULL); sw(2, 0x3333333333333333ULL); sw(4, 0x0f0f0f0f0f0f0f0fULL);
    sw(8, 0x00ff00ff00ff00ffULL); sw(16, 0x0000ffff0000ffffULL);
    fillTab<kB0>(t0, pl); fillTab<kB1>(t1, pl + kB0);
    fillTab<kB2>(t2, pl + kB0 + kB1); fillTab<kB3>(t3, pl + kB0 + kB1 + kB2);
  }

  template <int R0, int Ht>
  inline uint8_t evalOm(Mask p) const {
    uint8_t m = 15u;
    for (int r = 0; r < Ht; ++r) { m &= oc[R0 + r][p & 15u]; p >>= 4; }
    return m;
  }

  Results run(const uint16_t* al) {
    for (int r = 0; r < N; ++r)
      for (int c = 0; c < N; ++c)
        oc[r][c] = uint8_t(((al[r] >> c) & 1u) | (((al[r] >> (M - c)) & 1u) << 1) |
                           (((al[M - r] >> c) & 1u) << 2) | (((al[M - r] >> (M - c)) & 1u) << 3));
    prepStrips();
    int hitCnt = 0; size_t total = 0;
    auto nextSet = [](Mask s) -> Mask { Mask b = s & -s, c = s + b; return c | (((c ^ s) >> 2) >> __builtin_ctz(b)); };
    for (Mask a = (1u << H) - 1u; a < kBoard; a = nextSet(a)) {
      Mask b = kBoard ^ a, m = revBits(a, N);
      if (m < a) continue;
      Mask imgs = (a == m ? 1u : 3u);
      if constexpr (N % 2 == 0) {
        if (b < a || (kBoard ^ m) < a) continue;
        if (b != m) imgs |= (a == m ? 4u : 12u);
      }
      Mask cImg[N]{}, uImg = imgs;
      if constexpr (N % 2 != 0) {
        uImg = 0;
        for (Mask cc = b; cc; cc &= cc - 1u) {
          Mask q = cc & -cc, lo = b ^ q, rlo = revBits(lo, N);
          int c = __builtin_ctz(q), rc = M - c; Mask k = (a << 4) | c;
          if (k <= ((m << 4) | rc) && a < lo && k <= ((rlo << 4) | rc)) {
            cImg[c] = (c != rc) ? 15u : ((a == m ? 1u : 3u) | (lo == m ? 0u : (a == m ? 4u : 12u)));
            uImg |= cImg[c];
          }
        }
        if (!uImg) continue;
      }
      buildHalf<H>(a, top, H);
      int tw = 0; uint8_t act = 0;
      for (int i = 0; i < top.sz; ++i) {
        uint8_t om = evalOm<0, H>(top.path[i]) & uint8_t(uImg);
        if (!om) continue;
        top.diag[tw] = top.diag[i]; top.path[tw] = top.path[i]; top.om[tw++] = om; act |= om;
      }
      if (!(top.sz = tw)) continue;
      buildHalf<B>(b, bot, 0);
      int bw = 0;
      for (int j = 0; j < bot.sz; ++j) {
        uint8_t om = evalOm<H, B>(bot.path[j]) & uint8_t((N % 2 != 0) ? cImg[bot.path[j] & 15u] : act) & act;
        if (!om) continue;
        bot.diag[bw] = bot.diag[j]; bot.path[bw] = bot.path[j]; bot.om[bw++] = om;
      }
      if (!(bot.sz = bw)) continue;
      for (int st = 0; st < top.sz; st += 64) {
        int len = top.sz - st < 64 ? top.sz - st : 64;
        Word vld = ~0ULL >> (64 - len);
        bool direct = (len <= 10 || bot.sz <= 6);
        if (!direct) indexTop(st, len);
        for (int j = 0; j < bot.sz; ++j) {
          uint8_t bom = bot.om[j]; Word pre = Word(bot.path[j]) << (4 * H); Mask ry = bot.diag[j];
          auto rec = [&](int ti) {
            if (Mask om = top.om[ti] & bom) { orb[hitCnt++] = pre | top.path[ti] | (Word(om) << (4 * N)); total += __builtin_popcount(om); }
          };
          if (direct) { for (int i = st; i < st + len; ++i) if (!(top.diag[i] & ry)) rec(i); }
          else {
            Word ok = vld & ~(t0[ry & ((1u << kB0) - 1u)] | t1[(ry >> kB0) & ((1u << kB1) - 1u)] |
                              t2[(ry >> (kB0 + kB1)) & ((1u << kB2) - 1u)] | t3[ry >> (kB0 + kB1 + kB2)]);
            while (ok) { int i = __builtin_ctzll(ok); ok &= ok - 1ULL; rec(st + i); }
          }
        }
      }
    }
    Results res; res.reserve(total);
    int b0[N], b1[N], b2[N], b3[N];
    for (int i = 0; i < hitCnt; ++i) {
      Word p = orb[i]; Mask im = Mask(p >> (4 * N));
      for (int r = 0; r < N; ++r) { int c = int(p & 15u); p >>= 4; b0[r] = c; b1[r] = M - c; b2[M - r] = c; b3[M - r] = M - c; }
      if (im & 1u) res.emplace_back(b0, b0 + N); if (im & 2u) res.emplace_back(b1, b1 + N);
      if (im & 4u) res.emplace_back(b2, b2 + N); if (im & 8u) res.emplace_back(b3, b3 + N);
    }
    return res;
  }
};

Results solveMRV(int n, const uint16_t* al) {
  int m = n - 1; uint8_t cur[12]; Results res;
  auto dfs = [&](auto& self, Mask rem, Mask tk, Mask d1, Mask d2) -> void {
    int bR = 0; Mask bM = 0;
    for (;;) {
      int bK = 32;
      for (Mask rr = rem; rr; ) {
        Mask rb = rr & -rr; rr ^= rb; int r = __builtin_ctz(rb);
        Mask f = al[r] & ~(tk | (d1 >> (m - r)) | (d2 >> r));
        if (!f) return;
        int k = __builtin_popcount(f);
        if (k < bK) { bK = k; bR = r; bM = f; if (k == 1) break; }
      }
      rem ^= (1u << bR);
      if (!rem) { while (bM) { Mask b = bM & -bM; bM ^= b; cur[bR] = __builtin_ctz(b); res.emplace_back(cur, cur + n); } return; }
      if (bK != 1) break;
      int c = __builtin_ctz(bM); cur[bR] = c; tk |= bM; d1 |= 1u << (c + m - bR); d2 |= 1u << (c + bR);
    }
    while (bM) { Mask b = bM & -bM; bM ^= b; int c = __builtin_ctz(b); cur[bR] = c; self(self, rem, tk | b, d1 | (1u << (c + m - bR)), d2 | (1u << (c + bR))); }
  };
  dfs(dfs, (1u << n) - 1u, 0, 0, 0);
  return res;
}
}

Results solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > 12 || static_cast<int>(grid.size()) < n) return {};
  uint16_t allow[12]; Mask full = (1u << n) - 1u, colU = 0; int holes = 0, minP = n;
  for (int r = 0; r < n; ++r) {
    if (static_cast<int>(grid[r].size()) < n) return {};
    Mask rm = 0;
    for (int c = 0; c < n; ++c) if (grid[r][c] != 'H') rm |= 1u << c; else ++holes;
    if (!rm) return {};
    allow[r] = uint16_t(rm); colU |= rm;
    int p = __builtin_popcount(rm); if (p < minP) minP = p;
  }
  if (colU != full) return {};
  if (n <= 9 || minP <= 3 || holes * 4 >= n * n) return solveMRV(n, allow);
  switch (n) {
    case 10: return Holes4WayMitm<10>().run(allow);
    case 11: return Holes4WayMitm<11>().run(allow);
    case 12: return Holes4WayMitm<12>().run(allow);
    default: return {};
  }
}
