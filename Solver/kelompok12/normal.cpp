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
Results solveSmall() {
  static constexpr int M = N - 1, H = N / 2;
  static constexpr Mask kFull = (1u << N) - 1u;
  static constexpr size_t kCap = N == 4 ? 2 : N == 5 ? 10 : N == 6 ? 4 : N == 7 ? 40 : N == 8 ? 92 : 352;
  Results res; res.reserve(kCap);
  int cur[N], mir[N];
  auto dfs = [&](auto& self, int r, Mask col, Mask dl, Mask dr) -> void {
    if (r == N) {
      for (int i = 0; i < N; ++i) mir[i] = M - cur[i];
      res.emplace_back(cur, cur + N);
      res.emplace_back(mir, mir + N);
      return;
    }
    for (Mask av = kFull & ~(col | dl | dr); av; ) {
      Mask q = av & -av; av ^= q;
      cur[r] = __builtin_ctz(q);
      self(self, r + 1, col | q, (dl | q) >> 1, (dr | q) << 1);
    }
  };
  for (int c0 = 0; c0 < H; ++c0) { Mask b0 = 1u << c0; cur[0] = c0; dfs(dfs, 1, b0, b0 >> 1, b0 << 1); }
  if constexpr (N & 1) {
    Mask b0 = 1u << H; cur[0] = H;
    for (int c1 = 0; c1 < H - 1; ++c1) {
      Mask b1 = 1u << c1; cur[1] = c1;
      dfs(dfs, 2, b0 | b1, ((b0 >> 1) | b1) >> 1, ((b0 << 1) | b1) << 1);
    }
  }
  return res;
}

template <int N>
struct StripMitm {
  static constexpr int M = N - 1, H = N / 2, B = N - H;
  static constexpr Mask kBoard = (1u << N) - 1u;
  static constexpr Mask kCross = (1u << (2 * M)) - 1u;
  static constexpr int kB0 = (N == 12) ? 6 : 5, kB1 = kB0;
  static constexpr int kB2 = (N == 10) ? 4 : 5, kB3 = kB2;
  static constexpr size_t kCap = (N == 10) ? 724 : (N == 11 ? 2680 : 14200);

  struct Strip { Word lo, hi[1 + B / 2 - H / 2]; };
  struct Group { Strip it[6]; uint8_t sz; };
  template <int Ht> struct Half {
    static constexpr int Cap = (Ht == 5) ? 120 : 720;
    Mask diag[Cap], path[Cap];
    int sz;
  };

  uint8_t gIdx[1u << N];
  Group grp[1 + (N == 12 ? 0 : N * (N - 1) / 2) + N * (N - 1) * (N - 2) / 6];
  Half<H> top;
  Half<B> bot;
  Word pl[32], t0[1u << kB0], t1[1u << kB1], t2[1u << kB2], t3[1u << kB3], orb[4096];

  void prepStrips() {
    int gc = 0;
    Word ray[N];
    for (int c = 0; c < N; ++c) ray[c] = (1ULL << (2 * c)) | (2ULL << (2 * (M - c)));
    auto add = [](Group& g, Word atk, Mask cols) {
      auto& s = g.it[g.sz++];
      Word p = Word(cols) << 36;
      s.lo = atk | p;
      for (int i = 0; i <= B / 2 - H / 2; ++i) {
        int off = N / 4 + i;
        s.hi[i] = (atk << (2 * off)) | (p << (4 * off));
      }
    };
    for (int a = 0; a < N; ++a)
      for (int b = a + 1; b < N; ++b) {
        Mask ab = (1u << a) | (1u << b);
        if constexpr (N != 12) {
          gIdx[ab] = static_cast<uint8_t>(++gc);
          grp[gc].sz = 0;
          if (b - a > 1) {
            add(grp[gc], ray[a] | (ray[b] << 2), a | (b << 4));
            add(grp[gc], ray[b] | (ray[a] << 2), b | (a << 4));
          }
        }
        for (int c = b + 1; c < N; ++c) {
          gIdx[ab | (1u << c)] = static_cast<uint8_t>(++gc);
          auto& g = grp[gc]; g.sz = 0;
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
              Word wu = ug.it[u].lo, wl = lg.it[l].hi[hiIdx];
              int k = out.sz;
              bool ok = (wu & wl) == 0;
              Word jo = wu | wl;
              out.diag[k] = Mask(jo >> (2 * sh)) & kCross;
              out.path[k] = static_cast<Mask>(jo >> 36);
              if constexpr (Ht % 2 == 0) {
                Word rv = lg.it[l ^ 1].lo | ug.it[u ^ 1].hi[hiIdx];
                out.diag[k + 1] = Mask(rv >> (2 * sh)) & kCross;
                out.path[k + 1] = static_cast<Mask>(rv >> 36);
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
    for (int b = 0; b < Bits; ++b) {
      Word p = src[b];
      int sp = 1 << b;
      for (int m = 0; m < sp; ++m) tab[sp + m] = tab[m] | p;
    }
  }

  void indexTop(int st, int len) {
    for (int i = 0; i < 32; ++i) pl[i] = 0;
    int lim = len < 32 ? len : 32;
    for (int i = 0; i < lim; ++i) pl[i] = top.diag[st + i];
    for (int i = 32; i < len; ++i) pl[i - 32] |= Word(top.diag[st + i]) << 32;
    auto sw = [&](int w, Word m) {
      for (int b = 0; b < 32; b += 2 * w)
        for (int k = b; k < b + w; ++k) {
          Word x = ((pl[k] >> w) ^ pl[k + w]) & m;
          pl[k] ^= x << w; pl[k + w] ^= x;
        }
    };
    sw(1, 0x5555555555555555ULL); sw(2, 0x3333333333333333ULL);
    sw(4, 0x0f0f0f0f0f0f0f0fULL); sw(8, 0x00ff00ff00ff00ffULL);
    sw(16, 0x0000ffff0000ffffULL);
    fillTab<kB0>(t0, pl); fillTab<kB1>(t1, pl + kB0);
    fillTab<kB2>(t2, pl + kB0 + kB1); fillTab<kB3>(t3, pl + kB0 + kB1 + kB2);
  }

  Results run() {
    prepStrips();
    int oc = 0;
    auto nextSet = [](Mask s) -> Mask { Mask b = s & -s, c = s + b; return c | (((c ^ s) >> 2) >> __builtin_ctz(b)); };
    for (Mask a = (1u << H) - 1u; a < kBoard; a = nextSet(a)) {
      Mask b = kBoard ^ a, m = revBits(a, N);
      if (m < a) continue;
      Mask imgs = (a == m ? 1u : 3u);
      if constexpr (N % 2 == 0) {
        if (b < a || (kBoard ^ m) < a) continue;
        if (b != m) imgs |= (a == m ? 4u : 12u);
      }
      Mask cImg[N]{};
      if constexpr (N % 2 != 0) {
        bool any = false;
        for (Mask cc = b; cc; cc &= cc - 1u) {
          Mask q = cc & -cc, lo = b ^ q, rlo = revBits(lo, N);
          int c = __builtin_ctz(q), rc = M - c;
          Mask k = (a << 4) | c;
          if (k <= ((m << 4) | rc) && a < lo && k <= ((rlo << 4) | rc)) {
            cImg[c] = (c != rc) ? 15u : ((a == m ? 1u : 3u) | (lo == m ? 0u : (a == m ? 4u : 12u)));
            any = true;
          }
        }
        if (!any) continue;
      }
      buildHalf<H>(a, top, H);
      if (!top.sz) continue;
      buildHalf<B>(b, bot, 0);
      if (!bot.sz) continue;
      for (int st = 0; st < top.sz; st += 64) {
        int len = top.sz - st < 64 ? top.sz - st : 64;
        Word vld = ~0ULL >> (64 - len);
        bool direct = (len <= 10 || bot.sz <= 6);
        if (!direct) indexTop(st, len);
        for (int j = 0; j < bot.sz; ++j) {
          Mask im = (N % 2 != 0) ? cImg[bot.path[j] & 15u] : imgs;
          if (!im) continue;
          Word pre = (Word(bot.path[j]) << (4 * H)) | (Word(im) << (4 * N));
          Mask ry = bot.diag[j];
          if (direct) {
            for (int i = st; i < st + len; ++i)
              if (!(top.diag[i] & ry)) orb[oc++] = pre | top.path[i];
          } else {
            Word ok = vld & ~(t0[ry & ((1u << kB0) - 1u)] | t1[(ry >> kB0) & ((1u << kB1) - 1u)] |
                              t2[(ry >> (kB0 + kB1)) & ((1u << kB2) - 1u)] | t3[ry >> (kB0 + kB1 + kB2)]);
            while (ok) {
              int idx = __builtin_ctzll(ok); ok &= ok - 1ULL;
              orb[oc++] = pre | top.path[st + idx];
            }
          }
        }
      }
    }
    Results res; res.reserve(kCap);
    int b0[N], b1[N], b2[N], b3[N];
    for (int i = 0; i < oc; ++i) {
      Word p = orb[i];
      Mask im = static_cast<Mask>(p >> (4 * N));
      for (int r = 0; r < N; ++r) {
        int c = int(p & 15u); p >>= 4;
        b0[r] = c; b1[r] = M - c; b2[M - r] = c; b3[M - r] = M - c;
      }
      if (im & 1u) res.emplace_back(b0, b0 + N);
      if (im & 2u) res.emplace_back(b1, b1 + N);
      if (im & 4u) res.emplace_back(b2, b2 + N);
      if (im & 8u) res.emplace_back(b3, b3 + N);
    }
    return res;
  }
};
}

Results solveNQueens(int n) {
  switch (n) {
    case 1: return {{0}};
    case 4: return solveSmall<4>();  case 5: return solveSmall<5>();
    case 6: return solveSmall<6>();  case 7: return solveSmall<7>();
    case 8: return solveSmall<8>();  case 9: return solveSmall<9>();
    case 10: return StripMitm<10>().run();
    case 11: return StripMitm<11>().run();
    case 12: return StripMitm<12>().run();
    default: return {};
  }
}
