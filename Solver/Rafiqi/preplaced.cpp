#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

constexpr size_t kBufCap = 1u << 18;
uint8_t g_buf[kBufCap];

class Mirror {
 public:
  explicit Mirror(int n) : n_(n), all_((1u << n) - 1u) {}
  std::vector<std::vector<int>> run() {
    const int half = n_ >> 1;
    for (int c0 = 0; c0 < half; ++c0) {
      const uint32_t b = 1u << c0;
      cur_[0] = c0;
      dfs(1, b, b << 1, b >> 1);
    }
    if (n_ & 1) {
      const uint32_t b = 1u << half;
      cur_[0] = half;
      const uint32_t dl = b << 1, dr = b >> 1;
      uint32_t av = ((1u << half) - 1u) & ~(b | dl | dr);
      while (av) {
        const uint32_t b1 = av & (~av + 1u);
        av ^= b1;
        cur_[1] = __builtin_ctz(b1);
        dfs(2, b | b1, (dl | b1) << 1, (dr | b1) >> 1);
      }
    }
    return build();
  }

 private:
  int n_;
  uint32_t all_;
  int cur_[32]{};
  size_t count_ = 0;
  bool spilled_ = false;
  std::vector<std::vector<int>> spill_;

  void dfs(int row, uint32_t cols, uint32_t dl, uint32_t dr) {
    uint32_t av = all_ & ~(cols | dl | dr);
    if (row == n_ - 1) {
      if (av) {
        cur_[row] = __builtin_ctz(av);
        record();
      }
      return;
    }
    while (av) {
      const uint32_t b = av & (~av + 1u);
      av ^= b;
      cur_[row] = __builtin_ctz(b);
      dfs(row + 1, cols | b, (dl | b) << 1, (dr | b) >> 1);
    }
  }
  void pushPair(const int* a) {
    spill_.emplace_back(a, a + n_);
    spill_.emplace_back(static_cast<size_t>(n_));
    int* m = spill_.back().data();
    for (int r = 0; r < n_; ++r) m[r] = n_ - 1 - a[r];
  }
  void record() {
    const size_t n = static_cast<size_t>(n_);
    if (!spilled_) {
      if ((count_ + 1) * n <= kBufCap) {
        uint8_t* d = g_buf + count_ * n;
        for (int r = 0; r < n_; ++r) d[r] = static_cast<uint8_t>(cur_[r]);
        ++count_;
        return;
      }
      int tmp[32];
      for (size_t i = 0; i < count_; ++i) {
        for (int r = 0; r < n_; ++r) tmp[r] = g_buf[i * n + r];
        pushPair(tmp);
      }
      spilled_ = true;
      count_ = 0;
    }
    pushPair(cur_);
  }
  std::vector<std::vector<int>> build() {
    if (spilled_) return std::move(spill_);
    std::vector<std::vector<int>> out;
    out.reserve(count_ * 2);
    const size_t n = static_cast<size_t>(n_);
    const bool dbg = snapshotsEnabled();
    for (size_t i = 0; i < count_; ++i) {
      const uint8_t* s = g_buf + i * n;
      out.emplace_back(s, s + n);
      out.emplace_back(n);
      int* m = out.back().data();
      for (int r = 0; r < n_; ++r) m[r] = n_ - 1 - static_cast<int>(s[r]);
      if (dbg) {
        snapshot(nq::queensOf(out[out.size() - 2]), "solution " + std::to_string(out.size() - 1));
        snapshot(nq::queensOf(out.back()), "solution " + std::to_string(out.size()) + " (mirror)");
      }
    }
    return out;
  }
};

class Restricted {
 public:
  explicit Restricted(int n) : n_(n), all_((1u << n) - 1u) {}

  std::vector<std::vector<int>> run(const std::vector<std::pair<int, int>>& pre) {
    for (int r = 0; r < n_; ++r) cur_[r] = -1;
    uint32_t col = 0;
    uint64_t d1 = 0, d2 = 0;
    for (const auto& q : pre) {
      const int r = q.first, c = q.second;
      if (r < 0 || r >= n_ || c < 0 || c >= n_) return {};
      if (cur_[r] != -1) {
        if (cur_[r] != c) return {};
        continue;
      }
      const uint32_t bit = 1u << c;
      const uint64_t b1 = static_cast<uint64_t>(bit) << (n_ - 1 - r);
      const uint64_t b2 = static_cast<uint64_t>(bit) << r;
      if ((col & bit) || (d1 & b1) || (d2 & b2)) return {};
      cur_[r] = c;
      col |= bit;
      d1 |= b1;
      d2 |= b2;
    }
    int rem = 0;
    for (int r = 0; r < n_; ++r)
      if (cur_[r] == -1) rows_[rem++] = r;
    if (rem == 0) {
      record();
    } else {
      dfs(rem, col, d1, d2);
    }
    return build();
  }

 private:
  int n_;
  uint32_t all_;
  int cur_[32]{};
  int rows_[32]{};
  size_t count_ = 0;
  bool spilled_ = false;
  std::vector<std::vector<int>> spill_;

  void record() {
    const size_t n = static_cast<size_t>(n_);
    if (snapshotsEnabled()) {
      snapshot(nq::queensOf(std::vector<int>(cur_, cur_ + n_)), "solution " + std::to_string(count_ + spill_.size() + 1));
    }
    if (!spilled_) {
      if ((count_ + 1) * n <= kBufCap) {
        uint8_t* d = g_buf + count_ * n;
        for (int r = 0; r < n_; ++r) d[r] = static_cast<uint8_t>(cur_[r]);
        ++count_;
        return;
      }
      spill_.reserve(count_ + 64);
      for (size_t i = 0; i < count_; ++i) spill_.emplace_back(g_buf + i * n, g_buf + (i + 1) * n);
      spilled_ = true;
      count_ = 0;
    }
    spill_.emplace_back(cur_, cur_ + n_);
  }

  std::vector<std::vector<int>> build() {
    if (spilled_) return std::move(spill_);
    std::vector<std::vector<int>> out;
    out.reserve(count_);
    const size_t n = static_cast<size_t>(n_);
    for (size_t i = 0; i < count_; ++i) out.emplace_back(g_buf + i * n, g_buf + (i + 1) * n);
    return out;
  }

  void dfs(int rem, uint32_t col, uint64_t d1, uint64_t d2) {
    if (rem == 1) {
      const int r = rows_[0];
      uint32_t a = all_ & ~(col | static_cast<uint32_t>(d1 >> (n_ - 1 - r)) | static_cast<uint32_t>(d2 >> r));
      while (a) {
        cur_[r] = __builtin_ctz(a);
        a &= a - 1;
        record();
      }
      return;
    }
    uint32_t av[32];
    int bi = 0, bc = 33;
    uint32_t seen1 = 0, seen2 = 0;
    for (int i = 0; i < rem; ++i) {
      const int r = rows_[i];
      const uint32_t a =
          all_ & ~(col | static_cast<uint32_t>(d1 >> (n_ - 1 - r)) | static_cast<uint32_t>(d2 >> r));
      if (!a) return;
      av[i] = a;
      seen2 |= seen1 & a;
      seen1 |= a;
      const int c = __builtin_popcount(a);
      if (c < bc) {
        bc = c;
        bi = i;
      }
    }
    if ((seen1 | col) != all_) return; 
    uint32_t pick = av[bi];
    if (bc > 1) {
      const uint32_t uniq = seen1 & ~seen2;
      if (uniq) {
        const uint32_t fb = uniq & (~uniq + 1u);
        for (int i = 0; i < rem; ++i) {
          if (av[i] & fb) {
            bi = i;
            pick = fb;
            break;
          }
        }
      }
    }
    const int r = rows_[bi];
    std::swap(rows_[bi], rows_[rem - 1]);
    const int s1 = n_ - 1 - r;
    while (pick) {
      const uint32_t bit = pick & (~pick + 1u);
      pick ^= bit;
      cur_[r] = __builtin_ctz(bit);
      dfs(rem - 1, col | bit, d1 | (static_cast<uint64_t>(bit) << s1), d2 | (static_cast<uint64_t>(bit) << r));
    }
    std::swap(rows_[bi], rows_[rem - 1]);
  }
};

}  

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  if (n <= 0 || n > 30) return {};
  if (preplaced.empty()) {
    if (n == 1) return {{0}};
    if (n < 4) return {};
    return Mirror(n).run();
  }
  return Restricted(n).run(preplaced);
}