#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

constexpr size_t kHalfCap = 1u << 18; 
uint8_t g_half[kHalfCap];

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
    if (n_ & 1) {  // kolom tengah: baris 1 dibatasi separuh kiri, separuh kanan adalah cerminnya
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
      if ((count_ + 1) * n <= kHalfCap) {
        uint8_t* d = g_half + count_ * n;
        for (int r = 0; r < n_; ++r) d[r] = static_cast<uint8_t>(cur_[r]);
        ++count_;
        return;
      }
      int tmp[32];
      for (size_t i = 0; i < count_; ++i) {
        for (int r = 0; r < n_; ++r) tmp[r] = g_half[i * n + r];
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
      const uint8_t* s = g_half + i * n;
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

}

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n <= 0 || n > 30) return {};
  if (n == 1) {
    NQ_SNAPSHOT(nq::queensOf(std::vector<int>{0}), "solution 1");
    return {{0}};
  }
  if (n < 4) return {};
  return Mirror(n).run();
}