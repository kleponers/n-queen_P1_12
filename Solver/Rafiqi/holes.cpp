#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

class Pencari {
 public:
  Pencari(int n, const std::vector<std::string>& grid) : n_(n), penuh_((1u << n) - 1), lubang_(n, 0), bitRatu_(n, 0) {
    for (int r = 0; r < n; ++r) {
      for (int c = 0; c < n; ++c) {
        if (grid[r][c] == 'H') lubang_[r] |= 1u << c;
      }
    }
  }

  std::vector<std::vector<int>> cariSemua() {
    taruhDiBaris(0, 0, 0, 0);
    return std::move(hasil_);
  }

 private:
  const int n_;
  const unsigned penuh_;
  std::vector<unsigned> lubang_;
  std::vector<unsigned> bitRatu_;
  std::vector<std::vector<int>> hasil_;

  static int kolomDariBit(unsigned bit) {
    int c = 0;
    while (bit > 1) {
      bit >>= 1;
      ++c;
    }
    return c;
  }

  void catatSolusi() {
    std::vector<int> solusi(n_);
    for (int r = 0; r < n_; ++r) solusi[r] = kolomDariBit(bitRatu_[r]);
    hasil_.push_back(std::move(solusi));
  }

  void taruhDiBaris(int r, unsigned kolom, unsigned diagonal, unsigned anti) {
    if (r == n_) {
      catatSolusi();
      return;
    }
    unsigned aman = penuh_ & ~(kolom | diagonal | anti | lubang_[r]);
    while (aman != 0) {
      const unsigned bit = aman & (0u - aman);
      aman ^= bit;
      bitRatu_[r] = bit;
      taruhDiBaris(r + 1, kolom | bit, ((diagonal | bit) << 1) & penuh_, (anti | bit) >> 1);
    }
  }
};

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  return Pencari(n, grid).cariSemua();
}
