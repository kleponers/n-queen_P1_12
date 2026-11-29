#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

class Pencari {
 public:
  explicit Pencari(int n) : n_(n), penuh_((1u << n) - 1), bitRatu_(n, 0) {}

  std::vector<std::vector<int>> cariSemua() {
    const int separuh = n_ / 2;
    for (int c = 0; c < separuh; ++c) {
      cerminkan_ = true;
      mulaiDariKolom(c);
    }
    if (n_ % 2 == 1) {
      cerminkan_ = false;
      mulaiDariKolom(separuh);
    }
    return std::move(hasil_);
  }

 private:
  const int n_;
  const unsigned penuh_;
  bool cerminkan_ = false;
  std::vector<unsigned> bitRatu_;
  std::vector<std::vector<int>> hasil_;

  void mulaiDariKolom(int c) {
    const unsigned bit = 1u << c;
    bitRatu_[0] = bit;
    taruhDiBaris(1, bit, (bit << 1) & penuh_, bit >> 1);
  }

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
    if (cerminkan_) {
      std::vector<int> cermin(n_);
      for (int r = 0; r < n_; ++r) cermin[r] = n_ - 1 - solusi[r];
      hasil_.push_back(std::move(solusi));
      hasil_.push_back(std::move(cermin));
    } else {
      hasil_.push_back(std::move(solusi));
    }
  }

  void taruhDiBaris(int r, unsigned kolom, unsigned diagonal, unsigned anti) {
    if (r == n_) {
      catatSolusi();
      return;
    }
    unsigned aman = penuh_ & ~(kolom | diagonal | anti);
    while (aman != 0) {
      const unsigned bit = aman & (0u - aman);
      aman ^= bit;
      bitRatu_[r] = bit;
      taruhDiBaris(r + 1, kolom | bit, ((diagonal | bit) << 1) & penuh_, (anti | bit) >> 1);
    }
  }
};

}

std::vector<std::vector<int>> solveNQueens(int n) {
  return Pencari(n).cariSemua();
}
