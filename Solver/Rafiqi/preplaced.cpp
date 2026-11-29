#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

class Pencari {
 public:
  explicit Pencari(int n) : n_(n), penuh_((1u << n) - 1), terkunci_(n, 0), terlarang_(n, 0), bitRatu_(n, 0) {}

  bool pasangTerkunci(const std::vector<std::pair<int, int>>& daftar) {
    for (std::size_t i = 0; i < daftar.size(); ++i) {
      const int r = daftar[i].first, c = daftar[i].second;
      if (r < 0 || r >= n_ || c < 0 || c >= n_) return false;
      for (std::size_t j = 0; j < i; ++j) {
        const int dr = r - daftar[j].first, dc = c - daftar[j].second;
        if (dr == 0 || dc == 0 || dr == dc || dr == -dc) return false;
      }
    }
    for (const auto& q : daftar) {
      terkunci_[q.first] = 1u << q.second;
      for (int r = 0; r < n_; ++r) {
        if (r == q.first) continue;
        const int jarak = r - q.first;
        terlarang_[r] |= 1u << q.second;
        if (q.second + jarak >= 0 && q.second + jarak < n_) terlarang_[r] |= 1u << (q.second + jarak);
        if (q.second - jarak >= 0 && q.second - jarak < n_) terlarang_[r] |= 1u << (q.second - jarak);
      }
    }
    return true;
  }

  std::vector<std::vector<int>> cariSemua() {
    taruhDiBaris(0, 0, 0, 0);
    return std::move(hasil_);
  }

 private:
  const int n_;
  const unsigned penuh_;
  std::vector<unsigned> terkunci_;
  std::vector<unsigned> terlarang_;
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
    if (terkunci_[r] != 0) {
      const unsigned bit = terkunci_[r];
      bitRatu_[r] = bit;
      taruhDiBaris(r + 1, kolom | bit, ((diagonal | bit) << 1) & penuh_, (anti | bit) >> 1);
      return;
    }
    unsigned aman = penuh_ & ~(kolom | diagonal | anti | terlarang_[r]);
    while (aman != 0) {
      const unsigned bit = aman & (0u - aman);
      aman ^= bit;
      bitRatu_[r] = bit;
      taruhDiBaris(r + 1, kolom | bit, ((diagonal | bit) << 1) & penuh_, (anti | bit) >> 1);
    }
  }
};

}

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) {
  Pencari pencari(n);
  if (!pencari.pasangTerkunci(preplaced)) return {};
  return pencari.cariSemua();
}
