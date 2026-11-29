#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

using Papan = std::vector<std::pair<int, int>>;

class Pencari {
 public:
  Pencari(int n, const std::vector<std::string>& grid) : n_(n) {
    siapkanSegmen(grid);
  }

  std::vector<Papan> cariSemua() {
    cari(0);
    return std::move(hasil_);
  }

 private:
  struct SegmenBaris {
    int baris, kolomAwal, kolomAkhir;
  };

  const int n_;
  std::vector<SegmenBaris> segmenBaris_;
  std::vector<int> segKolom_;
  std::vector<int> segDiagonal_;
  std::vector<int> segAntiDiagonal_;
  std::vector<char> terpakai_;
  Papan ratu_;
  std::vector<Papan> hasil_;
  int terbaik_ = 0;

  void siapkanSegmen(const std::vector<std::string>& grid) {
    const int total = n_ * n_;
    segKolom_.assign(total, -1);
    segDiagonal_.assign(total, -1);
    segAntiDiagonal_.assign(total, -1);
    int jumlahSegmen = 0;

    for (int r = 0; r < n_; ++r) {
      for (int c = 0; c < n_; ++c) {
        if (grid[r][c] == 'W') continue;
        const int i = r * n_ + c;

        segKolom_[i] = (r > 0 && grid[r - 1][c] != 'W') ? segKolom_[i - n_] : jumlahSegmen++;
        segDiagonal_[i] = (r > 0 && c > 0 && grid[r - 1][c - 1] != 'W') ? segDiagonal_[i - n_ - 1] : jumlahSegmen++;
        segAntiDiagonal_[i] =
            (r > 0 && c + 1 < n_ && grid[r - 1][c + 1] != 'W') ? segAntiDiagonal_[i - n_ + 1] : jumlahSegmen++;

        if (c > 0 && grid[r][c - 1] != 'W') {
          segmenBaris_.back().kolomAkhir = c;
        } else {
          segmenBaris_.push_back({r, c, c});
        }
      }
    }
    terpakai_.assign(jumlahSegmen, 0);
  }

  void cari(int s) {
    const int sisa = static_cast<int>(segmenBaris_.size()) - s;
    if (static_cast<int>(ratu_.size()) + sisa < terbaik_) return;

    if (sisa == 0) {
      if (static_cast<int>(ratu_.size()) > terbaik_) {
        terbaik_ = static_cast<int>(ratu_.size());
        hasil_.clear();
      }
      hasil_.push_back(ratu_);
      return;
    }

    const SegmenBaris& seg = segmenBaris_[s];
    for (int c = seg.kolomAwal; c <= seg.kolomAkhir; ++c) {
      const int i = seg.baris * n_ + c;
      const int k = segKolom_[i], d = segDiagonal_[i], a = segAntiDiagonal_[i];
      if (terpakai_[k] || terpakai_[d] || terpakai_[a]) continue;

      terpakai_[k] = terpakai_[d] = terpakai_[a] = 1;
      ratu_.emplace_back(seg.baris, c);
      cari(s + 1);
      ratu_.pop_back();
      terpakai_[k] = terpakai_[d] = terpakai_[a] = 0;
    }
    cari(s + 1);
  }
};

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  return Pencari(n, grid).cariSemua();
}
