#include <algorithm>
#include <bitset>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace 
{

using Board = std::vector<std::pair<int, int>>;

class WalledBranchAndBound {
 public:
  WalledBranchAndBound(int n, const std::vector<std::string>& grid)
      : n_(n), totalCells_(n * n), grid_(grid) {
    conflicts_.assign(totalCells_, std::bitset<144>());

    // Grid bertembok
    const int dr[8] = {-1, -1, -1, 0, 0, 1, 1, 1};
    const int dc[8] = {-1, 0, 1, -1, 1, -1, 0, 1};

    for (int r0 = 0; r0 < n_; ++r0) 
    {
      for (int c0 = 0; c0 < n_; ++c0) 
      {
        if (grid_[r0][c0] == 'W') continue;
        int cell0 = r0 * n_ + c0;
        for (int dir = 0; dir < 8; ++dir) 
        {
          int r = r0 + dr[dir], c = c0 + dc[dir];
          while (r >= 0 && r < n_ && c >= 0 && c < n_) 
          {
            if (grid_[r][c] == 'W') break;
            conflicts_[cell0].set(r * n_ + c);
            r += dr[dir];
            c += dc[dir];
          }
        }
      }
    }

    // Dekomposisi grid menjadi segmen baris 
    // urutkan dari yang paling sempit
    for (int r = 0; r < n_; ++r) 
    {
      bool inSeg = false;
      int segId = -1;
      for (int c = 0; c < n_; ++c) 
      {
        if (grid_[r][c] != 'W') 
        {
          if (!inSeg) 
          {
            inSeg = true;
            segId = numRowSegs_++;
            rowSegCells_.emplace_back();
          }
          rowSegCells_[segId].push_back(r * n_ + c);
        } else 
        {
          inSeg = false;
        }
      }
    }

    // Hitung total derajat konflik untuk setiap segmen
    std::vector<int> segDegree(numRowSegs_, 0);
    for (int i = 0; i < numRowSegs_; ++i) 
    {
      for (int cell : rowSegCells_[i]) 
      {
        segDegree[i] += conflicts_[cell].count();
      }
    }

    std::vector<int> perm(numRowSegs_);
    for (int i = 0; i < numRowSegs_; ++i) perm[i] = i;

    // Urutkan segmen: ukuran terkecil (MRV), tie-break derajat konflik terbesar (Degree Heuristic)
    std::sort(perm.begin(), perm.end(), [&](int a, int b) 
    {
      if (rowSegCells_[a].size() != rowSegCells_[b].size()) 
      {
        return rowSegCells_[a].size() < rowSegCells_[b].size();
      }
      return segDegree[a] > segDegree[b];
    });

    std::vector<std::vector<int>> sortedSegs(numRowSegs_);
    for (int i = 0; i < numRowSegs_; ++i) 
    {
      sortedSegs[i] = std::move(rowSegCells_[perm[i]]);
    }
    rowSegCells_ = std::move(sortedSegs);
  }

  std::vector<Board> run() {
    bestSize_ = getGreedyInitialSize();
    bestBoards_.clear();
    std::bitset<144> attacked;

    search(0, 0, attacked);
    return std::move(bestBoards_);
  }

 private:
  const int n_;
  const int totalCells_;
  const std::vector<std::string>& grid_;
  std::vector<std::bitset<144>> conflicts_;
  int numRowSegs_ = 0;
  std::vector<std::vector<int>> rowSegCells_;

  std::vector<Board> bestBoards_;
  int bestSize_ = 0;
  int placed_[144];

  // Menghitung batas bawah awal dengan greedy derajat konflik terkecil
  int getGreedyInitialSize() 
  {
    std::bitset<144> attacked;
    int count = 0;

    while (true) 
    {
      int bestCell = -1;
      int minDegree = 1e9;

      for (int cell = 0; cell < totalCells_; ++cell) 
      {
        int r = cell / n_, c = cell % n_;
        if (grid_[r][c] == 'W' || attacked.test(cell)) continue;

        int degree = (conflicts_[cell] & ~attacked).count();
        if (degree < minDegree) 
        {
          minDegree = degree;
          bestCell = cell;
        }
      }

      if (bestCell == -1) break;

      attacked |= conflicts_[bestCell];
      attacked.set(bestCell);
      ++count;
    }

    return count;
  }

  void search(int seg, int currentQueens, std::bitset<144>& attacked) {
    // Bounding : estimasi batas atas ratu di sisa segmen baris
    if (currentQueens + (numRowSegs_ - seg) < bestSize_) return;

    if (seg == numRowSegs_) 
    {
      if (currentQueens > bestSize_) 
      {
        bestSize_ = currentQueens;
        bestBoards_.clear();
      }
      if (currentQueens == bestSize_) 
      {
        Board b;
        b.reserve(currentQueens);
        for (int i = 0; i < currentQueens; ++i) 
        {
          b.emplace_back(placed_[i] / n_, placed_[i] % n_);
        }
        bestBoards_.push_back(std::move(b));
        NQ_SNAPSHOT(bestBoards_.back(), "Rekor Walled: " + std::to_string(bestSize_) + " ratu");
      }
      return;
    }

    // Cabang 1: ratu aman
    const auto& cells = rowSegCells_[seg];
    for (int cell : cells) 
    {
      if (!attacked.test(cell)) 
      {
        std::bitset<144> nextAttacked = attacked | conflicts_[cell];
        nextAttacked.set(cell);
        placed_[currentQueens] = cell;

        search(seg + 1, currentQueens + 1, nextAttacked);
      }
    }

    // Cabang 2: tanpa ratu
    if (currentQueens + (numRowSegs_ - seg - 1) >= bestSize_) 
    {
      search(seg + 1, currentQueens, attacked);
    }
  }
};

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(int n, const std::vector<std::string>& grid) {
  return WalledBranchAndBound(n, grid).run();
}
