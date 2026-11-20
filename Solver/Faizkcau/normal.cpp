#include <string>
#include <vector>

#include "nqueens.h"

namespace 
{

void backtrack(int row, int cols, int diag1, int diag2, int n, int allBits,
               std::vector<int>& curr, std::vector<std::vector<int>>& solutions) 
{
  if (row == n) 
  {
    solutions.push_back(curr);
    NQ_SNAPSHOT(nq::queensOf(curr), "Solusi Normal #" + std::to_string(solutions.size()));
    return;
  }

  // Hitung kolom yang aman dari serangan ratu sebelumnya
  int available = allBits & ~(cols | diag1 | diag2);
  while (available) 
  {
    int bit = available & -available;
    int c = __builtin_ctz(bit);
    curr[row] = c;
    backtrack(row + 1, cols | bit, (diag1 | bit) << 1, (diag2 | bit) >> 1,
              n, allBits, curr, solutions);
    available &= available - 1;
  }
}

}  

std::vector<std::vector<int>> solveNQueens(int n) 
{
  if (n < 4) return {};

  std::vector<std::vector<int>> solutions;
  std::vector<int> curr(n);
  const int allBits = (1 << n) - 1;

  backtrack(0, 0, 0, 0, n, allBits, curr, solutions);
  return solutions;
}
