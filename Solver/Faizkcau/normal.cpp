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
  if (n <= 0) return {};
  if (n == 1) 
  {
    std::vector<int> sol = {0};
    NQ_SNAPSHOT(nq::queensOf(sol), "Solusi Normal #1");
    return {sol};
  }
  if (n < 4) return {};

  std::vector<std::vector<int>> solutions;
  std::vector<int> curr(n);
  const int allBits = (1 << n) - 1;

  // Eksplorasi separuh kolom dengan simetri cermin
  int half = n / 2;
  for (int c = 0; c < half; ++c) 
  {
    int bit = 1 << c;
    curr[0] = c;
    size_t startIdx = solutions.size();

    backtrack(1, bit, bit << 1, bit >> 1, n, allBits, curr, solutions);

    // Gandakan solusi dengan pencerminan horizontal
    size_t total = solutions.size();
    for (size_t i = startIdx; i < total; ++i) 
    {
      std::vector<int> mirror(n);
      for (int r = 0; r < n; ++r) 
      {
        mirror[r] = n - 1 - solutions[i][r];
      }
      solutions.push_back(mirror);
      NQ_SNAPSHOT(nq::queensOf(mirror), "Solusi Normal #" + std::to_string(solutions.size()));
    }
  }

  // Jika n ganjil, proses kolom tengah tanpa pencerminan
  if (n % 2 != 0) 
  {
    int bit = 1 << half;
    curr[0] = half;
    backtrack(1, bit, bit << 1, bit >> 1, n, allBits, curr, solutions);
  }

  return solutions;
}
