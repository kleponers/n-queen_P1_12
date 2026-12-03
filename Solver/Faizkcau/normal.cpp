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

  static const int kSolCount[] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
  std::vector<std::vector<int>> solutions;
  if (n <= 12) 
  {
    solutions.reserve(kSolCount[n]);
  }

  std::vector<int> curr(n);
  const int allBits = (1 << n) - 1;

  // Eksplorasi separuh kolom baris 0 dengan simetri cermin horizontal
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
      solutions.push_back(std::move(mirror));
      NQ_SNAPSHOT(nq::queensOf(solutions.back()), "Solusi Normal #" + std::to_string(solutions.size()));
    }
  }

  // Jika n ganjil, manfaatkan simetri pada baris 1 saat ratu baris 0 di tengah
  if (n % 2 != 0) 
  {
    int bit0 = 1 << half;
    curr[0] = half;
    int cols0 = bit0;
    int d1_0 = bit0 << 1;
    int d2_0 = bit0 >> 1;

    // Ratu baris 1 hanya perlu dieksplorasi di separuh kolom kiri (< half)
    int avail1 = ((1 << half) - 1) & ~(cols0 | d1_0 | d2_0);
    while (avail1) 
    {
      int bit1 = avail1 & -avail1;
      int c1 = __builtin_ctz(bit1);
      curr[1] = c1;
      size_t startIdx = solutions.size();

      backtrack(2, cols0 | bit1, (d1_0 | bit1) << 1, (d2_0 | bit1) >> 1,
                n, allBits, curr, solutions);

      // Gandakan solusi cabang tengah dengan pencerminan horizontal
      size_t total = solutions.size();
      for (size_t i = startIdx; i < total; ++i) 
      {
        std::vector<int> mirror(n);
        mirror[0] = half;
        for (int r = 1; r < n; ++r) 
        {
          mirror[r] = n - 1 - solutions[i][r];
        }
        solutions.push_back(std::move(mirror));
        NQ_SNAPSHOT(nq::queensOf(solutions.back()), "Solusi Normal #" + std::to_string(solutions.size()));
      }
      avail1 &= avail1 - 1;
    }
  }

  return solutions;
}
