#include <string>
#include <vector>

#include "nqueens.h"

namespace 
{

void backtrackNormal(int row, int cols, int diag1, int diag2, int n, int allBits,
                     std::vector<int>& curr, std::vector<std::vector<int>>& solutions)
{
  if (row == n)
  {
    solutions.push_back(curr);
    NQ_SNAPSHOT(nq::queensOf(curr), "Solusi Holes #" + std::to_string(solutions.size()));
    return;
  }
  int available = allBits & ~(cols | diag1 | diag2);
  while (available)
  {
    int bit = available & -available;
    curr[row] = __builtin_ctz(bit);
    backtrackNormal(row + 1, cols | bit, (diag1 | bit) << 1, (diag2 | bit) >> 1,
                    n, allBits, curr, solutions);
    available &= available - 1;
  }
}

void backtrack(int row, int cols, int diag1, int diag2, int n, int allBits,
               const std::vector<int>& holeMask, std::vector<int>& curr,
               std::vector<std::vector<int>>& solutions) 
{
  if (row == n) 
  {
    solutions.push_back(curr);
    NQ_SNAPSHOT(nq::queensOf(curr), "Solusi Holes #" + std::to_string(solutions.size()));
    return;
  }

  // Cari kolom yang aman dari serangan dan bukan merupakan lubang
  int available = allBits & ~(cols | diag1 | diag2 | holeMask[row]);
  while (available) 
  {
    int bit = available & -available;
    int c = __builtin_ctz(bit);
    curr[row] = c;
    backtrack(row + 1, cols | bit, (diag1 | bit) << 1, (diag2 | bit) >> 1,
              n, allBits, holeMask, curr, solutions);
    available &= available - 1;
  }
}

} 

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) 
{
  if (n <= 0) return {};
  if (n == 1) 
  {
    if (!grid.empty() && !grid[0].empty() && grid[0][0] == 'H') return {};
    std::vector<int> sol = {0};
    NQ_SNAPSHOT(nq::queensOf(sol), "Solusi Holes #1");
    return {sol};
  }
  if (n < 4) return {};

  const int allBits = (1 << n) - 1;
  std::vector<int> holeMask(n, 0);
  int totalHoles = 0;
  int colUnion = 0;
  int forcedCols = 0;

  for (int r = 0; r < n; ++r) 
  {
    for (int c = 0; c < n; ++c) 
    {
      if (grid[r][c] == 'H') 
      {
        holeMask[r] |= (1 << c);
        ++totalHoles;
      }
    }
    // Jika seluruh baris adalah lubang, tidak ada solusi
    if (holeMask[r] == allBits) return {};

    int freeCells = allBits & ~holeMask[r];
    // Jika baris hanya memiliki 1 sel bebas, catat kolom yang dipaksa
    if ((freeCells & (freeCells - 1)) == 0) 
    {
      if (forcedCols & freeCells) return {};
      forcedCols |= freeCells;
    }

    // Kumpulkan kolom yang memiliki sel bebas
    colUnion |= freeCells;
  }

  // Jika ada kolom yang seluruhnya lubang, tidak ada solusi
  if (colUnion != allBits) return {};

  std::vector<std::vector<int>> solutions;

  // Jika tidak ada lubang, manfaatkan simetri cermin horizontal
  if (totalHoles == 0)
  {
    // Alokasi memori awal sesuai jumlah solusi standar N-Queens
    static const int kSolCount[] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
    if (n <= 12) 
    {
      solutions.reserve(kSolCount[n]);
    }

    std::vector<int> curr(n);
    int half = n / 2;

    for (int c = 0; c < half; ++c) 
    {
      int bit = 1 << c;
      curr[0] = c;
      size_t startIdx = solutions.size();

      backtrackNormal(1, bit, bit << 1, bit >> 1, n, allBits, curr, solutions);

      size_t total = solutions.size();
      for (size_t i = startIdx; i < total; ++i) 
      {
        std::vector<int> mirror(n);
        for (int r = 0; r < n; ++r) 
        {
          mirror[r] = n - 1 - solutions[i][r];
        }
        solutions.push_back(std::move(mirror));
        NQ_SNAPSHOT(nq::queensOf(solutions.back()), "Solusi Holes #" + std::to_string(solutions.size()));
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

      int avail1 = ((1 << half) - 1) & ~(cols0 | d1_0 | d2_0);
      while (avail1) 
      {
        int bit1 = avail1 & -avail1;
        int c1 = __builtin_ctz(bit1);
        curr[1] = c1;
        size_t startIdx = solutions.size();

        backtrackNormal(2, cols0 | bit1, (d1_0 | bit1) << 1, (d2_0 | bit1) >> 1,
                        n, allBits, curr, solutions);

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
          NQ_SNAPSHOT(nq::queensOf(solutions.back()), "Solusi Holes #" + std::to_string(solutions.size()));
        }
        avail1 &= avail1 - 1;
      }
    }

    return solutions;
  }

  std::vector<int> curr(n);
  backtrack(0, 0, 0, 0, n, allBits, holeMask, curr, solutions);
  return solutions;
}
