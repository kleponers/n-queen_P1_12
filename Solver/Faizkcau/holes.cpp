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

    // Kumpulkan kolom yang memiliki sel bebas
    colUnion |= (~holeMask[r] & allBits);
  }

  // Jika tidak ada lubang, gunakan backtracking N-Queens standar
  if (totalHoles == 0)
  {
    std::vector<std::vector<int>> solutions;
    std::vector<int> curr(n);
    backtrackNormal(0, 0, 0, 0, n, allBits, curr, solutions);
    return solutions;
  }

  // Jika ada kolom yang seluruhnya lubang, tidak ada solusi
  if (colUnion != allBits) return {};

  std::vector<std::vector<int>> solutions;
  std::vector<int> curr(n);

  backtrack(0, 0, 0, 0, n, allBits, holeMask, curr, solutions);
  return solutions;
}
