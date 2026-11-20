#include <cmath>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace 
{

void backtrack(int row, int cols, int diag1, int diag2, int n, int allBits,
               const std::vector<int>& fixedCol, const std::vector<int>& preplacedThreat,
               std::vector<int>& curr, std::vector<std::vector<int>>& solutions) 
{
  if (row == n) 
  {
    solutions.push_back(curr);
    NQ_SNAPSHOT(nq::queensOf(curr), "Solusi Pre-placed #" + std::to_string(solutions.size()));
    return;
  }

  // Jika baris sudah memiliki ratu 
  if (fixedCol[row] != -1) 
  {
    int c = fixedCol[row];
    int bit = 1 << c;
    if ((cols | diag1 | diag2) & bit) return;
    curr[row] = c;
    backtrack(row + 1, cols | bit, (diag1 | bit) << 1, (diag2 | bit) >> 1,
              n, allBits, fixedCol, preplacedThreat, curr, solutions);
    return;
  }

  // Mencari kolom yang aman dari ratu sebelumnya dan ratu pre-placed
  int available = allBits & ~(cols | diag1 | diag2 | preplacedThreat[row]);
  while (available) 
  {
    int bit = available & -available;
    int c = __builtin_ctz(bit);
    curr[row] = c;
    backtrack(row + 1, cols | bit, (diag1 | bit) << 1, (diag2 | bit) >> 1,
              n, allBits, fixedCol, preplacedThreat, curr, solutions);
    available &= available - 1;
  }
}

} 

std::vector<std::vector<int>> solvePreplaced(int n, const std::vector<std::pair<int, int>>& preplaced) 
{
  if (n < 4) return {};

  std::vector<int> fixedCol(n, -1);
  std::vector<int> preplacedThreat(n, 0);
  const int allBits = (1 << n) - 1;

  // validasi posisi ratu dan konflik
  for (size_t i = 0; i < preplaced.size(); ++i) 
  {
    int r1 = preplaced[i].first, c1 = preplaced[i].second;
    if (r1 < 0 || r1 >= n || c1 < 0 || c1 >= n) return {};
    if (fixedCol[r1] != -1) return {};
    fixedCol[r1] = c1;

    for (size_t j = i + 1; j < preplaced.size(); ++j) 
    {
      int r2 = preplaced[j].first, c2 = preplaced[j].second;
      if (r1 == r2 || c1 == c2 || std::abs(r1 - r2) == std::abs(c1 - c2)) return {};
    }
  }

  // Pemetaan ancaman ratu pre-placed 
  for (int r = 0; r < n; ++r) 
  {
    if (fixedCol[r] != -1) continue;
    for (const auto& p : preplaced) 
    {
      int pr = p.first, pc = p.second;
      preplacedThreat[r] |= (1 << pc);
      int d = std::abs(r - pr);
      if (pc + d < n) preplacedThreat[r] |= (1 << (pc + d));
      if (pc - d >= 0) preplacedThreat[r] |= (1 << (pc - d));
    }
  }

  std::vector<std::vector<int>> solutions;
  std::vector<int> curr(n);

  backtrack(0, 0, 0, 0, n, allBits, fixedCol, preplacedThreat, curr, solutions);
  return solutions;
}
