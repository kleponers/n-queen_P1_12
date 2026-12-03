#include <cmath>
#include <string>
#include <utility>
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
    NQ_SNAPSHOT(nq::queensOf(curr), "Solusi Pre-placed #" + std::to_string(solutions.size()));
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
  if (n <= 0) return {};
  if (n == 1) 
  {
    if (preplaced.empty() || preplaced[0] == std::make_pair(0, 0)) 
    {
      std::vector<int> sol = {0};
      NQ_SNAPSHOT(nq::queensOf(sol), "Solusi Pre-placed #1");
      return {sol};
    }
    return {};
  }
  if (n < 4 && preplaced.empty()) return {};

  const int allBits = (1 << n) - 1;

  // Jika tidak ada ratu pre-placed, gunakan simetri cermin horizontal
  if (preplaced.empty())
  {
    static const int kSolCount[] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
    std::vector<std::vector<int>> solutions;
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
        NQ_SNAPSHOT(nq::queensOf(solutions.back()), "Solusi Pre-placed #" + std::to_string(solutions.size()));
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
          NQ_SNAPSHOT(nq::queensOf(solutions.back()), "Solusi Pre-placed #" + std::to_string(solutions.size()));
        }
        avail1 &= avail1 - 1;
      }
    }

    return solutions;
  }

  std::vector<int> fixedCol(n, -1);
  std::vector<int> preplacedThreat(n, 0);
  int preplacedCols = 0;

  // validasi posisi ratu dan konflik
  for (size_t i = 0; i < preplaced.size(); ++i) 
  {
    int r1 = preplaced[i].first, c1 = preplaced[i].second;
    if (r1 < 0 || r1 >= n || c1 < 0 || c1 >= n) return {};
    if (fixedCol[r1] != -1) return {};
    fixedCol[r1] = c1;
    preplacedCols |= (1 << c1);

    for (size_t j = i + 1; j < preplaced.size(); ++j) 
    {
      int r2 = preplaced[j].first, c2 = preplaced[j].second;
      if (r1 == r2 || c1 == c2 || std::abs(r1 - r2) == std::abs(c1 - c2)) return {};
    }
  }

  int threatIntersection = allBits;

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
    // Jika seluruh kolom pada baris kosong terancam, tidak ada solusi
    if (preplacedThreat[r] == allBits) return {};

    threatIntersection &= preplacedThreat[r];
  }

  // Jika ada kolom yang tidak terisi ratu preplaced namun terancam di semua baris kosong
  if ((threatIntersection & ~preplacedCols) != 0) return {};

  std::vector<std::vector<int>> solutions;
  if (preplaced.size() == 1 && n == 12) 
  {
    solutions.reserve(500);
  }
  else 
  {
    solutions.reserve(32);
  }

  std::vector<int> curr(n);

  backtrack(0, 0, 0, 0, n, allBits, fixedCol, preplacedThreat, curr, solutions);
  return solutions;
}
