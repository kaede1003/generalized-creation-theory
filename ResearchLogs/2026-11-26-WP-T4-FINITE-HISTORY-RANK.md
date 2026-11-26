# 目标 4 · 有限状态下的多时限维数检验

从 `d6efc9c` 接续。已有三步见证区分一种隐藏状态。本包问有限次对照能约束多大的齐次模型，何时足以决定后续输出规律，以及无限时间的外推还需什么条件。[前两时限和第三步](2026-11-26-WP-T4-MIXED-PREPARATION-CALIBRATION.md)

## 直接可检的维数上界

在独立核验同一物理命令、步长、制备和非扰动传感器后，设实际齐次随机核为 \(K\)（\(S\) 个状态），制备行矩阵为 \(A\)，同一时点读出为列矩阵 \(E\)。第 \(h\) 时限报告率表为 \(V_h=AK^hE\)。选择整步网格，从某一偏移 \(k\) 构造块 Hankel 表 \(B_{ij}=V_{k+i+j}\)。它在隐状态处因式分解，上因子各块为 \(AK^{k+i}\)，下因子各块为 \(K^jE\)，因此 \(\operatorname{rank} B\le S\)。Lean 核验单制备与单读出情形的因式分解秩界，分块情形按同一矩阵乘法证明。

若改用两准备行的差，或同一准备相邻时限的差，左因子每一行在隐状态上的系数和为零。该空间被 \(K\) 保持且维数为 \(S-1\)，所以差表的秩至多 \(S-1\)。小规模可直接检验一个 \(S\times S\) 子式。例如要对二元状态断言作条件检验，从三个连续时限读得制备行差 \(d_1,d_2,d_3\)，必有 \(d_1d_3=d_2^2\)。若有全体格的同时误差界 \(\epsilon_{ij}\)，秩至多 \(S-1\) 的真实表在经验表的第 \(S\) 个奇异值上应满足
\[
 \sigma_S(\widehat B)\le\sqrt{\sum_{ij}\epsilon_{ij}^2}.
\]
由奇异值扰动界及 Frobenius 范数上界得到。相容只能通过维数必要条件。真实随机实现还需非负性与共同初态／读出可行。若制备或读出随时限漂移，单次报告表本身也可失去这个因式分解。

## 精确序列的有限充分性

两候选分别有 \(S,T\) 个实际状态，以各自固定制备和共用读出计算同一报告率。把两个核放在对角块中，差序列由一个总质量为零的初始差行在 \(S+T-1\) 维不变空间上演化。Cayley–Hamilton 给出次数至多 \(S+T-1\) 的线性递推。若从任一同一时点开始连续 \(S+T-1\) 个精确读出一致，则此后的读出都一致。不能据此推出更早时点。

若比较的是各模型内的制备对照，两个块各自都为零和，所需连续读出数降为 \(S+T-2\)。若已校准两模型的平稳报告基准相同，也可先各自减去平稳制备，再用同一维数。已知每个候选都至多 \(S\) 状态时，用 \(2S-1\) 个精确报告值就决定其余值；也可从前 \(2S-2\) 个时间差取得最小递推阶数。若最小阶数为 \(r>0\)，前 \(r\) 个平移列独立，且前 \(r\) 项取值由递推唯一决定整个列；因此领先的 \(r\times r\) Hankel 可用于解递推系数。这个结果以可信维数和实际随机实现为前提，有限有误数据的远时限误差要另行定界。

## 每个预定时限都可被精确匹配

给任意 \(H\ge1\)，可构造 \(S=H+2\) 态的正随机核，在共用检测与已校准两制备下匹配一个二元模型的 \(0,\ldots,H\) 报告率，于 \(H+1\) 分离。令 \(N=S-1\)，\(J\) 为各格 \(1/S\) 的矩阵。令 \(u_j\) 前 \(j\) 项为 1、第 \(j+1\) 项为 \(-j\)、其余为 0，\(j=1,\ldots,N\)。这些向量相互正交且零和。定义
\[
\lambda_j=\frac{j}{4S^2},\qquad
K=J+\sum_j\lambda_j\frac{u_ju_j^{\mathsf T}}{\|u_j\|^2}.
\]
投影项的谱范数至多 \(\max_j\lambda_j<1/S\)，所有格因此为正。行列和均为 1，均匀态平稳。

取 \(r=(N+1)/(4S^2)\)，令 \(w_j=(-1)^{N-j}\binom{N}{j-1}\) 为在 \(r\) 对节点 \(\lambda_j\) 的 Lagrange 求值权重。设 \(\delta=1/(S2^{N+1}N)\)。两制备在均匀行上分别加减 \(\delta\sum_jw_ju_j^{\mathsf T}\)。由零和及各项偏差至多 \(1/(2S)\) 可见它们为概率。取第一真实状态作为二值标签 1，两制备的真实初始概率为 \(1/S\pm\delta\)，经实际时间演化后为 \(1/S\pm\delta\sum_j w_j\lambda_j^h\)。二元对照取平稳标签概率 \(1/S\)、非平稳特征值 \(r\)，用相同的真实初始标签概率。它在任意时限的实际标签概率为 \(1/S\pm\delta r^h\)。两者均用同一个读出 \((1/8,7/8)\)。

Lagrange 插值对次数小于 \(N\) 精确，所以从第 0 步到第 \(H=N-1\) 步全都相同。次数为 \(N\) 时差为 \(\prod_j(r-\lambda_j)=N!/(4S^2)^N>0\)，每个报告行在该步相差 \((3/4)\delta\) 倍此量。没有维数上界，任意指定的有限早期检查均可能漏掉后续分离。该见证的制备差由 \(N\) 个非零权重及互异节点组成；其 \(N\times N\) Hankel 可分解为 Vandermonde 阵、可逆对角阵及其转置，故满秩。从制备差判据也可知该报告过程至少要有 \(N+1=S\) 个状态。这使与二元对照匹配所需的连续精确差读出数达到上面的界。

## 复验

仓库固定 Lean 4.19.0。保存下面三个代码块为 `RankAcceptance.lean`、`RankAudit.lean`、`verify_finite_history_rank.py`。Python 用有理数直接构造正随机核，检查 \(H=1,\ldots,8\) 每个见证的行列和、制备、前期同律、精确分离及 Hankel 行列式。物理记录的三时限描述下包单列。

~~~bash
lake --no-cache build GCT.Causality.FiniteHistoryRank
lake env lean --stdin -DwarningAsError=true < /path/to/RankAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/RankAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_finite_history_rank.py
~~~

~~~lean
import GCT.Causality.FiniteHistoryRank

open GCT.Causality.FiniteHistoryRank

example (kernel : Matrix (Fin 2) (Fin 2) ℝ) (initial : Matrix Unit (Fin 2) ℝ)
    (detector : Matrix (Fin 2) Unit ℝ) :
    (horizonMatrix kernel initial detector 1 4 4).rank ≤ 2 := by
  simpa using horizon_matrix_rank_le kernel initial detector 1 4 4

example (kernel : Matrix (Fin 3) (Fin 3) ℝ) (initial : Matrix Unit (Fin 3) ℝ)
    (detector : Matrix (Fin 3) Unit ℝ) :
    (horizonMatrix kernel initial detector 5 2 6).rank ≤ 3 := by
  simpa using horizon_matrix_rank_le kernel initial detector 5 2 6
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.FiniteHistoryRank

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.FiniteHistoryRank then
      for foundation in ← collectAxioms decl do
        unless foundation == `propext || foundation == `Quot.sound ||
            foundation == `Classical.choice do
          throwError m!"{decl} depends on {foundation}"
      count := count + 1
  if count == 0 then throwError "No declarations from the target module."
  logInfo m!"Checked {count} new declarations."
~~~

~~~python
from fractions import Fraction as F
from math import comb, factorial


def inner(first, second):
    return sum(a * b for a, b in zip(first, second))


def evolve(row, kernel):
    return [inner(row, column) for column in zip(*kernel)]


def determinant(matrix):
    work = [row[:] for row in matrix]
    value = F(1)
    for column in range(len(work)):
        pivot = next((j for j in range(column, len(work)) if work[j][column]), None)
        if pivot is None:
            return F(0)
        if pivot != column:
            work[pivot], work[column] = work[column], work[pivot]
            value = -value
        scale = work[column][column]
        value *= scale
        for row in range(column + 1, len(work)):
            factor = work[row][column] / scale
            for j in range(column, len(work)):
                work[row][j] -= factor * work[column][j]
    return value


for horizon in range(1, 9):
    size, modes = horizon + 2, horizon + 1
    base = F(1, size)
    vectors = [[F(int(i < j) - j * int(i == j)) for i in range(size)]
               for j in range(1, modes + 1)]
    norms = [inner(v, v) for v in vectors]
    eigenvalues = [F(j, 4 * size**2) for j in range(1, modes + 1)]
    r = F(modes + 1, 4 * size**2)
    weights = [(-1)**(modes - j) * comb(modes, j - 1) for j in range(1, modes + 1)]
    delta = F(1, size * 2**(modes + 1) * modes)
    kernel = [
        [base + sum(lam * v[i] * v[k] / norm
                    for lam, v, norm in zip(eigenvalues, vectors, norms))
         for k in range(size)] for i in range(size)
    ]
    assert all(sum(row) == 1 and min(row) > 0 for row in kernel)
    assert all(sum(col) == 1 for col in zip(*kernel))
    anchors = [[base + sign * delta * sum(w * v[i] for w, v in zip(weights, vectors))
                for i in range(size)] for sign in (-1, 1)]
    assert all(sum(row) == 1 and min(row) >= base / 2 for row in anchors)
    assert [row[0] for row in anchors] == [base - delta, base + delta]

    contrast = []
    current = anchors
    for h in range(2 * modes - 1):
        observed = [F(1, 8) + F(3, 4) * row[0] for row in current]
        reference = [F(1, 8) + F(3, 4) * (base + sign * delta * r**h) for sign in (-1, 1)]
        if h <= horizon:
            assert observed == reference
        if h == horizon + 1:
            first_gap = F(3, 4) * delta * F(factorial(modes), (4 * size**2)**modes)
            assert reference[1] - observed[1] == first_gap
            assert observed[0] - reference[0] == first_gap
        contrast.append(observed[1] - observed[0])
        current = [evolve(row, kernel) for row in current]
    hankel = [[contrast[i + j] for j in range(modes)] for i in range(modes)]
    assert determinant(hankel) != 0
    print("short agreement", horizon, "states", size, "contrast rank", modes)

print("Eight exact positive stochastic witnesses verified.")
~~~

新模块、两项独立输入、总导入和两项新声明的基础依赖均通过。有限报告同律与现实因果验证分列。
