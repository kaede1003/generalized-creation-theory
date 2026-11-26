# 目标 3 · 实际历史与输出联合格的精确检验

从 `4afd396` 接续。上一包允许任何实际历史配对，并求得只看各臂历史和输出边缘时的最紧界。这里利用每臂同试次历史与输出的联合律，求指定响应斜率下的最少例外。两臂分别观测，无须知道同一个试次的反事实配对。[边缘运输界](2026-11-26-WP-T3-HISTORY-COUPLING-BUDGET.md)

## 线性充要条件

两臂实际历史有限，沿用共同潜在总体和臂间不变的 Bernoulli 条件均值。固定距离 \(d\) 和独立标定的 Lipschitz 上界 \(L\)。令记录的历史边缘为 \(P_0(i),P_1(j)\)，同试次成功质量为 \(S_0(i)=P_0(H=i,Y=1)\)、\(S_1(j)=P_1(H=j,Y=1)\)。对每对历史 \((i,j)\) 设两类质量 \(\pi_{ij}^{g},\pi_{ij}^{b}\)（干净、例外）。设 \(u_{ij}^{k},v_{ij}^{k}\) 分别为类 \(k\) 在两臂的成功质量。要求

- \(\pi^{g}+\pi^{b}\) 的行和、列和分别为 \(P_0,P_1\)，且质量非负。
- \(\sum_{j,k}u_{ij}^{k}=S_0(i)\)，\(\sum_{i,k}v_{ij}^{k}=S_1(j)\)，每个成功量在 \([0,\pi_{ij}^{k}]\) 内。
- \(|u_{ij}^{g}-v_{ij}^{g}|\le c_{ij}\pi_{ij}^{g}\)，其中 \(c_{ij}=\min(1,Ld(i,j))\)。

最小化 \(\sum_{i,j}\pi_{ij}^{b}\)。它在数据为总体概率、目标总体可联结时给出**精确最少例外率**。必要性依类型与历史对汇总条件概率。这里汇总的是类型响应的潜在成功率，不依赖未观测的同试次反事实结果。充分性对每个正质量干净格定义一个类型，规定两个历史概率为 \(a=u/\pi,b=v/\pi\)。两点响应可扩展为
\[
q(h)=\min\{1,a+Ld(i,h),b+Ld(j,h)\}.
\]
函数满足取值和斜率条件，并在两点达到指定概率。同历史时约束迫使两概率相同。例外格使用任意两条件概率，零质量格略过。按构造可同时重现两臂所有联合格。若需要结果同样复用一个噪声，可为每类型加独立均匀变量，按同一个阈值规则生成两臂结果。

如果 \(L=0\)，干净类型在所有历史给同一成功概率，退化到总体输出差界。如果历史标签为二元且非同值成本为 1，则只保留同历史共享输出的约束，对应 T135 的两臂纯中介极限。上述方案在每对质量内允许概率分配，对不可拆的单独记录只提供放宽界。抽样下需要对所有联合格及校准量同时定界。没有监测排除实际低层的替代路径时，单包不作物理层级归因。

## 联合格足以收紧的见证

两种历史的距离为 1，四格顺序为 \((H,Y)=(0,0),(0,1),(1,0),(1,1)\)。第一臂表 \((7,1,5,3)/16\)，第二臂 \((5,3,1,7)/16\)。两臂历史边缘相同，输出差为 \(3/8\)。单看边缘时，取 \(L=1/2\) 已通过无例外检验。实际联合格则在该 \(L\) 下至少需要 \(1/12\) 例外。

先令例外为零，设两非对角格质量均为 \(x\)，两个同历史格各为 \(m=1/2-x\)。总输出差给出 \(3/8\le2Lx\)。第二臂历史 1 的成功质量减去第一臂历史 0 的成功质量也等于 \(3/8\)。这项差由格 \((0,1)\) 的同格概率差，加上第二臂格 \((1,1)\) 成功质量与减去第一臂 \((0,0)\) 成功质量，因此至多 \(Lx+m\)。对 \(0<L<1\) 联合两界可得 \(L\ge3/5\)。当 \(L=0\) 时第一项已经矛盾。以 \(1/16\) 为单位取总配对格 \(\bigl(\begin{smallmatrix}3&5\\5&3\end{smallmatrix}\bigr)\)，第一臂格内成功数 \(\bigl(\begin{smallmatrix}0&1\\0&3\end{smallmatrix}\bigr)\)，第二臂为 \(\bigl(\begin{smallmatrix}0&4\\3&3\end{smallmatrix}\bigr)\)，达到 \(L=3/5\) 且无例外。

取 \(L=1/2\) 并记例外总质量为 \(E\)，各格例外质量为 \(b_{ij}\)，\(b_{\rm diag}=b_{00}+b_{11}\)。用每格干净及例外各自的上限替换，得到
\[
3/8\le x+(b_{01}+b_{10})/2+b_{\rm diag},\qquad
3/8\le 1/2-x/2+b_{01}/2.
\]
第二式给 \(x\le1/4+b_{01}\)，代入第一式得
\[
1/8\le 3b_{01}/2+b_{10}/2+b_{\rm diag}\le 3E/2.
\]
所以下界 \(E\ge1/12\)。以 \(1/48\) 为单位，用总格 \(\bigl(\begin{smallmatrix}8&16\\16&8\end{smallmatrix}\bigr)\)，两臂格内成功量分别 \(\bigl(\begin{smallmatrix}0&3\\1&8\end{smallmatrix}\bigr)\) 与 \(\bigl(\begin{smallmatrix}0&13\\9&8\end{smallmatrix}\bigr)\)。在 \((0,1)\) 内留出 4 个单位例外，例外第一臂全失败、第二臂全成功。逐格核对后下界可达。

## 复算与应用

用 SciPy 1.17.0 在仓库根目录运行 `python3 -E /path/to/verify_joint_history.py`。以下代码计算四个斜率点，另独立用有理数核对两项达到下界的见证。八张新生成的二元表与现有排除计算器作同值极限的交叉检查。所有数值为合成证据。下一经验包检查公开装置能否提供同试次实际历史和后续输出，校准仍按独立来源登记。

~~~python
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_mediator_exclusion import sharp_exception


def minimal_exception(left, right, cost):
    """left/right are joint history/output tables. Each column is Y=0 or Y=1."""
    n, m = len(left), len(right)
    # For each status and history pair, record its mass and two success masses.
    shape = (2, 3, n, m)
    basis = np.eye(np.prod(shape)).reshape(*shape, -1)
    mass, first, second = (basis[:, index] for index in range(3))
    pooled, success0, success1 = mass.sum(axis=0), first.sum(axis=0), second.sum(axis=0)
    equality = np.concatenate((pooled.sum(axis=1), pooled.sum(axis=0),
                               success0.sum(axis=1), success1.sum(axis=0)))
    targets = [*[sum(row) for row in left], *[sum(row) for row in right],
               *[row[1] for row in left], *[row[1] for row in right]]
    inequalities = []
    for flag, i, j in product(range(2), range(n), range(m)):
        amount = mass[flag, i, j]
        a, b = first[flag, i, j], second[flag, i, j]
        inequalities.extend((a - amount, b - amount))
        if flag == 0:
            allowance = float(cost[i][j]) * amount
            inequalities.extend((a - b - allowance, b - a - allowance))
    objective = mass[1].sum(axis=(0, 1))
    result = linprog(objective, A_ub=inequalities, b_ub=[0.] * len(inequalities),
                     A_eq=equality, b_eq=targets, method="highs")
    assert result.success, result.message
    return result.fun


left = [(F(7, 16), F(1, 16)), (F(5, 16), F(3, 16))]
right = [(F(5, 16), F(3, 16)), (F(1, 16), F(7, 16))]

for slope, expected in [(0, F(3, 8)), (F(1, 2), F(1, 12)),
                        (F(3, 5), 0), (1, 0)]:
    cost = [[0, slope], [slope, 0]]
    assert abs(float(expected) - minimal_exception(left, right, cost)) < 1e-9
    print("Slope", slope, "minimum exceptional mass", expected)

# Verify exact certificates in units of 1/16 and 1/48.
witnesses = [
    (16, F(3, 5), [[0, 0], [0, 0]], [[3, 5], [5, 3]],
     [[0, 1], [0, 3]], [[0, 4], [3, 3]]),
    (48, F(1, 2), [[0, 4], [0, 0]], [[8, 16], [16, 8]],
     [[0, 3], [1, 8]], [[0, 13], [9, 8]]),
]
for scale, slope, bad, total, a, b in witnesses:
    expected_bad = 4 if scale == 48 else 0
    assert sum(map(sum, bad)) == expected_bad
    for i, j in product(range(2), repeat=2):
        clean = total[i][j] - bad[i][j]
        clean_a = a[i][j]
        clean_b = b[i][j] - bad[i][j]
        assert 0 <= clean_a <= clean and 0 <= clean_b <= clean
        assert abs(clean_b - clean_a) <= (slope if i != j else 0) * clean
    for i in range(2):
        assert F(sum(total[i]), scale) == sum(left[i])
        assert F(sum(row[i] for row in total), scale) == sum(right[i])
        assert F(sum(a[i]), scale) == left[i][1]
        assert F(sum(row[i] for row in b), scale) == right[i][1]

rng = Random(138139)
for _ in range(8):
    arms = [[0] * 4 for _ in range(2)]
    for arm in arms:
        for _ in range(12):
            arm[rng.randrange(4)] += 1
    laws = [[F(n, 12) for n in arm] for arm in arms]
    cells = [(law[:2], law[2:]) for law in laws]
    actual = minimal_exception(*cells, [[0, 1], [1, 0]])
    assert abs(actual - float(sharp_exception(laws)[0])) < 1e-9
print("Exact joint witnesses and eight reductions to the binary exclusion checker passed.")
~~~
