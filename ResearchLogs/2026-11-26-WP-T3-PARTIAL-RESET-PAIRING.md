# 目标 3 · 部分真实复位配对怎样收紧历史界

从 `eb0b18b` 接续。普通随机分配只给两臂实际历史边缘；经校准的复位对照可为一部分共同试次提供两臂历史。以下核验实际配对的覆盖和复位误差如何改变纯中介均值判据。输出不一致率的噪声条件仍独立登记。[未知历史配对](2026-11-26-WP-T3-HISTORY-COUPLING-BUDGET.md) · [配对输出](2026-11-26-WP-T3-PAIRED-OUTCOME-NOISE.md)

## 已核验的历史对

设两臂历史边缘为 \(P_0,P_1\)，审计出的目标总体子联结为 \(A\)，其质量为 \(a\)。\(A\) 的行列边缘分别不超过 \(P_0,P_1\)。每个入审试次的两条历史须来自同一潜在类型，且审计质量按目标总体权重计算。即使只有部分背景进入审计，也可保留在 \(A\) 内，不向审计外推广其归一化配对率。

令 \(g,b\) 为干净和例外的历史配对质量。两者总和须具有目标边缘且覆盖 \(A\)，\(\sum b\le e\) 是独立总例外预算。对于历史对成本 \(c_{ij}=\min(1,Ld(i,j))\)，最紧均值绝对差上界为
\[
 \max \sum_{ij}(c_{ij}g_{ij}+b_{ij})
 \quad\text{满足}\quad
 g,b\ge0,\quad g+b\ge A,\quad
 (g+b)\text{ 的边缘为 }P_0,P_1,\quad\sum b\le e.
\]
必要性把带审计标识的真实联结投影到这些约束，再对每个历史对使用相关成本。充分性取任何可行联结，用 \(A\) 标记其中的审计质量。按每格比例在干净和例外间分配审计标识即可，除非另有审计内的独立风险约束。干净类型在该历史对上可达到概率差 \(c_{ij}\)，其余类型可达 1，全部同符号。若只监测总体例外率，审计内和审计外共用一份预算。固定总联结且无其他限制时，可先在成本低的格使用例外预算。\(a=0\) 恢复未知配对，\(a=1\) 则固定整个配对。

等价地，从目标边缘减掉 \(A\) 的对应行列，剩余质量 \(1-a\) 再配对。审计的两边边缘恰好都等于目标的边缘比例，也不能推出目标个体配对率与审计相同。

## 复位校准与精确反例

审计若只给出一个配对估计 \(\widehat Q\)，经独立校准的真实子联结条件分布距它至多为 \(\delta\)（总变差），则在上式连同 \(A\) 一起优化。约束是
\[
 \sum_{ij}A_{ij}=a,\qquad \tfrac12\sum_{ij}|A_{ij}-a\widehat Q_{ij}|\le a\delta .
\]
逐格绝对值可线性化。此优化在仅给这些校准条件时仍是锐的。若知道审计内各首臂历史质量并有条件复位误差，可逐行施加总变差界。如果复位改变的是响应而历史记录正确，需另定每臂响应漂移，校准后加到相应干净代价，再截到 1。总变差约束的可行集若为空，应检查校准和边缘是否可共同成立。

二元历史两边均均匀，异值成本为 1，同值为 0。若精确审计了一半目标且都配到 \((0,0)\)，其余被边缘迫为 \((1,1)\)。上界从 1 降到 \(e\)。若仅知道这半份审计的条件配对误差至多 \(\delta\)，真实配对的 \((0,0)\) 质量至少为 \((1-\delta)/2\)。因两边均匀，同样多的质量必在 \((1,1)\)。总异值质量至多 \(\delta\)，并可达。例外放在同值格后，最紧上界为 \(\min(1,e+\delta)\)。仅把 \(a\delta\) 加到原界会过低，因为审计误差也改变剩余边缘及其可行配对。

另取目标一半均匀同值配对、一半均匀异值配对，审计仅覆盖同值组。两组历史边缘仍完全相同，若错误外推同值配对到全体，就会把允许的 \(1/2\) 纯中介率差判作冲突。保留审计的实际质量则给出正确预算。

## 随机顺序与复位是两个条件

令二元初始类型 \(U\) 均匀，未受前次执行影响的历史为 \(H_z(U)=U\mathbin{\rm xor}z\)。若第二轮由于残留总复制第一轮历史，则随机执行 \(0\to1\) 或 \(1\to0\) 都会产出看似同值的观察配对，同时保留两边均匀的边缘。真实无残留的潜在配对却全部异值，纯中介 \(q_U(h)=\mathbf1_{h\ne U}\) 可以达到率差 1。随机顺序本身无法核验 \(A\) 的同类型有效性。需要独立校准复位、保存执行顺序和残留违例，才能把这些记录用于共同目标配对。

## 复验

用 Python 3 和 SciPy 1.17.0 执行下列代码。它分开保留审计质量、总体例外和可漂移配对，核对四个固定覆盖算例、81 个误差与例外界组合，以及两种随机顺序下的残留反例。例子均为合成。下一项将随机顺序的第一期与第二期单独记账，明示无法复位时还能识别什么。

~~~python
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog


def robust_budget(left, right, cost, reference, audit_mass, tv, exception):
    """Largest allowed mean gap under a measured (possibly approximate) subcoupling."""
    n, m = len(left), len(right)
    basis = np.eye(4 * n * m).reshape(4, n, m, -1)
    clean, bad, audited, wiggle = basis
    total = clean + bad
    equality = np.concatenate((total.sum(axis=1), total.sum(axis=0),
                               audited.sum(axis=(0, 1))[None, :]))
    targets = [*left, *right, audit_mass]
    upper = [bad.sum(axis=(0, 1)), wiggle.sum(axis=(0, 1))]
    limits = [exception, 2 * audit_mass * tv]
    for i in range(n):
        for j in range(m):
            upper.extend((audited[i, j] - total[i, j],
                          audited[i, j] - wiggle[i, j],
                          -audited[i, j] - wiggle[i, j]))
            nominal = audit_mass * reference[i][j]
            limits.extend((0, nominal, -nominal))
    objective = -(clean * np.asarray(cost)[:, :, None] + bad).sum(axis=(0, 1))
    result = linprog(objective, A_eq=equality, b_eq=targets, A_ub=upper, b_ub=limits, method="highs")
    assert result.success, result.message
    return -result.fun


uniform = [0.5, 0.5]
distance = [[0, 1], [1, 0]]
only_00 = [[1, 0], [0, 0]]
diagonal = [[0.5, 0], [0, 0.5]]
assert robust_budget(uniform, uniform, distance, only_00, 0, 0, 0) == 1
assert robust_budget(uniform, uniform, distance, only_00, 0.5, 0, 0.25) == 0.25
assert robust_budget(uniform, uniform, distance, diagonal, 0.5, 0, 0) == 0.5
assert robust_budget(uniform, uniform, distance, diagonal, 1, 0, 0) == 0

for tv in [F(i, 8) for i in range(9)]:
    for exception in [F(i, 8) for i in range(9)]:
        actual = robust_budget(uniform, uniform, distance, only_00, 0.5, float(tv), float(exception))
        assert abs(actual - float(min(1, tv + exception))) < 1e-9

# Carryover can make crossover histories agree under both orders.
for order in ((0, 1), (1, 0)):
    true_pairs, apparent_pairs = [], []
    for unit in (0, 1):
        true = (unit, unit ^ 1)
        first = true[order[0]]
        true_pairs.append(true)
        apparent_pairs.append((first, first))
    assert sorted(apparent_pairs) == [(0, 0), (1, 1)]
    assert true_pairs == [(0, 1), (1, 0)]
print("Four coverage witnesses, 81 TV/exception budgets and both carryover orders passed.")
~~~
