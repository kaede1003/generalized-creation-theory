# 目标 3 · 联合记录残缺时的最少例外率

从 `f5bde57` 接续。上一包给出联合表已知时的最少例外率。实际分配后可能丢失中介或输出，直接删掉缺失试次会改变各臂总体。本包给出同时考虑全部允许联合表的锐界，以及会改变模型判决的缺失反例。[精确联合表的边界](2026-11-26-WP-T3-RESPONSE-TYPE-COUPLING.md)

## 区间约束的锐界

第 \(z\) 臂每格 \(c\) 的概率有下界 \(l_z(c)\) 和上界 \(u_z(c)\)。每臂都满足 \(0\le l_z\le u_z\le 1\)、\(\sum l_z\le 1\le \sum u_z\)。各臂可在各自区间内填补，并满足概率和为 1。若有格之间或臂之间额外约束，本包可作为放宽后的保守判据。沿用上一包的函数集合 \(F\)、函数权重 \(w_f\) 和图邻域 \(N(A)\)。将所有臂的容量限制改为

\[
\sum_{f\in A}w_f\le
\min_z\min\left\{\sum_{c\in N(A)}u_z(c),\
                     1-\sum_{c\notin N(A)}l_z(c)\right\}.
\]

在这些约束下最大化干净质量 \(W=\sum_f w_f\)。**在区间允许的所有联合表和联结中，最少例外率恰为 \(1-\max W\)。** 固定精确联合表等于令每格上下界相同。

必要性。邻域概率不超过邻域上界和，也不超过 1 减去补集下界和。上一包的函数容量约束遂给出两个上界。

充分性。固定一臂，简记 \(L=\sum l, U=\sum u\)。将格 \(c\) 拆成必须填满的容量 \(l(c)\) 与可保留的容量 \(u(c)-l(c)\)。一个真实函数能使用其邻域格的两份容量。再加入质量 \(1-W\) 的补全类型，可填任意格，两份容量均可用。加入质量 \(U-1\) 的弃置类型，只能占用可保留容量。供给和容量均为 \(U\)，所以只须检查上一包的有限加权 Hall 条件。只取真实函数 \(A\) 时，限制恰为 \(w(A)\le u(N(A))\)。再加入弃置类型时，邻域质量为 \(U-L+l(N(A))\)，等价于 \(w(A)\le 1-l(C\setminus N(A))\)。含补全类型的任意集合可使用全部容量，条件自动成立。因此可以填满各格的两份容量。移去弃置质量后，留下的各格概率在原区间内且和为 1，并包含同样的真实函数权重。每臂可用相同权重独立填补，再像上一包一样将同函数质量相联，得到允许的全臂联合表和至少 \(W\) 的干净质量。零质量配额无需归一化。必要性使最优时达到等号。

若每臂 \(n_z\) 次完整分配中有 \(m_z\) 次的联合格完全未知，已知某格计数为 \(k_z(c)\)，可用 \([k_z(c)/n_z,(k_z(c)+m_z)/n_z]\) 覆盖经验表的所有整数填法。区间锐性对总体联合律成立，逐条补全不可分割的试次还需计数格点约束。此时不缩小已知分母。若只缺一项而另一项已独立确认，可把允许的未知格再限制到相应行或列。本包的简化区间若忽略这些限制，只会使拒绝更保守。有总体抽样时应进一步构造同时有效的概率区间，并处理实验独立单位、聚类和各臂设计权重。只有在区间内最有利于纯中介的解释也需超过独立监测的 \(e\) 上界时，才在相应覆盖水平上排除这组假设。

## 缺失足以改变判决的见证

每臂随机分配 12 个类型，四格依 \(00,01,10,11\) 记数。每臂缺一个联合格。

| 请求臂 | 四格已知计数 | 未知 |
| --- | --- | --- |
| 0 | \((1,7,1,2)\) | 1 |
| 1 | \((4,1,1,5)\) | 1 |
| 2 | \((4,1,5,1)\) | 1 |

删缺失后按 11 归一化，计算得到至少 \(3/11\) 例外。保留每臂 12 次分配，区间算法得到锐界 \(1/12\)。上界证书把函数分成 \(\{f_{00},f_{01}\},\{f_{10}\},\{f_{11}\}\)，分别使用第 0、1、2 臂的容量，三项至多为 \(5/12,3/12,3/12\)，合计干净权重至多 \(11/12\)。未解记录依序补到 \(10,10,01\) 时，函数权重 \((2,3,3,3)/12\) 达到此上界。合成阈值 \(e=1/6\) 下，删缺失会排除模型，但保留记录后仍存在可行填法。64 种离散填法中最坏的最少例外率为 \(1/3\)，故此例也无法肯定真实填法会通过校准阈值。

## 实现与复算

原有精确输入命令无需改动。新增 `--intervals` 接收每臂一对上下界行。以下命令可复算固定见证。[计算器](../scripts/check_mediator_exclusion.py)

~~~bash
python3 -E scripts/check_mediator_exclusion.py --intervals <<'JSON'
[
  [["1/12","7/12","1/12","2/12"],["2/12","8/12","2/12","3/12"]],
  [["4/12","1/12","1/12","5/12"],["5/12","2/12","2/12","6/12"]],
  [["4/12","1/12","5/12","1/12"],["5/12","2/12","6/12","2/12"]]
]
JSON
~~~

将下面的代码保存为 `interval-check.py`，在仓库根目录用 SciPy 1.17.0 运行 `python3 -E /path/to/interval-check.py`。它枚举 64 种离散填法，并用把完整臂元组当作变量的独立线性规划，复验固定见证和另 20 组单臂至四臂的区间表。独立人工复核检查了分割容量证明与固定见证。以上是数学和算法核验。

~~~python
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

from scipy.optimize import linprog

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_mediator_exclusion import sharp_exception, sharp_exception_intervals

cells = tuple(product(range(2), repeat=2))

def full_joint_check(bounds):
    tuples = tuple(product(range(4), repeat=len(bounds)))
    cost = [
        any(cells[a][0] == cells[b][0] and cells[a][1] != cells[b][1]
            for a, b in combinations(t, 2))
        for t in tuples
    ]
    inequalities, limits = [], []
    for z, (lo, hi) in enumerate(bounds):
        for i in range(4):
            cell_row = [int(t[z] == i) for t in tuples]
            inequalities.extend((cell_row, [-a for a in cell_row]))
            limits.extend((float(hi[i]), -float(lo[i])))
    solved = linprog(cost, A_ub=inequalities, b_ub=limits,
                     A_eq=[[1] * len(tuples)], b_eq=[1], method="highs")
    assert solved.success, solved.message
    return solved.fun

observed = [(1, 7, 1, 2), (4, 1, 1, 5), (4, 1, 5, 1)]
bounds = [([F(n, 12) for n in row], [F(n + 1, 12) for n in row]) for row in observed]
observed_only = [tuple(F(n, 11) for n in row) for row in observed]
assert sharp_exception(observed_only)[0] == F(3, 11)
assert sharp_exception_intervals(bounds)[0] == F(1, 12)
assert abs(full_joint_check(bounds) - 1 / 12) < 1e-9

# Enumeration checks all ways to assign one missing row per arm.
completion_scores = []
for placed in product(range(4), repeat=len(observed)):
    completed = [
        tuple(F(n + (i == slot), 12) for i, n in enumerate(row))
        for row, slot in zip(observed, placed)
    ]
    completion_scores.append(sharp_exception(completed)[0])
assert min(completion_scores) == F(1, 12) and max(completion_scores) == F(1, 3)
print("Available, sharp interval minimum, worst discrete completion:", F(3, 11), min(completion_scores), max(completion_scores))

generator = Random(136137)
for k in (1, 2, 3, 4):
    for _ in range(5):
        counts = [[0] * 4 for _ in range(k)]
        for arm in counts:
            for _ in range(12):
                arm[generator.randrange(4)] += 1
        bounds = [
            ([F(max(0, n - generator.randrange(4)), 12) for n in arm],
             [F(min(12, n + generator.randrange(4)), 12) for n in arm])
            for arm in counts
        ]
        actual, _ = sharp_exception_intervals(bounds)
        assert abs(float(actual) - full_joint_check(bounds)) < 1e-9
print("20 independent interval-coupling LP comparisons passed.")
~~~

## 下一步

将全分配分母和有效字段规则应用于新取得的三臂观测。先复算字段覆盖，标记独立读出和随机化范围，再用区间界比较完整记录与删缺失时的变化。物理实验需要另有隔离和旁路监测方可作机制判决。
