# 目标 3 · 任意多个请求臂的最少例外率

从 `0bf69a1` 接续。T136 说明逐对相容会漏掉跨臂冲突。本包给出全部臂的精确计算。它回答一个限定问题：给定共同总体的各臂实际中介与读出联合律，最少要有多大比例的潜在试次偏离纯中介返回？所有概率都是总体量，有限样本先要处理抽样与缺失。物理层级和干预隔离仍由独立测量决定。[三臂判据与反例](2026-11-26-WP-T3-THREE-ARM-EXCLUSION.md)

## 假设与锐界

请求臂集合 \(Z\)、中介值集合 \(M\) 和输出值集合 \(Y\) 都有限非空。每臂已知 \(C=M\times Y\) 上的概率 \(p_z\)。这些概率来自同一潜在类型总体，干净试次共享该类型自己的返回函数 \(f:M\to Y\)。允许任意异质性、写入失效以及中介值在各臂的任意依赖。例外类型不受排除限制。令 \(F=Y^M\)，\(N(A)\) 为 \(A\subseteq F\) 内所有函数图的并集。

\[
 W_* = \max \left\{\sum_{f\in F} w_f:\quad w_f\ge 0,\quad
  \sum_{f\in A}w_f\le\min_{z\in Z}\,p_z(N(A))\quad(A\subseteq F)\right\}.
\]

**最少例外率恰为 \(1-W_*\)。** 该线性规划的可行集包含零向量，取全体函数得到权重之和至多 1，因此最优值可取到。

必要性。任取一个跨臂联结，给每个符合纯中介返回的类型选一个能扩展其已记录值的函数。对每一函数 \(f\) 汇总类型质量 \(w_f\)。记入 \(A\) 的所有质量在每个臂的记录都落在 \(N(A)\) 内，所以必有上述不等式。任何联结的干净质量因而至多为 \(W_*\)。

充分性。固定任意允许的 \(w\) 和一臂 \(z\)，记 \(W=\sum_f w_f\)。构造有限流网络，从源到每个函数的容量为 \(w_f\)，函数到其图上各格的容量为 1，各格到汇的容量为 \(p_z(c)\)。若割跨越函数到格的边，容量至少为 \(1\ge W\)。否则，令 \(A\) 为源侧的函数，则 \(N(A)\) 的格都必须留在源侧，割容量至少为 \(W-w(A)+p_z(N(A))\ge W\)。源端割为 \(W\)，最大流从而实现每个 \(w_f\) 在该臂相容格中的分配。各臂在每个正质量函数下可各自归一化后取乘积分布，再乘回 \(w_f\) 汇总。零质量函数略过。每臂剩余质量同为 \(1-W\)，正剩余时用同样的乘积构造联结，零剩余时取零测度。于是存在干净质量至少为 \(W\) 的全臂联结。取最优 \(W_*\)，必要性保证两边相等。

给定独立校准的例外上界 \(e\)，纯中介模型与总体四格相容的充要条件是 \(1-W_*\le e\)。输出不变的同层对照所需最少例外率为 \(\max_z P_z(Y=1)-\min_z P_z(Y=1)\)（二值输出）。同一个均匀潜变量按各臂输出率阈值产生 \(Y\)，只有最大和最小阈值之间的区间会出现不同输出，臂内再按 \(Y\) 补出 \(M\)。任意联结在最大和最小输出率两臂的差又给出同一必要下界。两项约束可比较，但物理层级归因仍依赖试验设计。

## 二值接口的实算

二值情况下函数只有四个，\(f_{ab}(0)=a,f_{ab}(1)=b\)。算法保留真正限制函数权重的邻域容量。覆盖全部格的约束已由非负性和总质量至多 1 保证，省去这些约束。按有理数枚举可行顶点。增加请求臂只会收紧容量，所需最少例外率不会下降。

| 确定性复验 | 锐界 |
| --- | --- |
| T136 的三臂反例 | \(1/2\) |
| 三臂全为正的联合格 \((2,6,2,2)/12,(5,1,1,5)/12,(5,1,5,1)/12\) | \(1/6\) |
| 固定中介而两臂输出相反 | \(1\) |
| 一臂 | \(0\) |

全正表上，每个臂对的最少例外率仍为零。只用单函数容量，允许四个函数权重取 \((4,4,2,2)/12\)，总质量为 1。加入集合 \(\{f_{00},f_{01}\}\) 后，第一臂限制其权重和至多 \(6/12\)。第二臂限制 \(w_{10}\le 2/12\)，第三臂限制 \(w_{11}\le 2/12\)，所以 \(W_*\le 10/12\)。权重 \((3,3,2,2)/12\) 满足全部约束，达到该上界。复核还构造了九个加权三元组的独立联结见证。

## 复算和关系边界

输入四格顺序为 \(00,01,10,11\)，接受整数、精确小数和分数字符串。输出例外质量及达到最优值的一组干净函数权重。[有理数计算器](../scripts/check_mediator_exclusion.py)

~~~bash
printf '%s\n' '[["1/2",0,0,"1/2"],["1/2",0,"1/2",0],[0,"1/2","1/2",0]]' |
  python3 -E scripts/check_mediator_exclusion.py
~~~

把下面的 Python 保存为 `solver-check.py`。在仓库根目录使用 SciPy 1.17.0 运行 `python3 -E /path/to/solver-check.py`。核验用的是另一套全联结线性规划，把每个完整臂元组直接当作变量，覆盖四个精确见证和 32 张固定种子生成的两至五臂表。独立 LP 的数值结果与有理数输出相符。锐性来自上面的有限流量证明。本包完成数学边界及工具，现实数据的核查仍单独登记。

~~~python
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_mediator_exclusion import sharp_exception

cells = tuple(product(range(2), repeat=2))

def full_joint_check(arms):
    tuples = tuple(product(*[tuple(i for i, p in enumerate(arm) if p) for arm in arms]))
    cost = [
        any(cells[a][0] == cells[b][0] and cells[a][1] != cells[b][1]
            for a, b in combinations(t, 2))
        for t in tuples
    ]
    marginal_constraints = [
        [int(t[z] == i) for t in tuples]
        for z in range(len(arms)) for i in range(4)
    ]
    marginal_targets = [float(p) for arm in arms for p in arm]
    solved = linprog(cost, A_eq=marginal_constraints, b_eq=marginal_targets, method="highs")
    assert solved.success, solved.message
    return solved.fun

examples = [(2, [(1, 0, 0, 1), (1, 0, 1, 0), (0, 1, 1, 0)], F(1, 2)),
            (12, [(2, 6, 2, 2), (5, 1, 1, 5), (5, 1, 5, 1)], F(1, 6)),
            (1, [(1, 0, 0, 0), (0, 1, 0, 0)], F(1)),
            (8, [(1, 2, 3, 2)], F(0))]
for denom, counts, expected in examples:
    arms = [[F(n, denom) for n in arm] for arm in counts]
    actual, weights = sharp_exception(arms)
    assert actual == expected
    print("Exact:", actual, "weights:", *weights)
    assert abs(float(actual) - full_joint_check(arms)) < 1e-9

generator = Random(135136)
for k in (2, 3, 4, 5):
    for _ in range(8):
        counts = [[0] * 4 for _ in range(k)]
        for arm in counts:
            for _ in range(12):
                arm[generator.randrange(4)] += 1
        arms = [[F(n, 12) for n in arm] for arm in counts]
        actual, _ = sharp_exception(arms)
        assert abs(float(actual) - full_joint_check(arms)) < 1e-9
print("32 independent full-coupling LP comparisons passed.")
~~~

## 下一步

有限样本中的单格计数和缺失会让 \(p_z\) 落在一组可行表内。下一包要检验能否在这一范围内取到最有利于纯中介解释的共同联结，然后才与独立监测的上界比较。既有两臂和三臂算例仅作边界复验。
