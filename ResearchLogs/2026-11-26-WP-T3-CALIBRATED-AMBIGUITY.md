# 目标 3 · 保留仪器切点附近的可行中介值

从 `c74e75d` 接续。增加状态分辨率只有在实际读入足够准确时才可与粗分模型比较。本包将切点附近的读数作为允许集合，给出误读容差与最少例外率。它要求独立校准与同试次结果读出，并延续完整分配分母。[中介分辨率](2026-11-26-WP-T3-REFINED-MEDIATOR.md)

## 校准输入与判据

独立真值校准给出在每臂 \(z\) 中 \(|V-R|\le\delta\) 的覆盖，其中 \(V\) 为实际状态、\(R\) 为设备读数。保留由校准定界的例外比例 \(\alpha_z\) 以及它的置信覆盖。细分二值格在 \(V\ge t\) 时取 1。若 \(R+\delta<t\)，允许集合 \(B=\{0\}\)。若 \(R-\delta\ge t\)，则 \(B=\{1\}\)。其余读数在 \([t-\delta,t+\delta)\)，保留 \(B=\{0,1\}\)。实际状态的候选集来自仪器条件，输出 \(Y\) 单独读入。

若直接用 \(R\) 二分，第 \(z\) 臂的误标率至多为 \(\rho_z=P_z(t-\delta\le R<t+\delta)+\alpha_z\)，可截到 1。记 \(D_{\rm actual}\) 和 \(D_{\rm read}\) 分别为真实分箱及读数分箱的锐界。两者差的绝对值至多为 \(\min(1,\sum_z\rho_z)\)。证明选一边的最优联结，按每臂实际与读数成对的校准分布，用条件抽样加上另一边的记录。原联结保留，任一臂改变的概率由误读率之和所界。冲突指示只有在该事件上可变。互换两边得绝对界。此界可达，例如两臂真实中介依序固定为 0 和 1、各自输出与中介相同，把第二臂的 \(\rho\) 质量错标到 0，观测锐界从零升为 \(\rho\)。

若保存 \((B,Y)\)，可以计算更细的排除界。令 \(q_z(B,y)\) 为观测单元的概率。候选函数 \(f\) 与观测 \((B,y)\) 相容，当且仅当存在 \(b\in B\) 使 \(f(b)=y\)。对函数集合 \(A\)，第 \(z\) 臂的容量取所有与 \(A\) 任一函数相容的观测质量之和。仍用上一包的流量分配和全臂联结证明。分到某函数的观测选择使其相容的实际标签，剩下记录可选择任一允许标签。这给出所有容许总体联结与细分真值下的**最少例外率**。若允许集合校准另有失败预算，用上面独立估计的 \(\sum_z\alpha_z\) 加入例外上界。抽样需对观测质量和校准同时计入不确定性。[全臂容量证明](2026-11-26-WP-T3-RESPONSE-TYPE-COUPLING.md)

这个总体界可以拆分同一种观测类别的质量。若需逐个补全不可分割的样本记录，得额外满足每臂计数格点。比如两组各有两次记录，第一组为 \(01,11\)，第二组为 \(00,10\)，第三组只有一个中介不定而输出 0 的观测。按总体质量拆分第三组可实现零例外。若该条记录必须选一个实际中介，无论选哪一个，例外下界都为 \(1/2\)。

## 保留已知结果的实算

六格顺序是 \(00,01,10,11,?0,?1\)。问号只标记中介，两种读数都可接受，输出按原记录保留。

| 臂 | 六格计数 | 样本数 |
| --- | --- | --- |
| 0 | \((1,2,1,0,0,0)\) | 4 |
| 1 | \((2,0,0,2,0,0)\) | 4 |
| 2 | \((1,0,1,0,1,1)\) | 4 |

令 \(w_{ab}\) 表示函数在中介 0 和 1 依序输出 \(a,b\) 的干净质量。第 0 臂给 \(w_{00}+w_{01}\le 2/4\)，第 1 臂给 \(w_{10}=0\)，第 2 臂给 \(w_{11}\le 1/4\)。因此例外至少 \(1/4\)。四个等质量全臂记录 \((00,00,00)\)、\((10,00,10)\)、\((01,11,01)\)、\((01,11,10)\) 合法，最后一个是唯一例外。只给第 2 臂四格各自区间会允许 \((1,1,1,1)/4\)，放大输出 1 的比例到 \(1/2\)。把最后一项换为 \((01,11,11)\)，粗放的区间检验即允许零例外。这一差异由保持原输出列消除。二值中介只有一种真正模糊集，保留每个输出的总质量及已知格下界，就约束了该列的模糊质量分配。

## 可复算检查和续接

`--ambiguous` 接受二值观测的六格概率，命令输出总体锐界。[计算器](../scripts/check_mediator_exclusion.py)

~~~bash
printf '%s\n' '[["1/4","1/2","1/4",0,0,0],["1/2",0,0,"1/2",0,0],["1/4",0,"1/4",0,"1/4","1/4"]]' |
  python3 -E scripts/check_mediator_exclusion.py --ambiguous
~~~

将下段保存为 `ambiguity-check.py`，从仓库根目录运行 `python3 -E /path/to/ambiguity-check.py`。复算最少例外、独立穷举和分母不同的整数反例。48 张固定种子表上，将全部观测直接配成全臂记录并枚举可能函数，所得整数界与容量程序相符。本包仍是数学核验。下一步以独立组装的装置档案验证能否在同一时钟构成 \((R,V,Y)\) 或其事前界定的校准对子。

~~~python
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_mediator_exclusion import sharp_ambiguous_exception, sharp_exception, sharp_exception_intervals


def admissible_clean(records):
    for f0, f1 in product(range(2), repeat=2):
        function = (f0, f1)
        if all(any(function[m] == cell % 2
                   for m in ((cell // 2,) if cell < 4 else (0, 1))) for cell in records):
            return True
    return False


def joint_integer_replay(arms):
    expanded = [tuple(i for i, n in enumerate(arm) for _ in range(n)) for arm in arms]
    return min(
        sum(not admissible_clean(record) for record in zip(expanded[0], *other_arms))
        for other_arms in product(*(set(permutations(arm)) for arm in expanded[1:]))
    )


rows = [(1, 2, 1, 0, 0, 0), (2, 0, 0, 2, 0, 0), (1, 0, 1, 0, 1, 1)]
probabilities = [[F(n, 4) for n in row] for row in rows]
boxes = [(row[:4], [n + row[4 + i % 2] for i, n in enumerate(row[:4])])
         for row in probabilities]
assert sharp_ambiguous_exception(probabilities)[0] == F(1, 4)
assert joint_integer_replay(rows) == 1
assert sharp_exception_intervals(boxes)[0] == 0
print("Retaining admissible sets / per-cell interval relaxation:", F(1, 4), 0)

rng = Random(138)
for k in (2, 3):
    for _ in range(24):
        counts = [[0] * 6 for _ in range(k)]
        for arm in counts:
            for _ in range(4):
                arm[rng.randrange(6)] += 1
        probabilities = [[F(n, 4) for n in row] for row in counts]
        expected = joint_integer_replay(counts)
        assert sharp_ambiguous_exception(probabilities)[0] == F(expected, 4)
print("48 direct full-record integer-coupling comparisons passed.")

unequal = [[0, F(1, 2), 0, F(1, 2), 0, 0],
           [F(1, 2), 0, F(1, 2), 0, 0, 0],
           [0, 0, 0, 0, 1, 0]]
assert sharp_ambiguous_exception(unequal)[0] == 0
for singleton in ([1, 0, 0, 0], [0, 0, 1, 0]):
    assert sharp_exception([unequal[0][:4], unequal[1][:4], singleton])[0] == F(1, 2)
print("Unequal arm denominators: fractional 0, indivisible 1/2.")
~~~
