# 目标 3 · 配对输出差异与测量噪声

从 `31ff228` 接续。分配前背景只约束试次怎样配对。同一装置若可复位并先后走两条路线，可能额外记录实际历史和输出的配对。这里先检查配对后的输出异同提出了比均值更强的哪类假设。[分配前背景](2026-11-26-WP-T3-PREASSIGNMENT-STRATA.md)

## 同一潜在类型内的三个判据

固定经复位核验的同一潜在类型和两条历史，记二值后续输出概率为 \(p,q\)，差 \(d=q-p\)，均值中点 \(m=(p+q)/2\)。纯历史响应和校准若给出 \(|d|\le c\)，指的是概率差。记两条路线输出不相同的概率为 \(D_t\)。干净类型在配对中可另有两臂噪声的依赖结构。

- **依赖任意。** 共同为 1 的质量介于 \(\max(0,p+q-1)\) 与 \(\min(p,q)\)，因此 \(|d|\le D_t\le\min(p+q,2-p-q)\)，两界可达。只知道 \(c\) 时，即使 \(c=0\)，也可取 \(p=q=1/2\) 使差异率从 0 到 1。
- **条件独立。** 逐类型才有 \(D_t=p(1-q)+(1-p)q=2m(1-m)+d^2/2\)，上界为 \((1+c^2)/2\)。取 \(p=(1-c)/2,q=(1+c)/2\) 达界。各类型 \(c_t\) 不同时，按同一试次律取上界的平均。例外类型可用上界 1。Lean 核验独立公式的点态上界。
- **共用同一阈值噪声。** 若两次都是用同一个受控均匀数与各自概率比较，则 \(D_t=|d|\le c\)。这是另一个可由实验装置设定或校验的条件，不能由复位替代。

带符号的输出率差 \(P(01)-P(10)\) 一直等于 \(E(q-p)\)，不依赖如何拼两次随机噪声。对不同类型可能互相抵消的风险，应保留分配前可审计背景。只用不一致率拒绝共同概率函数，会引入一个额外噪声假设。

## 已知总体输出率时的锐性

若独立噪声已在类型内验证，且每类共用同一个代价上界 \(0\le c\le1\)，令 \(\bar m=(\mu_0+\mu_1)/2\)、\(\Delta=\mu_1-\mu_0\)、\(r=\min(c,2\bar m,2-2\bar m)\)。在 \(|\Delta|\le c\) 时，给定两率的最紧可行不一致率区间为
\[
\left[|\Delta|,\ 2\bar m(1-\bar m)+r^2/2\right].
\]
平方项及中点的凹性给出上界 \(2\bar m(1-\bar m)+c^2/2\)，总体概率又给出上界 \(\min(2\bar m,2-2\bar m)\)。两者取最小即为区间右端。全体类型取同中点并以适当权重混合 \(d=r,-r\) 以实现 \(\Delta\)，即可达右端，\(r=0\) 取常差。左端以 \(\Delta\ge0\) 为例，\((\mu_0,\mu_1)\) 落在 \((0,0),(0,c),(1-c,1),(1,1)\) 的凸包。每个顶点都令第一臂从不成功，或令第二臂总成功，不会产生 \(10\) 配对，故达到左端。反向时互换臂。再混合两个见证可填满所有中间值。这是对允许异质性的两率表而言的数学锐性。

## 相同配对表的反例

两条历史固定且距离为 1，混合配对表按 \(00,01,10,11\) 为 \((3,5,5,3)/16\)。两臂率各 \(1/2\)，带符号差为零，不一致率 \(5/8\)。两类机制精确实现它。

| 机制 | 类型与概率 | 噪声条件 |
| --- | --- | --- |
| 全类型均无概率差 | \((p,q)=(1/2,1/2)\) | 依赖配对，直接按已见四格采样 |
| 类型内有概率差 | 一半 \((1/4,3/4)\)，一半反向 | 每类型内独立采样 |

若能独立核验条件独立，并已知 \(c=1/2\)，达到 \(5/8\) 上界迫使每个有质量类型的中点为 \(1/2\)，且差的绝对值为 \(1/2\)。两种符号各占一半。这个结论依赖噪声核验；普通配对表在合并后不能区分两机制。

## 复验与资料接口

将下文保存为 `PairedAcceptance.lean`、`PairedAudit.lean` 和 `verify_paired_outcomes.py`，使用仓库固定 Lean 4.19.0。独立输入核对零差与上界见证，Python 用有理数核对 289 个概率对、17 个可达上界和两类混合。报告尚未用于经验归因。

~~~bash
lake --no-cache build GCT.Causality.PairedOutcomeNoise
lake env lean --stdin -DwarningAsError=true < /path/to/PairedAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/PairedAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_paired_outcomes.py
~~~

~~~lean
import GCT.Causality.PairedOutcomeNoise

open GCT.Causality.PairedOutcomeNoise

example :
    (1 / 4 : ℝ) * (1 - 3 / 4) + (1 - 1 / 4) * (3 / 4) ≤ (1 + (1 / 2 : ℝ) ^ 2) / 2 := by
  exact independent_disagreement_le (1 / 4) (3 / 4) (1 / 2) (by norm_num [abs_div])

example (p : ℝ) : p * (1 - p) + (1 - p) * p ≤ (1 + (0 : ℝ) ^ 2) / 2 :=
  independent_disagreement_le p p 0 (by simp)
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.PairedOutcomeNoise

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.PairedOutcomeNoise then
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
from itertools import product


def independent_table(p, q):
    return ((1 - p) * (1 - q), (1 - p) * q, p * (1 - q), p * q)


def disagreement(table):
    return table[1] + table[2]


for p, q in product([F(i, 16) for i in range(17)], repeat=2):
    delta = q - p
    midpoint = (p + q) / 2
    d = disagreement(independent_table(p, q))
    assert d == 2 * midpoint * (1 - midpoint) + delta**2 / 2
    assert abs(delta) <= d <= (1 + delta**2) / 2
for c in [F(i, 16) for i in range(17)]:
    assert disagreement(independent_table((1 - c) / 2, (1 + c) / 2)) == (1 + c**2) / 2

per_type = [independent_table(F(1, 4), F(3, 4)), independent_table(F(3, 4), F(1, 4))]
pooled = tuple((a + b) / 2 for a, b in zip(*per_type))
assert pooled == tuple(F(i, 16) for i in (3, 5, 5, 3))
assert pooled[1] + pooled[3] == pooled[2] + pooled[3] == F(1, 2)
assert disagreement(pooled) == F(5, 8)
assert 2 * disagreement(pooled) - 1 == F(1, 4)
# The same pooled table fits equal per-arm means and dependent paired noise.
null_table = tuple(F(i, 16) for i in (3, 5, 5, 3))
assert null_table[2] + null_table[3] == null_table[1] + null_table[3] == F(1, 2)

midpoint, delta, cap = F(1, 8), F(1, 8), F(1, 2)
r = min(cap, 2 * midpoint, 2 - 2 * midpoint)
plus_weight = (1 + delta / r) / 2
plus = independent_table(midpoint - r / 2, midpoint + r / 2)
minus = independent_table(midpoint + r / 2, midpoint - r / 2)
upper_table = tuple(plus_weight * a + (1 - plus_weight) * b for a, b in zip(plus, minus))
assert upper_table[1] - upper_table[2] == delta
assert disagreement(upper_table) == 2 * midpoint * (1 - midpoint) + r**2 / 2
print("289 mean pairs, 17 sharp caps, the mixed fixture, and the clipping boundary passed.")
~~~

经验核验另需写入和输出间的实际历史、两路复位和顺序记录，只有不一致率判据需要独立的配对噪声设计。下一项把一部分已能核验的历史对纳入未知全体联结。

新模块、两项独立 Lean 输入、总导入和局部基础依赖检查均通过。
