# 目标 3 · 三臂反馈的共同返回函数

从 `252ef41` 接续。上一包求得任意两臂所需的最少例外率。本包检验逐对通过是否足以支持更多随机写入请求共用一个返回函数。固定低层背景和输入，预先指定三组请求及其顺序。在每组记录实际二值中介 \(M\) 和随后输出 \(Y\)，共用一个潜在类型总体。允许请求写入失效及任意类型异质性。独立监测所覆盖的任一组旁路、隔离失效和读出错误都计入例外。若每臂都能定界，三臂上界之和截到一即可保守定界共同例外率。[两臂界](2026-11-26-WP-T3-JOINT-EXCLUSION.md)

## 竞争预测与证明

跨层纯中介解释要求每个干净类型有一个共同函数 \(Y_z=f(M_z)\)。固定同层输入且对隔离写入不敏感的解释要求干净类型在三臂均给出同一输出，因而同时满足纯中介解释的排除限制。记 \(e\) 为两类解释使用的事前例外比例上界。沿用同层解释的两臂输出差判据，同时检查三臂的固定组合

\[
P(M=Y\mid Z=0)+P(Y=0\mid Z=1)+P(M=0,Y=1\mid Z=2)\le 2+e.
\]

证明逐类型进行。假如三项都成立，而且第 2 臂为 \(01\)，干净的第 0 臂只能为 \(11\)，因为 \(00\) 将在同一个中介值给出相反输出。于是两个中介值都必须返回 1，第 1 臂的输出 0 将造成冲突。在无冲突类型上至多可同时发生两项，在其余类型上至多三项。取期望即得不等式。干预顺序和联合格在查阅实测输出前固定。实验判决应以三个量的同时下界之和与 \(2+e\) 比较，同时覆盖 \(e\) 自身的校准不确定性。若超过阈值，两类限定解释均不相容。若仅输出差超过同层界，且三臂判据通过，仍需核对纯中介解释的全部跨臂约束。

这条三臂约束是已有 Bonet 工具变量不等式的重标记。本包给出其显式例外率形式，应用于 GCT 的试验接口。Bonet 原文 §3.1 构造逐对类限制通过的反例，§5 式 (11) 报告三水平工具、二值实际输入和输出下的额外五项限制。其物理含义取决于被测通道。公式使用的重标记也可逐项核对。[Bonet 作者存档](https://raw.githubusercontent.com/bonetblai/bonetblai.github.io/c34bb4fb460dc180ddee68e92d07848252024b44/reports/instrumental-variables.pdf) · [重标记公式](https://github.com/davidepoderini/exclusivity-graph-for-instrumental/blob/862c77092a2b62a32b188df1daf45a59a3fd9925/main.tex#L212-L226)

## 逐对通过的反例

| 请求臂 | \(00\) | \(01\) | \(10\) | \(11\) |
| --- | --- | --- | --- | --- |
| 0 | \(1/2\) | 0 | 0 | \(1/2\) |
| 1 | \(1/2\) | 0 | \(1/2\) | 0 |
| 2 | 0 | \(1/2\) | \(1/2\) | 0 |

每臂中介为 1 的比例都是一半。各臂任一格最多一半，所以两臂界 \(D\) 全为零。三臂的固定组合却达到 \(5/2\)，任何共同联结都至少需要一半例外。两个等质量三元记录 \((00,00,10)\)、\((11,10,01)\) 达到这个下界，后者为冲突类型。随机独立分派三个请求能生成这些条件表。这个算例说明不同的臂对可拥有各自的相容联结，从而掩盖共同返回函数的失败。共同中介率也不能通过这个检验替代独立写入校准。

## 核验与经验条件

本包只验收追加的数学判据。新的三臂现实资料另在经验线核查。需要按完整分配表记录每臂同试次的 \((M,Y)\)，并保存实验单位、分层、记录时限、隔离及旁路监测。若有发放失败，仍保留分配记录。跨层物理归因继承上一包定义与约束。下一包求任意臂数给定联合表时的全部相容条件及最少例外率。[代码](../GCT/Causality/ThreeArmExclusion.lean)

从仓库根目录使用 Lean 4.19.0。将下面的 Lean 块依次保存为 `ThreeArmAcceptance.lean` 和 `ThreeArmAudit.lean`，另将 Python 块保存为 `three-arm-check.py`。Lean 库检验三臂不等式，独立输入复核 \(1/2\) 的下界。Python 核对全部 64 种潜在类型、三个相容臂对及达到一半的具体联结。

~~~bash
lake --no-cache build GCT.Causality.ThreeArmExclusion
lake env lean --stdin -DwarningAsError=true < /path/to/ThreeArmAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/ThreeArmAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/three-arm-check.py
~~~

~~~lean
import GCT.Causality.ThreeArmExclusion

open GCT.Entropy GCT.Causality.ThreeArmExclusion

example {Trial : Type*} {trials : Finset Trial}
    (law : Distribution trials) (first second third : Trial → Bool × Bool)
    (h0 : predicateProbability law (fun t => (first t).1 = (first t).2) = 1)
    (h1 : predicateProbability law (fun t => (second t).2 = false) = 1)
    (h2 : predicateProbability law (fun t => third t = (false, true)) = 1 / 2) :
    1 / 2 ≤ predicateProbability law (threeArmViolation first second third) := by
  have h := three_arm_event_sum_le_two_add_violation law first second third
  rw [h0, h1, h2] at h
  linarith
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.ThreeArmExclusion

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.ThreeArmExclusion then
      for foundation in ← collectAxioms decl do
        unless foundation == `propext || foundation == `Quot.sound ||
            foundation == `Classical.choice do
          throwError m!"{decl} depends on {foundation}"
      count := count + 1
  if count == 0 then throwError "No declarations from the target module."
  logInfo m!"Checked {count} new declarations."
~~~

~~~python
from fractions import Fraction
from itertools import combinations, permutations, product

arms = (((0, 0), (1, 1)), ((0, 0), (1, 0)), ((0, 1), (1, 0)))

def conflict(first, second):
    return first[0] == second[0] and first[1] != second[1]

def clean(triple):
    return all(not conflict(a, b) for a, b in combinations(triple, 2))

cells = tuple(product(range(2), repeat=2))
for triple in product(cells, repeat=3):
    a, b, c = triple
    event_count = sum((a[0] == a[1], b[1] == 0, c == (0, 1)))
    assert event_count <= 2 + (not clean(triple))

for a, b in combinations(arms, 2):
    pairings = next(list(zip(a, perm)) for perm in permutations(b)
                    if all(not conflict(x, y) for x, y in zip(a, perm)))
    print("Clean pair:", pairings)

assert [sum(m for m, _ in arm) for arm in arms] == [1, 1, 1]
score = Fraction(sum(m == y for m, y in arms[0])
                 + sum(y == 0 for _, y in arms[1]) + arms[2].count((0, 1)), 2)
upper = min((sum(not clean(atom) for atom in zip(arms[0], b, c)), b, c)
            for b, c in product(permutations(arms[1]), permutations(arms[2])))
minimum = Fraction(upper[0], 2)
assert score - 2 == minimum == Fraction(1, 2)
print("Three-arm score and sharp contamination:", score, minimum)
print("Attaining coupling:", list(zip(arms[0], upper[1], upper[2])))
~~~

新模块构建、独立输入和总导入入口均通过。六项新声明只用三项允许的逻辑基础。第三方独立枚举也找到同一锐界及三组相容联结。

事前锁定文本的 SHA-256 为 `c279d539b76ddb5cf4c30cfc617c38f027e16510effcf08d10bdbe81df27f870`。

~~~text
Baseline 252ef41. Extend the same fixed background, random assignment and actual binary mediator/readout interface to three predeclared requests. Each assigned unit has three potential cell pairs. Use a common population and include all assigned rows. Pure mediator prediction on clean types: no two arms can produce different outputs at the same actual mediator value. The exceptional event is a union over the three pair violations; obtain any upper bound from independent calibrated leakage, recording and write-isolation monitors across all arms.

Use the frozen ordering control, first request, second request established from design rather than measured outcomes. The three fixed events are M=Y in arm 0, Y=0 in arm 1, and (M,Y)=(0,1) in arm 2. Their sum cannot exceed 2 plus the independently measured joint exception upper bound. Use the simultaneous uncertainty on all three rates and the monitoring bound to reject; a raw plug-in positive violation is not by itself a rejection. Pairwise scores are reported for comparison. Report support, missingness, randomization unit, clustering and common strata; ordinary randomized study code tables only benchmark the method. A physical claim still requires independent mediator isolation, synchronous logging and a defined layer. Do not rescreen previous sources.
~~~
