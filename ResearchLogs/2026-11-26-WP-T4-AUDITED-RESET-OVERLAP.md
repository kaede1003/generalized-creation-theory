# 目标 4 · 独立核验重置后的最紧收缩界

从 `8b08c41` 接续。短时报告误差不能单独保证无限远的一致。这里把独立核验的实际重置记录写成真实状态转移的部分质量，求还没核验的普通转移能把最坏收缩改动多少。[远期误差边界](2026-11-26-WP-T4-NOISY-HORIZON-EXTRAPOLATION.md)

## 重置结果给出部分概率行

先固定有限完整状态 \(X\)、实际物理步长及非扰动读出。随机准备每个初态，独立记录每步实际送达和核验成功，再测完整后态。令 \(B_i(s)=P(\text{通过独立重置核验},X'=s\mid X=i)\)。它是完整转移行 \(K_i\) 的子概率，逐格不超过 \(K_i\)。这里只约束已核验的质量；其余后态先留自由。收缩系数 \(\eta(K)=\max_{i,j}D_{\rm TV}(K_i,K_j)\) 仍按已有 Dobrushin 判据使用。

当至少有两状态，任意两个不同初态给定完整的 \(B_i,B_j\) 时，最坏可能的行距精确为
\[
 B_{ij}^*=\max_{\varnothing\ne A\ne X}
                \{1-B_i(A^c)-B_j(A)\}.
\]
总变差等于归一化两行在事件上的最大单向差。对任一非平凡事件 \(A\)，把第一行未核验的质量全放在 \(A\)，第二行未核验质量全放在 \(A^c\)，达到该项。空集和全集恒无差，不能用这个剩余质量分配公式。跨行对再取最大即得到系数的最坏情形；状态数为一时系数为零。若仅给已核验子行的逐格下界，可用同一法保守替换；原来的对子行约束能再缩小可行域。

Lean 核验稍宽但直接的 \(D_{\rm TV}(K_i,K_j)\le1-\sum_s\min(B_i(s),B_j(s))\)。两行分别为 \((1/10,1/10)\) 与 \((2/5,2/5)\) 时该粗界为 \(4/5\)，最紧值却是 \(1/2\)，正是由于事件必须有内外两侧。若事件上界取最大后仍小于 1，则部署协议有严格收缩。可能有零收缩系数，当且仅当所有转移行能选成同一行，即 \(\sum_s\max_i B_i(s)\le1\)。若另有各行校准约束，可用事件逐项最大化和绝对值差约束求可行范围。

## 同一随机重置概率的区分

若每步独立分配并实际执行同一个概率 \(p\) 的重置，已核验所谓重置时真实后态的条件行 \(R_i\)，可写 \(B_i=p R_i\)，完全不知未重置行 \(N_i\)。此时锋利上界简化为
\[
 \sup_N \eta(pR+(1-p)N)=1-p+p\eta(R).
\]
达到最大行距的事件可以取非平凡集。该结论约束已经执行随机重置的协议。未重置核仍可保留全部先前状态。

例如令三态随机重置的行为 \((1,1,0)/2,(0,1,1)/2,(1,0,1)/2\)。所有行没有一个共享的正质量原子，但任何两行共享一半，\(\eta(R)=1/2\)。取 \(p=3/4\) 时协议最坏系数 \(5/8\)，未重置核取恒等即有一对达到。此例的最小可能系数为 \(1/8\)。对可行的 \(K\) 按三个循环重标记平均，系数由凸性不增；循环行的支持位置各至少 \(3/8\)，另一位置至多 \(1/4\)，相邻行至少差 \(1/8\)。取前两位置各 \(3/8\)、后一位置 \(1/4\) 就达到。因可行域连通且系数连续，得精确范围 \([1/8,5/8]\)。

## 读出同值和完整重置

若只能核验记录到的标签，则共同报告不能自动转成共同真实后态。三真实态中，检测器只区分 0 与 \(\{1,2\}\)。假设重置的报告一律是 \((1/3,2/3)\)，且未重置为恒等、\(p=1/2\)。真实重置可在粗格内选择 \((1/3,2/3,0)\) 或 \((1/3,0,2/3)\)。允许的真实协议系数最高 \(5/6\)，若所有重置确有同一真实行则可达 \(1/2\)，二者观察标签路径同律。观察态 0 与 1 的直接报告距离 \(1/2\) 也是较低端的必要下界。这个见证表明独立记录重置分配还需另审计读出能辨别什么。下包将用实际控制日志和真实读出分开核对，再研究怎样增加独立终点。

## 复算

用仓库固定 Lean 4.19.0。保存代码块为 `ResetOverlapAcceptance.lean`、`ResetOverlapAudit.lean` 和 `verify_audited_reset.py`。Python 用有理数枚举 120 个子行问题，对照把剩余质量分配到不同纯态的极值，另复算不等质量、三行循环及粗读出见证。数学结果独立于实际测量。

~~~bash
lake --no-cache build GCT.Causality.AuditedResetOverlap
lake env lean --stdin -DwarningAsError=true < /path/to/ResetOverlapAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/ResetOverlapAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_audited_reset.py
~~~

~~~lean
import GCT.Causality.AuditedResetOverlap

open GCT.Entropy GCT.Causality.AuditedResetOverlap

example {State : Type*} {states : Finset State} (a b : Distribution states) :
    totalVariation a b ≤ 1 := by
  have h := total_variation_le_audited_overlap a b (fun _ => 0) (fun _ => 0)
    (fun x hx => a.nonnegative x hx) (fun x hx => b.nonnegative x hx)
  simpa using h

example {State : Type*} {states : Finset State} (a b : Distribution states)
    (covered : ∀ x ∈ states, a.mass x ≤ b.mass x) : totalVariation a b ≤ 0 := by
  have h := total_variation_le_audited_overlap a b a.mass a.mass (fun _ _ => le_rfl) covered
  simpa only [min_self, a.normalized, sub_self] using h
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.AuditedResetOverlap

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.AuditedResetOverlap then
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
from itertools import combinations, product
from random import Random


def tv(left, right):
    return sum(abs(a - b) for a, b in zip(left, right)) / 2


def audit_upper(first, second):
    return max(
        1 - sum(a for i, a in enumerate(first) if i not in event) - sum(second[i] for i in event)
        for size in range(1, len(first)) for event in combinations(range(len(first)), size)
    )


def complete(subrow, selected):
    residual = 1 - sum(subrow)
    return [value + residual * (i == selected) for i, value in enumerate(subrow)]


rng = Random(148)
for width in (2, 3, 4):
    for _ in range(40):
        confirmed = [[0] * width for _ in range(2)]
        for row in confirmed:
            for _ in range(rng.randint(0, 8)):
                row[rng.randrange(width)] += 1
        first, second = ([F(value, 8) for value in row] for row in confirmed)
        discrete_max = max(tv(complete(first, i), complete(second, j))
                           for i, j in product(range(width), repeat=2))
        assert discrete_max == audit_upper(first, second)

light, heavy = [F(1, 10)] * 2, [F(2, 5)] * 2
assert audit_upper(light, heavy) == F(1, 2)
assert 1 - sum(min(a, b) for a, b in zip(light, heavy)) == F(4, 5)

cyclic = [[F(1, 2), F(1, 2), 0], [0, F(1, 2), F(1, 2)], [F(1, 2), 0, F(1, 2)]]
assert sum(min(column) for column in zip(*cyclic)) == 0
assert max(tv(a, b) for a, b in combinations(cyclic, 2)) == F(1, 2)
p = F(3, 4)
scaled = [[p * value for value in row] for row in cyclic]
assert max(audit_upper(a, b) for a, b in combinations(scaled, 2)) == F(5, 8)
cap = [[F(3, 8) if value else F(1, 4) for value in row] for row in cyclic]
assert max(tv(a, b) for a, b in combinations(cap, 2)) == F(1, 8)

one, two = [F(1, 3), F(2, 3), 0], [F(1, 3), 0, F(2, 3)]
assert tv(one, two) == F(2, 3) and (one[0], sum(one[1:])) == (two[0], sum(two[1:]))
assert F(1, 2) + F(1, 2) * tv(one, two) == F(5, 6)
print("120 exact subrow cases, unequal rates, cyclic and coarse holdout examples verified.")
~~~

新模块、两项独立输入、总导入及新声明的基础依赖检查均通过。
