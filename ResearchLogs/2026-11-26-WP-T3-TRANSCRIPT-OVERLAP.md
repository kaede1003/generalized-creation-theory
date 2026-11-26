# 目标 3 · 已测普通路径能容纳多大的输出差

从 `6e1d16e` 接续。同期基线和复位可约束残留。即使做到这些，能否排除同层解释还取决于输出之前的普通信息路径是否被完整定义与核验。本包给出一个针对指定路径类的算式，并说明对照记录遗漏时会怎样误判。[同期空操作基线](2026-11-26-WP-T3-FRESH-BASELINE-ANCHOR.md)

## 普通接口与锐界

固定真实的分配前背景，随机分配路线 \(Z=0,1\)。事前规定普通路径记录 \(T\) 的内容、采集窗口和先后次序。它包含从分配到读出之间能传递路线信息并被输出装置读取的一组完整普通信号。还须用独立操作核验，给定 \(T\) 后，允许的同层机制只能通过同一概率响应产生后续结果。单靠在资料中列出某个信号，不能建立这个条件。

令 \(p_z(t)=P(T=t\mid Z=z)\)，\(q_z(t)=P(Y=1\mid T=t,Z=z)\)。允许同层响应的校准差 \(|q_1(t)-q_0(t)|\le\eta(t)\in[0,1]\)。不在两组中同时出现的记录无需该校准。则
\[
 \left|\sum_t p_1(t)q_1(t)-\sum_t p_0(t)q_0(t)\right|
 \le D_{\rm TV}(p_0,p_1)+\sum_t\min(p_0(t),p_1(t))\,\eta(t).
\]
证明按每格分出共同质量和两臂剩余。共同部分的输出差受 \(\eta\) 约束，同一方向最大剩余差为 \(1-\sum_t\min(p_0(t),p_1(t))\)，即总变差。取所有格同符号的极值可达。对 \(p_1\ge p_0\) 的格取 \((q_0,q_1)=(1-\eta,1)\)，对其余格取 \((0,\eta)\)。交换输出符号实现相反差。Lean 核验必要界。证明针对率差的投影，给定两臂各自概率或完整联合格后还可有其他限制。

共同响应时 \(\eta=0\)，界即普通接口的总变差。若 \(\eta\) 是统一常数，界为 \(\eta+(1-\eta)D_{\rm TV}\)。若只有均衡分组下的单个分类器表现，能达到的最优正确率为 \((1+D_{\rm TV})/2\)。任一已测试分类器的表现至多该最优率。低准确率无法独立上界完整接口的信息；需要已枚举接口的统计上界或工程校准。多背景时先使用同一目标权重，取条件界加权。

## 两臂独立例外和已知质量

若例外标识已经可独立审计，令 \(Q_z(t)=P(T=t,\text{通过独立校准}\mid Z=z)\) 为子概率质量。正常部分共用响应，其他允许任意，则最紧界为 \(1-\sum_t\min(Q_0(t),Q_1(t))\)。用共同部分输出相同，各边剩余取相反值即可达。两边通过率同为 \(1-e\) 时，它等于 \(e+(1-e)D_{\rm TV}\)，此处总变差针对通过部分的条件边缘。校准前的总体边缘不可直接代入这个式子。

若只知每臂例外比例至多 \(e_z\) 及全体记录分布，粗界是 \(\min(1,D_{\rm TV}(p_0,p_1)+e_0+e_1)\)。在给定完整边缘时，可有更紧的精确界
\[
 1-\min_A\left([p_1(A^c)-e_1]_++[p_0(A)-e_0]_+\right).
\]
固定正常部分的确定性输出事件 \(A\)，第二臂可将其在 \(A^c\) 的例外全设为成功，第一臂可将其在 \(A\) 的例外全设为失败。取可分配的最大例外质量得到该式。优化允许确定性响应，因为固定正常质量时可逐格选响应的极端值。事件范围是全部有限记录子集。两臂各只可能同一个记录且各例外上界为 \(1/4\) 时，精确界为 \(1/4\)，只有总变差和两个上界的粗式给 \(1/2\)。两边记录都为均匀二元时，同样的例外上界即可达到 \(1/2\)。

## 漏测路径与分组反例

取相互独立的均匀位 \(Z,U\)。记录 \(T=Z\mathbin{\rm xor}U\) 单独与分配无关。若普通接收端同时读取 \(T,U\)，它可用两者恢复 \(Z\)，产生 100% 输出率差。\(U\) 单独也与分配无关，故检查每个通道的边缘无法保证其联合记录。在同一例中，让 \(Y=U\) 后无真实路线差，按分配后的 \(T=0\) 分组却显示全差。这两个反例分别检查漏测普通通道和分配后条件选择。

实际可排除的只是经过独立核验的同层路径类。继续需要路线分配、已认证的实际记录、统一物理时钟、复位和空操作、各组匹配背景、下游读出以及可以上界的旁路。超过预测范围需要先验证测量接口完整性，才可判断哪种物理机制仍有解释能力。

## 复算

把三块保存为 `OverlapAcceptance.lean`、`OverlapAudit.lean` 和 `verify_transcript_overlap.py`。数学与数值分别核验。Python 有理数枚举得到异质校准见证的最紧率差 \(7/16\)，复核两种例外界和异或反例。下一步核验普通通道分多次送达时怎样计算联合界。

~~~bash
lake --no-cache build GCT.Causality.TranscriptOverlapBudget
lake env lean --stdin -DwarningAsError=true < /path/to/OverlapAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/OverlapAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_transcript_overlap.py
~~~

~~~lean
import GCT.Causality.TranscriptOverlapBudget

open GCT.Entropy GCT.Causality.TranscriptOverlapBudget

example {Record : Type*} {records : Finset Record}
    (a b : Distribution records) (rate : Record → ℝ)
    (unitRange : ∀ t ∈ records, rate t ∈ Set.Icc (0 : ℝ) 1) :
    |expectation b rate - expectation a rate| ≤ totalVariation a b := by
  have h := abs_rate_gap_le_transcript_overlap a b rate rate (fun _ => 0)
    unitRange unitRange (by simp)
  simpa using h

example {Record : Type*} {records : Finset Record}
    (law : Distribution records) (a b : Record → ℝ)
    (rangeA : ∀ t ∈ records, a t ∈ Set.Icc (0 : ℝ) 1)
    (rangeB : ∀ t ∈ records, b t ∈ Set.Icc (0 : ℝ) 1)
    (agree : ∀ t ∈ records, |b t - a t| ≤ 0) :
    expectation law b = expectation law a := by
  have h := abs_rate_gap_le_transcript_overlap law law a b (fun _ => 0) rangeA rangeB agree
  simpa [sub_eq_zero] using h
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.TranscriptOverlapBudget

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.TranscriptOverlapBudget then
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


def overlap_bound(first, second, eta):
    variation = sum(abs(a - b) for a, b in zip(first, second)) / 2
    return variation + sum(min(a, b) * e for a, b, e in zip(first, second, eta))


p0, p1 = (F(1, 2), F(1, 4), F(1, 4)), (F(1, 4), F(1, 4), F(1, 2))
eta = (F(1, 4), F(1, 2), 0)
grid = [F(i, 4) for i in range(5)]
allowed_pairs = [tuple((a, b) for a, b in product(grid, repeat=2) if abs(a - b) <= e)
                 for e in eta]
maximum = max(abs(sum(b * q - a * p for a, b, (p, q) in zip(p0, p1, pair)))
              for pair in product(*allowed_pairs))
assert maximum == overlap_bound(p0, p1, eta) == F(7, 16)


def unmatched_exception_bound(p0, p1, e0, e1):
    budgets = []
    for decision in product((0, 1), repeat=len(p0)):
        false1 = sum(p for p, d in zip(p1, decision) if not d)
        true0 = sum(p for p, d in zip(p0, decision) if d)
        budgets.append(1 - max(0, false1 - e1) - max(0, true0 - e0))
    return max(budgets)


assert unmatched_exception_bound((1,), (1,), F(1, 4), F(1, 4)) == F(1, 4)
fair = (F(1, 2), F(1, 2))
assert unmatched_exception_bound(fair, fair, F(1, 4), F(1, 4)) == F(1, 2)
records = [(z, u, z ^ u) for z, u in product((0, 1), repeat=2)]
assert all(sum(t for z, _, t in records if z == arm) == 1 for arm in (0, 1))
assert all(t ^ u == z for z, u, t in records)
assert all(u == z for z, u, t in records if t == 0)
print("Exact overlap 7/16, single vs multiple ordinary transcripts, and XOR verified.")
~~~

新模块、两项独立 Lean 输入、总导入及三项新声明的基础依赖检查均通过。当前只有数学边界及合成见证。
