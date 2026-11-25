# 广义创世理论的可执行收敛

本轮从 `9101ed8` 接续。收敛落地以三个可反证的限定模型和逐项目标的证据判定为验收。现实主张仍使用七项目标原有的含义。[原目标与输入定义](GCT_FINAL_CLAIMS.md) · [收敛设计](superpowers/specs/2026-11-26-gct-operational-convergence-design.md)

## 三个可执行结果

| 包与命题 | 可以下的结论 | 可重做的反例与边界 |
| --- | --- | --- |
| **WP-G1 · T131 有限自治实现** | 先固定记录内容，把实际输入和对应输出都纳入时序。多情形共享一个确定、时间齐次且完全自治的有限生成律，当且仅当所有情形所有时刻的不同完整未来尾序列只有有限个。把尾序列当状态，每步去掉首项，所得状态数达到下界。 | 一条记录在时刻 0、1、2 为假，从时刻 3 起一直为真，需要至少四个确定自治状态，饱和时钟正好用四个。只需在有限记录内找到 \(N+1\) 个具有成对可区分的有限后续的时刻，即可排除任何至多 \(N\) 态且精确复现这些后续的模型。不同情形可选不同完整初态。固定同一个完整初态时，它们的全部输出记录必相同。[定理](../GCT/Causality/AutonomousTrace.lean) · [算例](../Examples/AutonomousTrace.lean) |
| **WP-G2 · T132 实际输入表** | 固定背景，假定布尔输出随给定的输入偏序单调。当且仅当所有已测可比较点的标签单调一致时，至少存在一个相容的单调完整表。已测真值向上约束，已测假值向下约束。未被任一方向覆盖的输入可分别得到真和假，两种完成均符合全部已测行。 | 两种机制自然情况下令实际输入等于本地布尔状态，所有自然记录一致。固定状态为假并实际送入真时，一种响应输入，一种保持状态，可直接区分。在单调模型中已测输入 1 输出真会强制输入 2 输出真。去掉单调条件，输入 2 也可输出假。[定理](../GCT/Causality/MonotoneInputIdentification.lean) · [算例](../Examples/MonotoneInputIdentification.lean) |
| **WP-G3 · T133 共同合流** | 对有限合法状态和同一组确定性作用，若任意两态都有能共同施加且使其合流的动作串，就存在一条作用于所有状态的共同动作串，让它们完整合流。反向也成立。构造每次将像集至少缩小一个状态。 | 三状态模型中任一单步都无法全体合流，连接两个动作即可。同时从任意两个自然数减一，有限次可让这两态合流，对全体自然数没有一个统一有限次数。定理保证存在一个合流动作串，任意日程下必然合流仍是另一条件。[定理](../GCT/Branching/SharedReunion.lean) · [算例](../Examples/SharedReunion.lean) |

单一确定自治记录在有限状态上必最终周期。某一完整状态第二次出现后，由确定性得到完整后续逐项相同。反向可把周期开始前的各时刻与一个周期内的时刻做成有限的时钟模型。有限前缀总能扩展成一个带恒定尾序列的模型。因此，有限记录能排除给定的状态数上界，也可检验给定同源条件，任意大的内部记忆或未指定的外部控制仍需附加约束。[T131](../GCT/Causality/AutonomousTrace.lean)

## 从有限记录直接算最少状态数

对长度 \(L>0\) 的单条记录，枚举暂态长度 \(\mu\) 和周期 \(\lambda>0\)。可行的充要条件是在所有 \(\mu\le i<L-\lambda\) 处，两条观测 \(w_i,w_{i+\lambda}\) 相同。一个有限确定系统在首次状态重复时产生这样的暂态和周期，使用的状态数至少是 \(\mu+\lambda\)。反向把前 \(\mu+\lambda\) 个位置做成时钟，最后一态返回第 \(\mu\) 态，即可重放这段记录。因此计算所有可行对的最小和就是确切下界，同时也产生达到下界的模型。对于每个周期，算法从最后一个不相等的位置的下一项开始暂态后的周期段。

检查器接受非空 JSON 数组，每行含 `actual_input` 与 `output`，按这两项的 JSON 值比较记录。以精确十进制保留数值精度，布尔值单独匹配。输入的单位、类别和允许误差应在比较前统一。以下固定例返回 `minimum_states=4`、`transient=3`、`period=1` 和 `compatible=false`。

~~~bash
printf '%s\n' '[{"actual_input":0,"output":0},{"actual_input":0,"output":0},{"actual_input":0,"output":0},{"actual_input":0,"output":1},{"actual_input":0,"output":1}]' > /tmp/gct-prefix.json
python3 -E scripts/check_gct_autonomous_trace.py /tmp/gct-prefix.json --max-states 3
~~~

独立枚举长度一至四的全部 30 种二值前缀，并从相应规模的确定转移表和读出表直接生成记录。另一份独立枚举检查了长度一至七的全部 3,279 个三值前缀，最小状态数与返回时钟均一致。命令行另外核对高精度数值的差别、相等数值的不同写法，以及布尔值和数值的类型差别。返回的周期只须复现观察区间，日后观测可以进一步排除该候选时钟。[检查器](../scripts/check_gct_autonomous_trace.py)

## 能量层级如何做第一项校准

先指定同一物理量和单位。设层 \(i\) 的原始读数为 \(h_i\)，仪器只允许加一个固定偏置 \(b_i\)。同次配对试验给出层 \(i\to j\) 的损失 \(d_{ij}\)。一条边的约束是

\[
b_i-b_j=d_{ij}-h_i+h_j.
\]

假定全部层均能由根层沿声明的边到达，并给根层固定偏置。每边各次配对的右端须相同。同时，任何两条从根到同一层的路径，右端沿边的和须相同。这两个条件合在一起恰好保证存在唯一偏置。沿一条路径从根减去累计差得到该层偏置，路径相同总和使其定义唯一，将任一条边接在路径后核对该边等式。反向把边上的偏置差求和即可。

在菱形网络取全部原始读数为零。一条路径声明损失 \(1,2\)，另一条为 \(2,1\)，可相容。以根偏置为零，四层偏置依次为 `(0,−1,−2,−3)`。把第二条的末项改为 \(2\)，各边仍报告正损失，两条路径却分别要求总损失 \(3\) 与 \(4\)，同一被测层无法满足两者。这个判据只涉及选定量、偏置模型、声明的边和配对时点。使用它需要跨层共单位的实际配对，且每条替代路径均有独立读数。[能量定义与守恒范围](GENERALIZED_ENERGY.md)

## 公开数据核对

原始光电数据按发布算法复算得到 144 Hz 组 16,359 个有效间隔，半个光电上升间隔中位数为 7.008 毫秒。60 Hz 组的发布阈值高于全部正向样本差分，未产生可用于同一统计的事件。公开归档还缺命令到显示延时与影片回放的数据文件。重新进行跨层归因需要带实际输入、中介真值、随机对照和联合输出的同试次记录。[原始版本、筛选规则和复算](../ResearchLogs/2026-11-26-WP-GE-BONVISION-OPTICAL-REPLAY.md)

## 七项目标的结论和重启条件

| 目标 | 当前可交付的结论 | 现实线重启所需的新资料 |
| --- | --- | --- |
| 1. 共同源头 | T123–124 给出共同分布和转移的相容条件。T131 对同一确定自治完整初态给出更强约束，情形记录不同就不能从同一完整初态按同一闭合规则生成。 | 提供同一源态在不同读出中的独立约束，或能区分共享起点与同读数竞争机制的控制。 |
| 2. 按能量分层 | 守恒、信息层级与严格能量排序是分别可检验的约束。常值能量保持守恒，菱形校准例排除了逐边为正就必能统一校准的推论。 | 确定共同物理量、单位、独立仪器标定、配对测量和可重复路径。 |
| 3. 投影与跨层影响 | T124 给出条件投影，T128–130 给出精确的反馈与回放对照。同层模型和普通共因可匹配某些接口。 | 取得同试次记录、实际中介读出、可独立操纵的高层设值、匹配回放与旁路控制。 |
| 4. 固定输入输出关系 | T132 精确界定在单调假设下哪些未测输入已有唯一输出。T131 提供有限记录否定指定自治状态上限的证书。无限时域的关系固定依赖定义的模型前提。 | 在事前规定的背景与读出下重复同一实际输入，并测量时变状态和设值可靠性。研究修行改变决策时，分别测量选择、实际生效输入和相应输出。 |
| 5. 快照、分叉、原线独立 | T109–T121 给出恢复、合法多尺度快照和原线不干扰的限定条件。日期相同和读数相同分别不足以确定完整源态。 | 独立身份记录、可验证的快照取得与恢复机制、原线基线及追踪分支的记录。 |
| 6. 来源相连与最终合一 | T133 把有限域的两两可合流转成共同合流。自然数反例和吸收态反例分别界定有限性与共同起点的边界。 | 指定「合一」的完整状态或目标读出、确认证据中的共同动作和可重复到达条件。 |
| 7. 自治与造物角色 | T131 可检验指定状态数的自治模型。共同生成律和初始状态作为模型条件，确定的外部角色如果在所有可测接口产生相同记录仍不可辨识。 | 明确某个候选作用的可变输入、作用时刻和有差异的预先预测。若没有相应可复验的差别，经验线暂停。 |

本轮的实际经验结果是已固定版本上的时间测量复算。七项目标的现实结论各按上述接口开启新证据周期。


## 复验命令与固定输入

从同一固定提交归档项目源码，使用清单固定的依赖与 Lean 4.19.0。全库构建及标准逐声明依赖审计命令如下。另将后面三个固定输入分别送给 `lake env lean --stdin -DwarningAsError=true`。

```bash
lake --no-cache build
python3 -E scripts/check_lean_policy.py --emit-audit /tmp/GCTConvergenceAudit.lean
lake env lean --root=/tmp -DwarningAsError=true /tmp/GCTConvergenceAudit.lean
```

### G1 自治状态与初始化

输入 SHA-256 为 `efe8c971dec16974e6bf25b75ab1292d416868f69900281597b6145ccd782c39`。独立断言 7 条。

```lean
import GCT.Causality.AutonomousTrace

open GCT.Causality
universe u v w

private def delayed (_ : Unit) (time : ℕ) : Bool := decide (2 ≤ time)

example : (canonicalAutonomousModel delayed).Realizes delayed :=
  canonical_autonomous_realizes delayed

private theorem delayedDistinguishes (i j : Fin 3) (distinct : i ≠ j) :
    ∃ offset, traceSuffix delayed ((), i.val) offset ≠ traceSuffix delayed ((), j.val) offset := by
  have unequal : i.val ≠ j.val := fun equal => distinct (Fin.ext equal)
  rcases lt_or_gt_of_ne unequal with before | after
  · refine ⟨2 - j.val, ?_⟩
    have first : ¬ 2 ≤ i.val + (2 - j.val) := by omega
    have second : 2 ≤ j.val + (2 - j.val) := by omega
    simp [traceSuffix, delayed, first, second]
  · refine ⟨2 - i.val, ?_⟩
    have first : 2 ≤ i.val + (2 - i.val) := by omega
    have second : ¬ 2 ≤ j.val + (2 - i.val) := by omega
    simp [traceSuffix, delayed, first, second]

example (model : AutonomousModel State Unit Bool) [Finite State]
    (realizes : model.Realizes delayed) : 3 ≤ Nat.card State :=
  state_card_lower_bound_of_distinguishing_suffixes model realizes
    (fun i : Fin 3 => ((), i.val)) delayedDistinguishes

example : (canonicalAutonomousModel (fun b : Bool => fun _ : ℕ => b)).Realizes
    (fun b : Bool => fun _ : ℕ => b) := canonical_autonomous_realizes _

example (model : AutonomousModel State Bool Bool)
    (realizes : model.Realizes (fun b => fun _ => b)) :
    model.start false ≠ model.start true := by
  intro sameStart
  have agrees := traces_eq_of_same_start model realizes sameStart
  exact Bool.noConfusion (congrFun agrees 0)

example {Scenario : Type v} {Reading : Type w} (trace : Scenario → ℕ → Reading) :
    (∃ (State : Type w) (model : AutonomousModel State Scenario Reading),
      Finite State ∧ model.Realizes trace) ↔ Set.Finite (Set.range (traceSuffix trace)) :=
  finite_autonomous_realization_iff trace

example {State : Type u} {Scenario : Type v} {Reading : Type w} [Finite State]
    (model : AutonomousModel State Scenario Reading) {trace : Scenario → ℕ → Reading}
    (realizes : model.Realizes trace) : Nat.card (SuffixState trace) ≤ Nat.card State :=
  suffix_card_le_state_card model realizes

example (trace : Empty → ℕ → Empty) : Set.Finite (Set.range (traceSuffix trace)) := by
  have noSuffix : Set.range (traceSuffix trace) = ∅ := by
    ext suffix
    constructor
    · rintro ⟨⟨scenario, _⟩, _⟩
      cases scenario
    · simp
  rw [noSuffix]
  exact Set.finite_empty
```

### G2 单调输入表与采样边界

输入 SHA-256 为 `76260468a5d35c6bfd60e46a2a90ad2f42060ac704cfdc24fdba0c084f1b139a`。独立断言 5 条。

```lean
import GCT.Causality.MonotoneInputIdentification
import Mathlib.Data.Nat.Basic

open GCT.Causality.MonotoneInputIdentification

example {A : Type*} [Preorder A] (label : (∅ : Set A) → Bool) (x : A) :
    ((∃ table : A → Bool, Compatible label table ∧ table x = true) ∧
      (∃ table : A → Bool, Compatible label table ∧ table x = false)) := by
  have h : Consistent label := by intro a; exact a.property.elim
  exact (ambiguous_iff h x).2 ⟨fun ⟨a, _⟩ => a.property, fun ⟨a, _⟩ => a.property⟩

private def reversed : ↑(Set.univ : Set Bool) → Bool := fun a => !a.val

example : ¬ ∃ table : Bool → Bool, Compatible reversed table := by
  intro h
  have hc := (consistent_iff_exists_compatible reversed).2 h
  have hbad : true ≤ false := hc (a := ⟨false, trivial⟩) (b := ⟨true, trivial⟩) (by decide)
  exact (by decide : ¬ true ≤ false) hbad

private def afterOne : ({1} : Set ℕ) → Bool := fun _ => true

example : ¬ ∃ table : ℕ → Bool, Compatible afterOne table ∧ table 2 = false := by
  have h : Consistent afterOne := by intro _ _ _; exact le_rfl
  intro hFalse
  have hLower := ((compatible_value_iff h 2 false).1 hFalse).1
  have hTrue : lower afterOne 2 = true := lower_eq_true_iff.2 ⟨⟨1, rfl⟩, rfl, by decide⟩
  rw [hTrue] at hLower
  exact (by decide : ¬ true ≤ false) hLower

example : ((∃ table : ℕ → Bool, Compatible afterOne table ∧ table 0 = true) ∧
    (∃ table : ℕ → Bool, Compatible afterOne table ∧ table 0 = false)) := by
  have h : Consistent afterOne := by intro _ _ _; exact le_rfl
  apply (ambiguous_iff h 0).2
  constructor
  · rintro ⟨a, _, hOrder⟩
    have ha : a.val = 1 := a.property
    rw [ha] at hOrder
    exact (by decide : ¬ 1 ≤ 0) hOrder
  · rintro ⟨_, hFalse, _⟩
    exact Bool.noConfusion hFalse

private def incomparableLabel : ↑({(true, false)} : Set (Bool × Bool)) → Bool := fun _ => true

example : ((∃ table : Bool × Bool → Bool, Compatible incomparableLabel table ∧
      table (false, true) = true) ∧
    (∃ table : Bool × Bool → Bool, Compatible incomparableLabel table ∧
      table (false, true) = false)) := by
  have h : Consistent incomparableLabel := by intro _ _ _; exact le_rfl
  apply (ambiguous_iff h (false, true)).2
  constructor
  · rintro ⟨a, _, hOrder⟩
    have ha : a.val = (true, false) := a.property
    rw [ha] at hOrder
    exact (by decide : ¬ true ≤ false) hOrder.1
  · rintro ⟨_, hFalse, _⟩
    exact Bool.noConfusion hFalse
```

### G3 共同合流与无限状态边界

输入 SHA-256 为 `c5436921ccdf7a0f3b25e067ef19bb8b00184a3c95823e284e740b6736fdafbe`。独立断言 3 条。

```lean
import Examples.SharedReunion
import Mathlib.Data.Fintype.EquivFin

open GCT GCT.Branching GCT.Examples.SharedReunion

example : (∀ x y : threeStates.State, ∃ w, threeStates.run w x = threeStates.run w y) := by
  letI := Fintype.ofFinite threeStates.State
  exact (pairwise_reunion_iff_shared_reunion threeStates).2 ⟨[false, true], two_actions_merge_all⟩

example : (∀ action, ¬ ∀ x y : threeStates.State,
    threeStates.run [action] x = threeStates.run [action] y) := neither_single_action_merges_all

example : (∀ x y : countdown.State, ∃ w, countdown.run w x = countdown.run w y) ∧
    ¬ (∃ w, ∀ x y : countdown.State, countdown.run w x = countdown.run w y) :=
  ⟨infinite_pairwise_merge, no_infinite_shared_merge⟩
```

## 冻结验证结果

Lean 4.19.0 与 9 个锁定依赖检出逐一核对。源码先从空项目构建目录重建。审计随后定位到两个证明算例的编译器辅助定义，将对应的证明用函数设为 `noncomputable`，在同一隔离目录改用最终冻结证明树 `ca0c835e14ea860e92e90635781a793ae9b335eb` 并重新构建受影响模块。最终 325 个编译模块和源码清单逐项一致，15 个独立断言通过。全库 5,700 个项目声明的传递依赖并集和新增模块的 164 个逐声明审计均在允许范围内。最终 Lean 源码及配置摘要通过复核。独立审查覆盖通用定理、边界算例、输入精度和七项目标的结论表。
