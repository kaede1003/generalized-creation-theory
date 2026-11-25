# WP-F1 两段反馈的可识别锐界（GCT-T128）

固定一个有限、归一的试次类型分布和两个二元响应函数。第一段将起始设值映到实际中介，第二段用实际中介得到结果。两段单独比较与端到端比较使用同一总体，给定类型的响应函数跨各实验保持相同。用输入 1 的结果为真概率减去输入 0 的结果为真概率，分别记两段风险差为 `p,q`，组合的风险差为 `r`。[工作包设计](../docs/superpowers/specs/2026-11-25-feedback-identification-and-case-evidence-design.md#wp-f1-同一对象的两段回传锐界) · [循环验证](../docs/superpowers/specs/2026-11-26-rolling-verification-design.md)

## 界限及全部可达值

`compose_gap_eq_expectation` 把 `r` 写成同一试次类型的两段变化幅度之积的期望，对任意二元函数成立。若两段逐类型单调，各段变化幅度只可能为 0 或 1，因而 `r` 正是同一个类型在两段都响应的概率。独立验收用既有 `predicateProbability` 直接重放这个事件等式。由两个响应集合的交集概率得到

\[
\max(0,p+q-1)\le r\le\min(p,q).
\]

`exists_exact_arm_rates` 构造任意区间内的 `r`，同时保持两段四个实验臂的指定真值概率。先给「同时响应、只响应第一段、只响应第二段、两段均不响应」分配质量 `r,p−r,q−r,1−p−q+r`。响应者采用恒等函数。非响应者按条件概率采用恒真或恒假。若某段响应概率为 1，该段非响应质量与输入零的真值基线同时为零，条件回退可以任选。16 类的显式有限归一律覆盖零响应、全响应和正基线情形。[通用界限](../GCT/Causality/TwoStageFeedback.lean) · [显式锐性构造](../GCT/Causality/TwoStageFeedbackSharpness.lean)

## 固定四臂的精确对照

| 两段各自的（输入零，输入一）概率 | 完整回传风险差 | 模型含义 |
| --- | --- | --- |
| 每段为 `(1/8,5/8)` | `0` 与 `1/2` 均可达 | 两段单独的效应都是 50 个百分点。两段真正能连起来的比例取决于同一批对象在哪几段响应。 |
| 每段为 `(1/8,7/8)` | `1/2` 至 `3/4` | 达到较高的单段效应后，部分响应对象必须重叠。 |
| 同样每段为 `(1/8,7/8)`，两个响应类型独立抽样 | `9/16` | 为独立性另作可运行设定时，可获得区间里的更窄预测。 |

允许半数类型恒等、半数类型取反，并让同一类型在两段使用同一函数时，`p=q=0,r=1`，检验了单调性边界。若终点可以直接读取起始位，两段内部可均保持恒假，端到端风险差仍可为 1，检验了经实际中介组合的边界。用同层隐藏状态实现同样的两段响应可以复制已指定的臂及端到端率，层级解释仍需能区分路径的独立读出或干预。[Lean 正反例](../Examples/TwoStageFeedback.lean)

## 实际材料与范围

首周期独立重跑了公开的小样本词语回忆实验，核对数据摘要、43 个会话的重复与时序、报告筛选后的 40 人结果以及全样本敏感性。程序和日志记录目标组早于回忆产生，报告叙述的次序不同。另核对 Piper 案例转载的当场记录与事后评语，发现可具体定位的普通信息渠道。两项用来校验来源、时间和对照含义。当前资料缺少实际中介的独立设值及四臂，不能据此代入本包的结构参数。下一包处理有独立校准时可得到的代理修正和保守区间。[首周期实证复算及出处](2026-11-26-ROLLING-FEEDBACK-CASE-VERIFICATION.md)

## 独立 Lean 验收输入

以下输入分别送入 `lake env lean --stdin -DwarningAsError=true`。

### 组合和一般界限

输入 SHA-256 为 `c5e0adb9e03f1ee22a21305c4e9b58971e5294fe4108e2f4465939c7480f58d8`。

```lean
import GCT.Causality.TwoStageFeedback

open GCT.Causality.TwoStageFeedback GCT.Entropy
open scoped BigOperators

example {Trial : Type u} [Fintype Trial] (law : Law Trial)
    (first second : Trial → Bool → Bool) :
    riskGap law (composeStages first second) = expectation law (fun trial =>
      (bitValue (first trial true) - bitValue (first trial false)) *
      (bitValue (second trial true) - bitValue (second trial false))) :=
  compose_gap_eq_expectation law first second

example {Trial : Type u} [Fintype Trial] (law : Law Trial)
    (first second : Trial → Bool → Bool)
    (firstMono : ResponseMonotone first) (secondMono : ResponseMonotone second) :
    max 0 (riskGap law first + riskGap law second - 1) ≤ riskGap law (composeStages first second) ∧
      riskGap law (composeStages first second) ≤ min (riskGap law first) (riskGap law second) :=
  riskGap_bounds law first second firstMono secondMono

noncomputable def equalLaw : Law Bool where
  mass _ := 1 / 2
  nonnegative := by intro trial included; norm_num
  normalized := by norm_num [Fintype.univ_bool, Finset.sum_insert]

def mixedStage (trial input : Bool) : Bool := if trial then !input else input

example :
    riskGap equalLaw mixedStage = 0 ∧
    riskGap equalLaw (composeStages mixedStage mixedStage) = 1 := by
  constructor
  · norm_num [riskGap, armRate, expectation, equalLaw, Fintype.univ_bool, Finset.sum_insert,
      mixedStage, bitValue]
  · rw [compose_gap_eq_expectation]
    norm_num [expectation, equalLaw, Fintype.univ_bool, Finset.sum_insert, mixedStage, bitValue]

def monotoneStage (trial input : Bool) : Bool := trial && input

theorem monotoneStage_monotone : ResponseMonotone monotoneStage := by
  intro trial
  simp [monotoneStage]

example :
    (1 / 2 : ℝ) ≤ armRate equalLaw monotoneStage true ∧
    0 ≤ riskGap equalLaw (composeStages monotoneStage monotoneStage) ∧
    riskGap equalLaw (composeStages monotoneStage monotoneStage) ≤ 1 / 2 := by
  have armTrue : armRate equalLaw monotoneStage true = 1 / 2 := by
    norm_num [armRate, expectation, equalLaw, Fintype.univ_bool, Finset.sum_insert,
      monotoneStage, bitValue]
  have armFalse : armRate equalLaw monotoneStage false = 0 := by
    norm_num [armRate, expectation, equalLaw, Fintype.univ_bool, Finset.sum_insert,
      monotoneStage, bitValue]
  have bounds := riskGap_bounds equalLaw monotoneStage monotoneStage
    monotoneStage_monotone monotoneStage_monotone
  have gap : riskGap equalLaw monotoneStage = 1 / 2 := by
    rw [riskGap, armTrue, armFalse, sub_zero]
  simp only [gap, min_self] at bounds
  exact ⟨armTrue.ge, (le_max_left _ _).trans bounds.1, bounds.2⟩
```

### 零响应及全响应边界

输入 SHA-256 为 `1c9f561d20f28c89ce6324220a28dcd45ddece0ca0b6a40a08bc09b8c8dff66a`。

```lean
import GCT.Causality.TwoStageFeedbackSharpness
open GCT.Causality.TwoStageFeedback

-- First stage always responds. The second stage is constantly true.
example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧ armRate law f false = 0 ∧
    armRate law f true = 1 ∧ armRate law g false = 1 ∧ armRate law g true = 1 ∧
    riskGap law (composeStages f g) = 0 := by
  apply exists_exact_arm_rates <;> norm_num

-- Both stages always respond.
example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧ armRate law f false = 0 ∧
    armRate law f true = 1 ∧ armRate law g false = 0 ∧ armRate law g true = 1 ∧
    riskGap law (composeStages f g) = 1 := by
  apply exists_exact_arm_rates <;> norm_num

-- A zero-gap stage with a nontrivial baseline and a unit-gap second stage.
example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧ armRate law f false = 3/5 ∧
    armRate law f true = 3/5 ∧ armRate law g false = 0 ∧ armRate law g true = 1 ∧
    riskGap law (composeStages f g) = 0 := by
  apply exists_exact_arm_rates <;> norm_num

-- Both responder sets are empty, with arbitrary interior baselines.
example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧ armRate law f false = 1/7 ∧
    armRate law f true = 1/7 ∧ armRate law g false = 4/9 ∧ armRate law g true = 4/9 ∧
    riskGap law (composeStages f g) = 0 := by
  apply exists_exact_arm_rates <;> norm_num

#print axioms GCT.Causality.TwoStageFeedback.exists_exact_arm_rates
```

### 四臂固定与竞争机制

输入 SHA-256 为 `39f34e9f00ea0569f7aa8452c535ac1b9fe7393f1e11b2ded3129189423203b0`。

```lean
import Examples.TwoStageFeedback

open GCT.Causality.TwoStageFeedback GCT.Examples.TwoStageFeedback

#check half_gap_endpoints
#check three_quarter_gap_endpoints
#check independent_three_quarter_gap
#check shared_nonmonotone_gaps
#check direct_bypass_gaps
#check same_layer_realization_matches

example (r : ℝ) (endpoint : r = 0 ∨ r = 1 / 2) :
    ∃ law : Law TrialBits, ∃ first second : TrialBits → Bool → Bool,
      riskGap law first = 1 / 2 ∧ riskGap law second = 1 / 2 ∧
      riskGap law (composeStages first second) = r := by
  obtain ⟨law, first, second, _, _, a₀, a₁, b₀, b₁, h⟩ := half_gap_endpoints r endpoint
  exact ⟨law, first, second, by norm_num [riskGap, a₀, a₁], by norm_num [riskGap, b₀, b₁], h⟩

example (r : ℝ) (endpoint : r = 1 / 2 ∨ r = 3 / 4) :
    ∃ law : Law TrialBits, ∃ first second : TrialBits → Bool → Bool,
      riskGap law first = 3 / 4 ∧ riskGap law second = 3 / 4 ∧
      riskGap law (composeStages first second) = r := by
  obtain ⟨law, first, second, _, _, a₀, a₁, b₀, b₁, h⟩ := three_quarter_gap_endpoints r endpoint
  exact ⟨law, first, second, by norm_num [riskGap, a₀, a₁], by norm_num [riskGap, b₀, b₁], h⟩

example :
    riskGap (GCT.Entropy.independentSamples threeQuarterResponseLaw 2)
      (composeStages (coordinateResponse 0) (coordinateResponse 1)) = (9 : ℝ) / 16 :=
  independent_three_quarter_gap.2.2.2.2.2.2

example : ¬ ResponseMonotone sharedResponse ∧
    riskGap fairTypeLaw sharedResponse = 0 ∧
    riskGap fairTypeLaw (composeStages sharedResponse sharedResponse) = 1 :=
  shared_nonmonotone_gaps

example : riskGap fairTypeLaw (fun _ input => input) = 1 :=
  (direct_bypass_gaps fairTypeLaw).2.2.2

example (input : Bool) :
    armRate fairTypeLaw (fun trial command => sameLayerReadout sharedResponse
      (sameLayerUpdate sharedResponse (trial, false) command)) input =
    armRate fairTypeLaw (composeStages sharedResponse sharedResponse) input :=
  (same_layer_realization_matches fairTypeLaw sharedResponse sharedResponse false).2.2.1 input
```

### 独立共同响应事件及非对称边界

输入 SHA-256 为 `cc8ff87baf48e8f52841912e03ed2aa65d413b2048c9666d0a907d2e75953bac`。

```lean
import Examples.TwoStageFeedback
import GCT.Entropy.PredicateProbability
open GCT.Causality.TwoStageFeedback GCT.Entropy
-- Predicate-probability expression of simultaneous positive responders.
example {T : Type u} [Fintype T] (law : Law T) (f g : T → Bool → Bool)
    (hf : ResponseMonotone f) (hg : ResponseMonotone g) :
    riskGap law (composeStages f g) = predicateProbability law
      (fun t => f t false = false ∧ f t true = true ∧ g t false = false ∧ g t true = true) := by
  rw [compose_gap_eq_expectation, predicate_probability_eq_sum_ite, expectation]
  apply Finset.sum_congr rfl
  intro t _
  have h₁ := hf t
  have h₂ := hg t
  cases a : f t false <;> cases b : f t true <;> cases c : g t false <;> cases d : g t true <;>
    simp_all [bitValue]
-- Full response first, nonzero baseline in second.
example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧
    armRate law f false = 0 ∧ armRate law f true = 1 ∧
    armRate law g false = 2/7 ∧ armRate law g true = 5/7 ∧
    riskGap law (composeStages f g) = 3/7 := by
  apply exists_exact_arm_rates <;> norm_num [max_def,min_def]
-- Full response second, zero response first, nonzero baseline first.
example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧
    armRate law f false = 3/8 ∧ armRate law f true = 3/8 ∧
    armRate law g false = 0 ∧ armRate law g true = 1 ∧
    riskGap law (composeStages f g) = 0 := by
  apply exists_exact_arm_rates <;> norm_num [max_def,min_def]
-- Interior overlap with unequal positive baselines.
example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧
    armRate law f false = 1/5 ∧ armRate law f true = 4/5 ∧
    armRate law g false = 2/7 ∧ armRate law g true = 6/7 ∧
    riskGap law (composeStages f g) = 3/7 := by
  apply exists_exact_arm_rates <;> norm_num [max_def,min_def]
```

## 冻结复验

完整工作区的 `lake --no-cache build` 通过，包括 `GCT` 与 `Examples` 两个入口。冻结证明源树 `ee7e9b9022b93e5b152b76431d5c4e1d6ff8283b`，从其归档重新构建 `GCT.Entropy.PredicateProbability`、`GCT.Causality.TwoStageFeedbackSharpness` 和 `Examples.TwoStageFeedback`。冻结构建另行覆盖四个输入需要的谓词概率模块。

复验使用 Lean 4.19.0，9 个依赖检出匹配 `lake-manifest.json`。四组输入中的 18 个独立断言通过，输出与工作区一致。对两个新增理论模块和一个算例模块的 127 个声明进行基础公理审计，依赖均在 `propext`、`Classical.choice`、`Quot.sound` 的允许范围内。规范脚本检查 316 个 Lean 文件和 315 个模块通过。[实施记录](../docs/superpowers/plans/2026-11-26-two-stage-feedback-bounds.md)
