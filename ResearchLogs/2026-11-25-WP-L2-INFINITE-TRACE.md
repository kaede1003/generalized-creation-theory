# WP-L2 无限时域的原线概率律（GCT-T120）

从 WP-L1 的 `a5e9622ce9aaa027edd8ba38c5e92dac8481cd73` 接续。WP-L1 按预定指令生成每次更新后的原线读数。本包把时间取为自然数，在积可测结构上处理完整原线序列。有限前缀包括时间零的初态读数，前缀截止到 `last` 时共有 `last+1` 个坐标。[WP-L1 离散前缀](2026-11-25-WP-L1-COUNTABLE-TRACE.md)

## 完整轨迹及可观测等价

给定固定合法初态，以及为每个此前历史提供归一转移的可测核。以 Mathlib 的逐步构造生成完整状态序列，然后逐坐标作可测原线投影。该观察测度是概率测度。投影完整观察律至任一有限前缀，与先生成有限状态历史再投影，得到同一个联合分布。时间零的前缀律集中于初态读数。[完整路径及投影定理](../GCT/Branching/InfiniteTrace.lean)

前缀足以决定积可测结构中的整个概率律，因为任何有限坐标集都在某个前缀内，有限坐标投影唯一决定该结构上的有限测度。因此原线读数类型相同、隐藏状态空间可以不同的两种生成过程，完整原线律同分布，当且仅当每个完整有限前缀同分布。逐个时刻的边缘分布相同仍可能遗漏依赖关系。一般有限分布族若未由这些核给出，须另外核对相容性与扩张条件。固定指令序列可用调度转移作为此接口的特例。[路径律定义和等价证明](../GCT/Branching/InfiniteTrace.lean)

## 微小反馈可以长期累积

用布尔读数跟踪反馈是否已经发生。静默模型永远读假。反馈模型取几何等待时间 `G`，参数 `p` 满足 `0<p≤1`。时刻 `n` 的读数恰当 `G<n` 时为真，之后保持为真。初态读数同为假。两种模型都由明确的概率测度给出。[等待模型与事件](../Examples/InfiniteTraceFeedback.lean)

- 截止第 `n` 步已经发生反馈的概率为 `1−(1−p)^n`，在 `n=1` 时就是 `p`。该事件可从前缀的最后一位读取，使用的是读数真后保持真的模型约束。
- 完整路径上存在某个时刻读真的事件可测。它在静默模型中的概率为 `0`，在任何 `p>0` 的反馈模型中为 `1`。因此任意小的正反馈率在此模型中仍能产生完全区分的无限路径事件。有限次读数的判别仍由有限前缀概率计算。[有限概率和无限事件的 Lean 证明](../Examples/InfiniteTraceFeedback.lean)

## 独立验收 逐个时刻相同仍可能遗漏联合差异

两个完整布尔路径律都以公平随机位开始。一边保持该位，另一边只在时刻 `1` 反转。每一时刻的单独读出分布都相同。事件「时刻 `0` 和 `1` 均为假」的概率分别为 `1/2` 和 `0`。这个联合差异也保证存在一个完整前缀可区分两模型。四项独立断言通过警告即错误的编译，传递依赖仅含标准逻辑基础。

输入 SHA-256 为 `49542bc75282ebea4fb15ad0770f163ab687872ffa94d15507ed3460e820cea4`。

```lean
import GCT.Branching.InfiniteTrace

open GCT.Branching MeasureTheory Set
open scoped ENNReal

namespace L2MarginalBoundary

noncomputable def pairedPaths (path : Bool → ℕ → Bool) : Measure (ℕ → Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (path false) + (1 / 2 : ℝ≥0∞) • Measure.dirac (path true)

def constantPath (bit : Bool) : ℕ → Bool := fun _ => bit

def oneFlip (bit : Bool) (time : ℕ) : Bool := if time = 1 then !bit else bit

def bothFalse : Set (ℕ → Bool) := {path | path 0 = false} ∩ {path | path 1 = false}

theorem paired_paths_probability (path : Bool → ℕ → Bool) : IsProbabilityMeasure (pairedPaths path) := by
  constructor
  simp [pairedPaths, ENNReal.inv_two_add_inv_two]

theorem point_laws_agree (time : ℕ) :
    (pairedPaths constantPath).map (fun path => path time) =
      (pairedPaths oneFlip).map (fun path => path time) := by
  simp only [pairedPaths, Measure.map_add _ _ (measurable_pi_apply time), Measure.map_smul,
    Measure.map_dirac (measurable_pi_apply time)]
  by_cases flip : time = 1
  · simp [constantPath, oneFlip, flip, add_comm]
  · simp [constantPath, oneFlip, flip]

theorem joint_laws_differ : pairedPaths constantPath bothFalse = 1 / 2 ∧ pairedPaths oneFlip bothFalse = 0 := by
  have measurable : MeasurableSet bothFalse :=
    ((measurable_pi_apply (X := fun _ : ℕ => Bool) 0) (measurableSet_singleton false)).inter
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) 1) (measurableSet_singleton false))
  simp [bothFalse, pairedPaths, Measure.dirac_apply' _ measurable, constantPath, oneFlip]

theorem some_complete_prefix_differs : ∃ last,
    pathPrefixLaw (pairedPaths constantPath) last ≠ pathPrefixLaw (pairedPaths oneFlip) last := by
  by_contra! agrees
  letI := paired_paths_probability constantPath
  have equal := (path_laws_eq_iff_prefix_laws_eq (pairedPaths constantPath) (pairedPaths oneFlip)).2 agrees
  have eventEqual := congrArg (fun law : Measure (ℕ → Bool) => law bothFalse) equal
  change pairedPaths constantPath bothFalse = pairedPaths oneFlip bothFalse at eventEqual
  rw [joint_laws_differ.1, joint_laws_differ.2] at eventEqual
  exact (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩) eventEqual

end L2MarginalBoundary
```

## 独立验收 时间零和不同隐藏状态类型

两个模型分别用布尔对与自然数和布尔位的乘积保存状态。固定初态的公共读数相同且后继读数始终为假时，完整公共路径律相同。把一个模型的初态读数改为假，完整律可区分，删除时间零后却仍给出相同的完整未来律。三项独立断言通过警告即错误的编译。

输入 SHA-256 为 `913f5e955f8cfef3bdcbfd3cd71e0d7562d4cb7700ab996f4ee5e6928f8d8641`。

```lean
import GCT.Branching.InfiniteTrace

namespace L2Acceptance

open Finset GCT.Branching MeasureTheory Preorder ProbabilityTheory

private noncomputable def force {State : Type*} [MeasurableSpace State]
    (target : State) (time : ℕ) : Kernel (PathPrefix State time) State :=
  Kernel.deterministic (fun _ => target) measurable_const

private instance {State : Type*} [MeasurableSpace State] (target : State) (time : ℕ) :
    IsMarkovKernel (force target time) := by
  unfold force
  infer_instance

private def forcedPrefix {State : Type*} (start target : State) (last : ℕ) : PathPrefix State last :=
  fun time => if time.val = 0 then start else target

private theorem forced_prefix_dirac {State : Type*} [MeasurableSpace State] (start target : State)
    (last : ℕ) : Kernel.partialTraj (X := fun _ : ℕ => State) (force target) 0 last (fun _ => start) =
      Measure.dirac (forcedPrefix start target last) := by
  induction last with
  | zero =>
      rw [Kernel.partialTraj_self, Kernel.id_apply]
      congr 1
      funext time
      have zero : time.val = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp time.property)
      simp [forcedPrefix, zero]
  | succ last previous =>
      have measurableGlue : Measurable (IicProdIoc (X := fun _ : ℕ => State) last (last + 1)) :=
        measurable_IicProdIoc
      rw [Kernel.partialTraj_succ_of_le (Nat.zero_le last), Kernel.map_apply _ measurableGlue,
        Kernel.comp_apply, previous, Measure.dirac_bind (Kernel.measurable _)]
      rw [force, Kernel.deterministic_map measurable_const
          (MeasurableEquiv.piSingleton (X := fun _ => State) last).measurable,
        Kernel.id, Kernel.deterministic_prod_deterministic, Kernel.deterministic_apply,
        Measure.map_dirac measurableGlue]
      congr 1
      funext time
      by_cases past : time.val ≤ last
      · simp [IicProdIoc, past, forcedPrefix]
      · have nonzero : time.val ≠ 0 := by omega
        simp [IicProdIoc, past, forcedPrefix, nonzero, Function.comp_def, MeasurableEquiv.piSingleton]

private theorem observed_forced_prefix_dirac {State : Type*} [MeasurableSpace State]
    (start target : State) {read : State → Bool} (measurableRead : Measurable read) (last : ℕ) :
    observedPrefixLaw (force target) start read last =
      Measure.dirac (forcedPrefix (read start) (read target) last) := by
  have measurableMap : Measurable (fun (history : PathPrefix State last) (time : Iic last) =>
      read (history time)) :=
    measurable_pi_lambda _ fun time => measurableRead.comp (measurable_pi_apply time)
  rw [observedPrefixLaw, forced_prefix_dirac, Measure.map_dirac measurableMap]
  congr 1
  funext time
  by_cases zero : time.val = 0 <;> simp [forcedPrefix, zero]

private theorem observed_forced_path_dirac {State : Type*} [MeasurableSpace State]
    (start target : State) {read : State → Bool} (measurableRead : Measurable read) :
    observedTrajectoryLaw (force target) start read =
      Measure.dirac (fun time : ℕ => if time = 0 then read start else read target) := by
  letI := is_probability_measure_observed_trajectory_law (force target) start measurableRead
  apply (path_laws_eq_iff_prefix_laws_eq (observedTrajectoryLaw (force target) start read)
    (Measure.dirac (fun time : ℕ => if time = 0 then read start else read target))).2
  intro last
  rw [path_prefix_law_observed_trajectory (force target) start measurableRead,
    observed_forced_prefix_dirac start target measurableRead, pathPrefixLaw,
    Measure.map_dirac (measurable_restrict _)]
  rfl

private def leftStart : Bool × Bool := (false, true)
private def leftTarget : Bool × Bool := (true, false)
private def rightStart : ℕ × Bool := (7, true)
private def rightTarget : ℕ × Bool := (11, false)
private def otherRightStart : ℕ × Bool := (7, false)

/-- Both models observe `true` at time zero, then `false` at every subsequent time. -/
theorem two_hidden_spaces_same_observed_path :
    observedTrajectoryLaw (force leftTarget) leftStart Prod.snd =
      observedTrajectoryLaw (force rightTarget) rightStart Prod.snd := by
  apply (observed_trajectory_laws_eq_iff_prefix_laws_eq (force leftTarget) (force rightTarget)
    leftStart rightStart measurable_snd measurable_snd).2
  intro last
  exact (observed_forced_prefix_dirac leftStart leftTarget measurable_snd last).trans
    (observed_forced_prefix_dirac rightStart rightTarget measurable_snd last).symm

/-- Changing only the initial public bit distinguishes the full observed path. -/
theorem differing_time_zero_distinguishes_observed_path :
    observedTrajectoryLaw (force leftTarget) leftStart Prod.snd ≠
      observedTrajectoryLaw (force rightTarget) otherRightStart Prod.snd := by
  intro equal
  have atZero := (observed_trajectory_laws_eq_iff_prefix_laws_eq (force leftTarget) (force rightTarget)
    leftStart otherRightStart measurable_snd measurable_snd).1 equal 0
  rw [observed_prefix_law_zero _ _ measurable_snd, observed_prefix_law_zero _ _ measurable_snd] at atZero
  have differentPoints : (fun _ : Iic 0 => leftStart.2) ≠ fun _ : Iic 0 => otherRightStart.2 := by
    intro pointsEqual
    have different := congrFun pointsEqual (⟨0, mem_Iic.mpr le_rfl⟩ : Iic 0)
    simp [leftStart, otherRightStart] at different
  exact MeasureTheory.dirac_ne_dirac differentPoints atZero

/-- Even in the mismatch case, removing time zero makes the complete future laws equal. -/
theorem omitting_time_zero_loses_the_difference :
    (observedTrajectoryLaw (force leftTarget) leftStart Prod.snd).map
        (fun path time => path (time + 1)) =
      (observedTrajectoryLaw (force rightTarget) otherRightStart Prod.snd).map
        (fun path time => path (time + 1)) := by
  have measurableShift : Measurable (fun (path : ℕ → Bool) (time : ℕ) => path (time + 1)) :=
    measurable_pi_lambda _ fun time => measurable_pi_apply (time + 1)
  rw [observed_forced_path_dirac leftStart leftTarget measurable_snd,
    observed_forced_path_dirac otherRightStart rightTarget measurable_snd]
  simp only [Measure.map_dirac measurableShift, Nat.add_one_ne_zero, if_false, leftTarget, rightTarget]

end L2Acceptance
```

## 构建和依赖审计

固定 Lean `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。轨迹库缓存请求返回 `403`，改用固定源码构建其依赖。`lake --no-cache build GCT.Branching.InfiniteTrace Examples.InfiniteTraceFeedback` 的两个目标分别通过，两份根导入入口通过。两个新模块的 47 项声明通过传递依赖审计。以上两个 Lean 代码块可各自送入 `lake env lean --stdin -DwarningAsError=true` 复验，共七项验收断言。[审计标准](../LEAN_POLICY.md)
