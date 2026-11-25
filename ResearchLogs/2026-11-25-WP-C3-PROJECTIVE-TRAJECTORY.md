# WP-C3 共同可测转移与完整轨迹（GCT-T124）

沿用 T123 的可数有限尺度与相容序列空间。每层使用同一指令类型。要求对任意相邻层、指令及细层当前状态，先运行细层核再投影，与从该当前状态的粗层投影运行粗层核，得到完全相同的单步概率律。相容性检查作用于每个当前状态。[本轮设计](../docs/superpowers/specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-c3-多尺度共同转移与完整轨迹) · [T123 共同初态](2026-11-25-WP-C2-PROJECTIVE-INITIAL-LAW.md)

## 转移与时间轨迹

`globalTransition` 对每个相容当前状态，把各层单步边缘作为 T123 的输入，得到唯一的共同下一状态律。为证明核的可测性，把每个输出律送入积空间。有限柱集的概率由其中最细层的读出确定，因此是当前状态适当层坐标的可测函数。生成积可测结构的柱集组成 π 系统，据此得到对任意可测事件的行可测性。再利用可测嵌入把输出恢复到相容序列空间。只要一个候选转移在某个相容状态的各层边缘一致，其该行就由全部坐标确定。任何候选共同转移也必须在该状态满足相邻投影相容。[共同转移证明](../GCT/Branching/ProjectiveTransition.lean)

`scheduledTrajectoryKernel_map` 对固定的共享指令序列，从时刻零开始比较时间轨迹。对任意已有前缀，单步核追加新的状态。追加与逐坐标读出可交换，因此归纳得到任意有限联合前缀相同，再由 T120 得到完整路径概率相同。`exists_common_trajectory` 结合 T123 的共同初态。先混合各初态的共同轨迹再观察一个尺度，与先投影初态再运行该尺度的局部轨迹，有相同完整联合律。固定初态在时刻零为自身的 Dirac 律，混合初态在时刻零恢复原初态律。[时间投影](../GCT/Branching/TrajectoryProjection.lean) · [共同生成](../GCT/Branching/ProjectiveTrajectory.lean)

## 同一套模型的精确对照

- **日期、初态和随机转移。** 每层记录同一个日期、逐级加长的布尔前缀和持续的隐藏位。用原快照接口验证日期为真且各公开坐标为假的快照可实现。隐藏位不同的两个初始状态各有质量 `1/2`。保持指令维持状态，随机指令以 `1/2` 概率翻转所有公开坐标，其余情况下保持。日期和隐藏位保持。相邻边缘精确相容，定理可应用到固定初态和混合初态的完整轨迹。
- **静态相容与动态冲突。** 沿用同一静态尺度和同一初态，修改零层的随机指令。隐藏位为真时，零层与一层仍然相容。隐藏位为假时，指定的零层改变事件在细层投影下概率为 `1/2`，零层规则给出的概率为 `0`。两个当前状态都有正初始质量。Lean 证明没有共同核能复现这组规则。
- **联合公开路径不可辨识。** 对任意两方共用的预定指令序列，两种隐藏初态的全部公开尺度联合路径律相同。一旦增加隐藏位读出，时刻零的同一可测事件在两个初态下概率分别是 `0` 和 `1`。[同一模型的形式化见证](../Examples/ProjectiveTrajectory.lean)

结论适用于给定空间和共享的预定指令。数学上可以用这种构造研究局部规则何时属于同一个生成过程，以及开放哪些读出才能辨识其状态。现实归因仍须以可区分的竞争预测和独立观测来判断。[经验资料与评分限制](2026-11-25-WP-E1-EMPIRICAL-SCORING-READINESS.md)

## 独立 Lean 验收输入

以下输入分别在固定工具链下执行 `lake env lean --stdin -DwarningAsError=true`。

### 共同核的归一、投影和唯一性

输入 SHA-256 为 `90bc629800b53311d614b4610576929ca2c34d383b5390373d22494be83e438c`。

```lean
import GCT.Branching.ProjectiveTransition

namespace KernelAcceptance

open GCT.Branching.ProjectiveLaw MeasureTheory ProbabilityTheory

variable {Level : ℕ → Type*} {Action : Type*}
variable [∀ n, Fintype (Level n)] [∀ n, MeasurableSpace (Level n)]
  [∀ n, DiscreteMeasurableSpace (Level n)]
variable (project : (n : ℕ) → Level (n + 1) → Level n)
variable (surjective : ∀ n, Function.Surjective (project n))
variable (step : (n : ℕ) → Action → Kernel (Level n) (Level n))
variable [∀ n a, IsMarkovKernel (step n a)]
variable (commutes : CommutingRows project step)

example (a : Action) : IsMarkovKernel (globalTransition project surjective step commutes a) :=
  inferInstance

example (a : Action) (x : Compatible project) :
    globalTransition project surjective step commutes a x Set.univ = 1 :=
  measure_univ

example (a : Action) (n : ℕ) (x : Compatible project) :
    (globalTransition project surjective step commutes a x).map (coordinate project n) =
      step n a (coordinate project n x) :=
  globalTransition_marginal project surjective step commutes a n x

example (a : Action) (x : Compatible project) (law : Measure (Compatible project))
    (marginals : ∀ n, law.map (coordinate project n) = step n a (coordinate project n x)) :
    law = globalTransition project surjective step commutes a x :=
  globalTransition_row_unique project surjective step commutes a x law marginals

example (a : Action) (other : Kernel (Compatible project) (Compatible project))
    (marginals : ∀ n x, (other x).map (coordinate project n) = step n a (coordinate project n x)) :
    other = globalTransition project surjective step commutes a :=
  globalTransition_unique project surjective step commutes a other marginals

example (a : Action) (x : Compatible project)
    (other : Kernel (Compatible project) (Compatible project))
    (marginals : ∀ n, (other x).map (coordinate project n) = step n a (coordinate project n x))
    (n : ℕ) :
    (step (n + 1) a (coordinate project (n + 1) x)).map (project n) =
      step n a (coordinate project n x) :=
  commutingRows_at_state_of_marginals project step a x other marginals n

#print axioms CommutingRows
#print axioms globalTransition
#print axioms globalTransition_marginal
#print axioms globalTransition_isMarkov
#print axioms globalTransition_row_unique
#print axioms globalTransition_unique
#print axioms commutingRows_at_state_of_marginals

end KernelAcceptance
```

### 任意可测读出的完整固定及混合路径

输入 SHA-256 为 `cc4abdf9fa7956397cc752e844108f37ea871ff3eccc25b914372a80ce0103fe`。

```lean
import GCT.Branching.TrajectoryProjection

open MeasureTheory ProbabilityTheory GCT.Branching

variable {S R A : Type*} [MeasurableSpace S] [MeasurableSpace R]
variable (step : A → Kernel S S) (localStep : A → Kernel R R)
  [∀ a, IsMarkovKernel (step a)] [∀ a, IsMarkovKernel (localStep a)] (schedule : ℕ → A)
  {read : S → R} (hr : Measurable read) (h : ∀ a x, (step a x).map read = localStep a (read x))
  (initial : Measure S) [IsProbabilityMeasure initial]

example : (scheduledTrajectoryKernel step schedule).map (fun p t => read (p t)) =
    (scheduledTrajectoryKernel localStep schedule).comap read hr :=
  scheduledTrajectoryKernel_map step localStep schedule hr h
example : ((scheduledTrajectoryKernel step schedule) ∘ₘ initial).map (fun p t => read (p t)) =
    (scheduledTrajectoryKernel localStep schedule) ∘ₘ initial.map read :=
  scheduledTrajectory_mixture_map step localStep schedule hr h initial
example : ((scheduledTrajectoryKernel step schedule) ∘ₘ initial).map (fun p => p 0) = initial :=
  scheduledTrajectory_mixture_zero step schedule initial
example (x : S) : (scheduledTrajectoryKernel step schedule x).map (fun p => p 0) = Measure.dirac x :=
  scheduledTrajectoryKernel_zero step schedule x
```

### 多尺度共同轨迹接口

输入 SHA-256 为 `7693daaf223d7098e406536e48fd5a04c9f5020d94dc167ebe9e1db8de65218e`。

```lean
import GCT.Branching.ProjectiveTrajectory

open MeasureTheory ProbabilityTheory GCT.Branching GCT.Branching.ProjectiveLaw

variable {Level : ℕ → Type*} {Action : Type*}
variable [∀ n, Fintype (Level n)] [∀ n, MeasurableSpace (Level n)]
variable [∀ n, DiscreteMeasurableSpace (Level n)]
variable (project : (n : ℕ) → Level (n + 1) → Level n)
variable (surjective : ∀ n, Function.Surjective (project n))
variable (step : (n : ℕ) → Action → Kernel (Level n) (Level n))
variable [∀ n a, IsMarkovKernel (step n a)]
variable (commutes : CommutingRows project step) (schedule : ℕ → Action)

example (n : ℕ) (start : Compatible project) :
    (globalTrajectoryKernel project surjective step commutes schedule start).map
      (fun path t => coordinate project n (path t)) =
    scheduledTrajectoryKernel (step n) schedule (coordinate project n start) :=
  globalTrajectory_projection project surjective step commutes schedule n start

example (start : Compatible project) :
    (globalTrajectoryKernel project surjective step commutes schedule start).map
      (fun path => path 0) = Measure.dirac start :=
  globalTrajectory_fixed_zero project surjective step commutes schedule start

example (initial : Measure (Compatible project)) [IsProbabilityMeasure initial] :
    (globalTrajectoryKernel project surjective step commutes schedule ∘ₘ initial).map
      (fun path => path 0) = initial :=
  globalTrajectory_initial project surjective step commutes schedule initial

example (marginal : (n : ℕ) → Measure (Level n)) [∀ n, IsProbabilityMeasure (marginal n)]
    (agrees : ∀ n, (marginal (n+1)).map (project n) = marginal n) :
    ∃ initial : Measure (Compatible project), IsProbabilityMeasure initial ∧
      (∀ n, initial.map (coordinate project n) = marginal n) ∧
      ∀ n, (globalTrajectoryKernel project surjective step commutes schedule ∘ₘ initial).map
        (fun path t => coordinate project n (path t)) =
      scheduledTrajectoryKernel (step n) schedule ∘ₘ marginal n :=
  exists_common_trajectory project surjective step commutes schedule marginal agrees
```

### 统一模型和定量反例

输入 SHA-256 为 `ce199422034e4b6dac1d30fc28dc21d85771b7e358519fcd8b65492bdbebe8d9`。

```lean
import Examples.ProjectiveTrajectory

open GCT.Branching GCT.Branching.ProjectiveLaw GCT.Examples.ProjectiveTrajectory
open MeasureTheory ProbabilityTheory
open scoped ENNReal

example (n : ℕ) : Function.Surjective (truncate n) := truncate_surjective n

example (n : ℕ) (x : Scale n) : step n .randomize x {flipLevel x} = 1 / 2 :=
  randomize_flip_probability n x

example : ∃ x : State, datedSnapshot date (coordinate truncate) x = savedSnapshot :=
  saved_snapshot_attained

example (n : ℕ) : initialLaw.map (coordinate truncate n) = initialMarginal n :=
  initialLaw_marginal n

example (schedule : ℕ → Action) :
    publicTrajectory schedule (start false) = publicTrajectory schedule (start true) :=
  hidden_starts_public_trajectory_eq schedule

example (schedule : ℕ → Action) :
    expandedTrajectory schedule (start false) {path | (path 0).2 = true} = 0 ∧
    expandedTrajectory schedule (start true) {path | (path 0).2 = true} = 1 :=
  expanded_hidden_time_zero schedule

example : ¬ ∃ global : Kernel State State,
    ∀ n x, (global x).map (coordinate truncate n) =
      conflictingStep n .randomize (coordinate truncate n x) :=
  conflicting_step_no_common_kernel

example : initialLaw {start false} = 1 / 2 ∧ initialLaw {start true} = 1 / 2 :=
  initialLaw_two_atoms

example (action : Action) (x : State) :
    (commonStep action x).map (fun y => (date y, hidden y)) = Measure.dirac (date x, hidden x) :=
  common_step_preserves_date_hidden action x

example (x : State) : 0 < commonStep .randomize x {flipState x} := by
  rw [common_randomize_flip_probability]
  exact ENNReal.div_pos (by norm_num) (by simp)

example (schedule : ℕ → Action) (n : ℕ) (x : State) :
    (trajectory schedule x).map (fun path t => coordinate truncate n (path t)) =
      scheduledTrajectoryKernel (step n) schedule (coordinate truncate n x) :=
  trajectory_projection schedule n x

example (schedule : ℕ → Action) : IsProbabilityMeasure (mixedTrajectory schedule) :=
  inferInstance

example (schedule : ℕ → Action) (n : ℕ) :
    (mixedTrajectory schedule).map (fun path t => coordinate truncate n (path t)) =
      scheduledTrajectoryKernel (step n) schedule ∘ₘ initialMarginal n :=
  mixed_trajectory_projection schedule n

example (schedule : ℕ → Action) :
    (mixedTrajectory schedule).map (fun path => path 0) = initialLaw :=
  mixed_trajectory_zero schedule

example :
    ((conflictingStep 1 .randomize (coordinate truncate 1 (start false))).map (truncate 0))
      {flipLevel (coordinate truncate 0 (start false))} = 1 / 2 ∧
    conflictingStep 0 .randomize (coordinate truncate 0 (start false))
      {flipLevel (coordinate truncate 0 (start false))} = 0 :=
  conflicting_step_masses

example :
    (conflictingStep 1 .randomize (coordinate truncate 1 (start true))).map (truncate 0) =
      conflictingStep 0 .randomize (coordinate truncate 0 (start true)) :=
  conflicting_step_agrees_at_hidden_true
```

## 综合复验

从 Git 源码树 `04b1ead86e758d19994da14ca98b24aba1081433` 展开隔离目录，核对 Lean `4.19.0`、九个固定依赖提交和源码摘要。从空项目构建目录重建全部 304 个项目模块并重放三包共九份 Lean 输入、55 项断言，其中本包 30 项。全项目标准基础依赖审计检查了 5109 项声明。另对 WP-C3 的四个新模块及复用调整所在的 WP-C2 模块审计了 164 项声明，沿用原白名单。源码和配置摘要在复验前后一致。独立审查验证了固定初态与混合初态的时刻零，以及任意两时刻、任意两个有序尺度上的联合混合轨迹。[综合复验脚本](../scripts/replay_conditional_common_generation.sh) · [全轮报告](../docs/CONDITIONAL_COMMON_GENERATION.md)
