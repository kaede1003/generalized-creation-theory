# WP-C2 多尺度共同初态（GCT-T123）

本包考虑可数个逐级细化的有限尺度。每层给出归一初态概率，且细层到相邻粗层的投影满射。相容状态是层坐标的序列，在每一对相邻尺度上，先取细坐标再投影恰好得到粗坐标。[本轮设计与前提](../docs/superpowers/specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-c2-多尺度共同初态)

## 存在、唯一与闭合法域

存在共同概率律，当且仅当给定初态在每一对相邻尺度上投影相容。对正质量纤维，把下一层的概率限制到该纤维并归一化。对零质量纤维，用满射性选一个可投影到当前坐标的点。这个分支仍给出规范的概率行，且乘以该纤维的零质量后，对下一层边缘的贡献为零。沿尺度使用可数路径核构造联合概率。每一对相邻坐标都以概率一相容，可数交仍有概率一。将测度拉回相容序列空间，就得到以给定层分布为边缘的共同初态。[概率构造](../GCT/Branching/ProjectiveLawExtension.lean) · [相容序列定理](../GCT/Branching/ProjectiveInitialLaw.lean)

在相容序列空间内，任何有限坐标组都由其中的最细坐标确定。两个有限测度若所有单层边缘一致，则所有有限柱集的概率也一致，所以测度相同。空坐标组的概率也由总质量确定。若再指定一个闭合法集，每层给定律对该集的投影赋予质量一，恰等价于全局律对该集合赋予质量一。逐层选取匹配最细坐标的合法见证时，每个较粗坐标最终恒等于参考序列，故见证序列收敛到参考序列。闭性把极限留在合法集内。[有限柱集与闭域证明](../GCT/Branching/ProjectiveInitialLaw.lean)

## 精确见证与失败边界

- **闭域正例。** 状态采用禁止相邻两个真值的有限布尔前缀。将任一合法前缀续一个假，证明截断满射。每层给全假前缀和仅首项为真的前缀各 `1/2`，另一个合法前缀及其非空的细层提升纤维具有质量零。两条全局路径构成闭集，共同概率集中于该闭集。
- **非闭域反例。** 在允许全部布尔前缀的尺度上，每层给全真前缀 Dirac 质量一。各层投影相容，每个有限全真前缀又都可由其后永久为假的路径实现。这样的路径向全真路径收敛。任何具有指定边缘的全局律都将以概率一在每个位置取真，因此无法定义为指定的「最终恒假」域上的归一概率。

这一步把 T121 的点态快照条件推进到概率律，并说明各层概率资料何时唯一确定共同初态。唯一性以选定的相容序列空间和全部坐标为前提。下一步验证随时间变化的局部转移能否在同一个状态空间上共同运行。[正反例源码](../Examples/ProjectiveInitialLaw.lean) · [T121 快照条件](2026-11-25-WP-L3-SNAPSHOT-COMPACTNESS.md) · [WP-C3](../WORK_PACKAGES.md#wp-c3-共同可测转移与完整轨迹)

## 独立 Lean 验收输入

下列输入可分别保存为 Lean 文件，在仓库根目录运行 `lake env lean --stdin -DwarningAsError=true`，并通过标准输入送入文件。

### 一般接口

输入 SHA-256 为 `85877c2d2e7f036cd13d4284eb2f15aaba562a82e24051ad77162d7f700173e0`。

```lean
import GCT.Branching.ProjectiveInitialLaw

open MeasureTheory GCT.Branching.ProjectiveLaw

variable {Level : ℕ → Type*}
variable [∀ n, Fintype (Level n)] [∀ n, MeasurableSpace (Level n)]
variable [∀ n, DiscreteMeasurableSpace (Level n)]
variable (project : (n : ℕ) → Level (n + 1) → Level n)
variable (surj : ∀ n, Function.Surjective (project n))
variable (marginal : (n : ℕ) → Measure (Level n))
variable [∀ n, IsProbabilityMeasure (marginal n)]

example (agrees : ∀ n, (marginal (n+1)).map (project n) = marginal n) :
    ∃! law : Measure (Compatible project),
      IsProbabilityMeasure law ∧ ∀ n, law.map (coordinate project n) = marginal n :=
  exists_unique_initial_law project surj marginal agrees

example (first second : Measure (Compatible project)) [IsFiniteMeasure first]
    (agrees : ∀ n, first.map (coordinate project n) = second.map (coordinate project n)) :
    first = second :=
  law_eq_of_coordinate_laws project first second agrees

example [∀ n, TopologicalSpace (Level n)] [∀ n, DiscreteTopology (Level n)]
    (law : Measure (Compatible project)) [IsProbabilityMeasure law]
    (legal : Set (Compatible project)) (closed : IsClosed legal) :
    law legal = 1 ↔ ∀ n, (law.map (coordinate project n)) (coordinate project n '' legal) = 1 :=
  closed_support_iff project law closed

example :
    (∃! law : Measure (Compatible project),
      IsProbabilityMeasure law ∧ ∀ n, law.map (coordinate project n) = marginal n) ↔
      ∀ n, (marginal (n + 1)).map (project n) = marginal n :=
  exists_unique_initial_law_iff project surj marginal

example {i j : ℕ} (le : i ≤ j) (x : Compatible project) :
    projectTo project le (coordinate project j x) = coordinate project i x :=
  projectTo_coordinate project le x
```

### 正反例复验

输入 SHA-256 为 `3f56fd6f95d12b54ae26b7b1265aaed6444348ad5584f2299c44d27a8c5c9536`。

```lean
import Examples.ProjectiveInitialLaw

open GCT.Examples.ProjectiveInitialLaw MeasureTheory

example (n : ℕ) : Function.Surjective (truncate n) := truncate_surjective n

example (n : ℕ) : marginal n {zeroWord n} = 1 / 2 ∧ marginal n {oneAt n 0} = 1 / 2 :=
  two_distinct_atoms n

example : marginal 1 {oneAt 1 1} = 0 :=
  third_prefix_zero_mass

example : (∃ word, truncate 1 word = oneAt 1 1) ∧
    marginal 2 (truncate 1 ⁻¹' {oneAt 1 1}) = 0 :=
  third_prefix_zero_fiber

example :
    ∃! law : Measure (GCT.Branching.ProjectiveLaw.Compatible truncate),
      IsProbabilityMeasure law ∧
        (∀ n, law.map (GCT.Branching.ProjectiveLaw.coordinate truncate n) = marginal n) ∧
        law legalPaths = 1 :=
  two_path_common_law

example : ¬ IsClosed eventuallyZero := eventuallyZero_not_closed

example : ¬ ∃ law : Measure eventuallyZero, IsProbabilityMeasure law ∧
    ∀ n, law.map (prefixOf n) = localLaw n :=
  no_probability_on_eventually_zero
```

## 构建、复验与依赖审计

固定 Lean `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。全库构建通过，词面检查覆盖 301 个 Lean 文件和 300 个项目模块。将源码树 `febe2a70fce729a2c0e3ed9c0c9d12c53b343044` 展开到隔离目录，核对九个固定依赖和源码摘要，从空项目构建目录编译共同初态与算例，再以警告即错误重放上述 12 项断言。新增三模块的标准基础依赖审计通过 133 项声明。独立审查另核对了任意依赖型尺度、空柱集、空闭合法域以及零质量行的归一与支持。初次审计发现编译器为若干证明辅助定义生成了额外声明。对这些定义禁用执行代码生成后，沿用原审计白名单通过。[审计规范](../LEAN_POLICY.md)
