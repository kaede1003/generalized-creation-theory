# WP-O1 个体记录对有限联合律的辨识（GCT-T125）

固定共同约定的动作和有限时域。设 `E` 为所有允许的左、右记录对。记录可以是各自的完整有限轨迹，两个记录域可以不同。能否由各人各自的观测概率恢复共同记录，取决于已知的 `E` 与可实现的概率律。[本轮设计](../docs/superpowers/specs/2026-11-25-unity-joint-records-design.md) · [三部作品的文字线索](2026-11-25-UNITY-SOURCE-REVIEW.md)

## 可逐次消去叶边的充分条件

`LeafPeelable` 表示有限允许配对可逐步删空，且每次删除时，该边至少有一端只在这一条边上出现。两个权重表若每个左记录和右记录对应的边缘和都相同，则该唯一边的两个权重相同。从两侧的相关边缘和扣去这一质量后，剩余边仍满足两类边缘和相同。对消去序列归纳，得到每条允许边上的质量一致。证明允许实权重并覆盖空支持及不同的记录类型。概率版沿用已有的归一有限分布。权重函数在支持外的值不参与边缘求和。[Lean 判据](../GCT/Branching/JointRecordIdentifiability.lean)

三边见证 `{(0,0),(0,1),(1,1)}` 使用左右两种消去。独立输入用质量 `1/6,1/3,1/2` 检查三条边的恢复，在缺失配对上给两个权重表不同的数值。该包的充分条件比仅匹配个体概率更强，它利用了允许配对的结构。[具体算例](../Examples/JointRecordIdentifiability.lean)

## 同一边缘的精确同步反例

在四个布尔配对上，一份律把质量各一半给两个对角配对，另一份各一半给两个非对角配对。两侧概率均为公平布尔律。在相同的同步比较中，事件「两侧相等」的概率分别为 `1` 和 `0`，总变差为 `1`。个体律的相等可以与联合律的最大差异共存。这一对照区分了同步观测能够测到的联合规律，源的内部机制仍需额外观测或干预。WP-O2 将核对一般偶环、森林充要条件和必要补测。[精确概率和总变差](../Examples/JointRecordIdentifiability.lean) · [后续边界](../docs/superpowers/specs/2026-11-25-unity-joint-records-design.md#wp-o2-森林循环与必要补测)

## 独立 Lean 验收输入

以下三份输入分别送入 `lake env lean --stdin -DwarningAsError=true`。

### 一般有符号权重与概率

输入 SHA-256 为 `b296ff7efbc237fc0108c0cdc3b87486bfc42ca5d09b4a29c92c82e7021cec60`。

```lean
import GCT.Branching.JointRecordIdentifiability

open GCT.Branching.JointRecord
open GCT.Entropy

example (first second : Nat × Bool → ℝ) :
    ∀ edge ∈ (∅ : Finset (Nat × Bool)), first edge = second edge := by
  exact eq_weights_of_leafPeelable LeafPeelable.empty first second
    (fun coordinate => by simp [leftMass]) (fun coordinate => by simp [rightMass])

private def edges : Finset (Nat × Bool) := {(3, false), (3, true), (7, true)}

private theorem peeled : LeafPeelable edges := by
  change LeafPeelable (insert (3, false) (insert (3, true) (insert (7, true) ∅)))
  apply LeafPeelable.addRight
  · simp
  apply LeafPeelable.addLeft
  · simp
  exact LeafPeelable.addRight (by simp) LeafPeelable.empty

example (first second : Nat × Bool → ℝ)
    (leftEq : ∀ x, leftMass edges first x = leftMass edges second x)
    (rightEq : ∀ y, rightMass edges first y = rightMass edges second y) :
    first (3, true) = second (3, true) :=
  eq_weights_of_leafPeelable peeled first second leftEq rightEq (3, true) (by decide)

private noncomputable def positiveLaw : Distribution edges where
  mass edge := if edge = (3, false) then 1 / 2 else 1 / 4
  nonnegative edge _ := by split <;> positivity
  normalized := by
    unfold edges
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num

example (law : Distribution edges)
    (leftEq : ∀ x, leftMass edges law.mass x = leftMass edges positiveLaw.mass x)
    (rightEq : ∀ y, rightMass edges law.mass y = rightMass edges positiveLaw.mass y) :
    law.mass (3, true) = 1 / 4 := by
  have massEq := eq_law_masses_of_leafPeelable peeled law positiveLaw leftEq rightEq
    (3, true) (by decide)
  simpa [positiveLaw] using massEq
```

### 布尔支持与精确对照

输入 SHA-256 为 `73f5f22288f0feeb1ee066db4848e0b727f24bef70e61bfdee0d3c6d0a79905c`。

```lean
import Examples.JointRecordIdentifiability

open GCT.Branching GCT.Branching.JointRecord GCT.Entropy
open GCT.Examples.JointRecordIdentifiability

example : threeEdges = {(true, true), (false, true), (false, false)} := rfl

example (first second : Distribution threeEdges)
    (leftEq : ∀ bit, leftMass threeEdges first.mass bit = leftMass threeEdges second.mass bit)
    (rightEq : ∀ bit, rightMass threeEdges first.mass bit = rightMass threeEdges second.mass bit) :
    ∀ edge ∈ threeEdges, first.mass edge = second.mass edge :=
  three_edge_law_recovery first second leftEq rightEq

example : rectangle = Finset.univ := rectangle_eq_univ

example (bit : Bool) :
    leftMass rectangle diagonalLaw.mass bit = 1 / 2 ∧
    leftMass rectangle offDiagonalLaw.mass bit = 1 / 2 ∧
    rightMass rectangle diagonalLaw.mass bit = 1 / 2 ∧
    rightMass rectangle offDiagonalLaw.mass bit = 1 / 2 :=
  rectangle_fair_marginals bit

example :
    eventProbability diagonalLaw id pairEqual = 1 ∧
    eventProbability offDiagonalLaw id pairEqual = 0 :=
  rectangle_equality_event

example : totalVariation diagonalLaw offDiagonalLaw = 1 := rectangle_total_variation

private noncomputable def pathLaw (outside : ℝ) : Distribution threeEdges where
  mass
    | (false, false) => 1 / 6
    | (false, true) => 1 / 3
    | (true, true) => 1 / 2
    | (true, false) => outside
  nonnegative := by
    rintro ⟨left, right⟩ listed
    cases left <;> cases right <;> norm_num [threeEdges] at listed ⊢
  normalized := by norm_num [threeEdges, Finset.sum_insert]

example :
    (∀ edge ∈ threeEdges, (pathLaw (-7)).mass edge = (pathLaw 11).mass edge) ∧
    (pathLaw (-7)).mass (true, false) ≠ (pathLaw 11).mass (true, false) := by
  refine ⟨three_edge_law_recovery _ _ ?_ ?_, ?_⟩
  · intro bit
    cases bit <;> norm_num [leftMass, pathLaw, threeEdges, Finset.sum_filter, Finset.sum_insert]
  · intro bit
    cases bit <;> norm_num [rightMass, pathLaw, threeEdges, Finset.sum_filter, Finset.sum_insert]
  · norm_num [pathLaw]

example :
    diagonalLaw.mass (false, false) = 1 / 2 ∧ diagonalLaw.mass (false, true) = 0 ∧
    diagonalLaw.mass (true, false) = 0 ∧ diagonalLaw.mass (true, true) = 1 / 2 ∧
    offDiagonalLaw.mass (false, false) = 0 ∧ offDiagonalLaw.mass (false, true) = 1 / 2 ∧
    offDiagonalLaw.mass (true, false) = 1 / 2 ∧ offDiagonalLaw.mass (true, true) = 0 := by
  norm_num [diagonalLaw, offDiagonalLaw]

#print axioms threeEdges
#print axioms rectangle
#print axioms three_edges_leaf_peelable
#print axioms three_edge_law_recovery
#print axioms rectangle_eq_univ
#print axioms diagonalLaw
#print axioms offDiagonalLaw
#print axioms rectangle_fair_marginals
#print axioms rectangle_equality_event
#print axioms rectangle_total_variation
```

### 独立的域外权重和不可消去对照

输入 SHA-256 为 `7d5581fda71e9f13f6473f67121c3ef06e2f31316a366f58eb750f49ce19b857`。

```lean
import Examples.JointRecordIdentifiability
open GCT.Branching.JointRecord GCT.Examples.JointRecordIdentifiability
namespace BoundaryProbe
private def one : Finset (Bool × ℕ) := {(false, 4)}
private noncomputable def f (_ : Bool × ℕ) : ℝ := -3
private noncomputable def g (z : Bool × ℕ) : ℝ := if z = (false, 4) then -3 else 71
example : (∀ x, leftMass one f x = leftMass one g x) ∧
    (∀ y, rightMass one f y = rightMass one g y) ∧
    (∀ z ∈ one, f z = g z) ∧ f (true, 9) ≠ g (true, 9) := by
  have leftEq (x : Bool) : leftMass one f x = leftMass one g x := by
    apply Finset.sum_congr rfl
    intro z listed
    have : z = (false, 4) := Finset.mem_singleton.mp (Finset.mem_filter.mp listed).1
    simp [this, f, g]
  have rightEq (y : ℕ) : rightMass one f y = rightMass one g y := by
    apply Finset.sum_congr rfl
    intro z listed
    have : z = (false, 4) := Finset.mem_singleton.mp (Finset.mem_filter.mp listed).1
    simp [this, f, g]
  have peel : LeafPeelable one := LeafPeelable.addRight (by simp) LeafPeelable.empty
  exact ⟨leftEq, rightEq, eq_weights_of_leafPeelable peel f g leftEq rightEq, by norm_num [f,g]⟩
example : ¬ LeafPeelable rectangle := by
  intro peel
  have eql (b : Bool) := (rectangle_fair_marginals b).1.trans (rectangle_fair_marginals b).2.1.symm
  have eqr (b : Bool) := (rectangle_fair_marginals b).2.2.1.trans (rectangle_fair_marginals b).2.2.2.symm
  have eq := eq_law_masses_of_leafPeelable peel diagonalLaw offDiagonalLaw eql eqr (false, false) (by simp [rectangle])
  norm_num [diagonalLaw, offDiagonalLaw] at eq
end BoundaryProbe
```

## 构建与独立复验

Lean `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。词面检查覆盖 307 个 Lean 文件、306 个项目模块，全库构建通过。将 Git 源码树 `545f9458ef7b4d880eecd70bdf5864dc511feb96` 展开到空项目构建目录，核对九个固定依赖和源码摘要，重建新增两模块后重放三份独立输入，共 13 项断言。新增两模块的内核依赖审计检查了 41 项声明。固定源码及配置摘要未变。独立审查核对了左右两类叶边、非空类型、域外权重区别、四边反例及已有 T113 的适用差别。[Lean 规范](../LEAN_POLICY.md)
