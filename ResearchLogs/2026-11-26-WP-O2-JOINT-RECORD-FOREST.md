# WP-O2 联合记录的森林判据（GCT-T126）

固定共同日程和有限时域。把允许的甲乙记录对组成有限边集 `E`，甲乙记录为两个带标签的顶点类型。所辨识的是 `E` 上每个配对的质量。即使记录域为无限，只要允许边集有限，下面的判据仍适用。[WP-O1 叶消去](2026-11-25-WP-O1-JOINT-RECORD-IDENTIFIABILITY.md) · [续研设计](../docs/superpowers/specs/2026-11-25-unity-joint-records-design.md#wp-o2-森林循环与必要补测)

## 充要条件及同步补测

若支持图无环且仍有边，存在最长的非空简单路径。路径终端的另一个邻点如在路径外，会使路径延长。如在路径内，则沿现有路径和沿这条边会有两条不同简单路径。这与无环性冲突。因此可以找到一个只接一条边的端点。删边并归纳即满足 T125 的叶消去条件。证明处理任意有限边集和不同类型记录，并覆盖空图与不连通的森林。[二部支持图](../GCT/Branching/JointRecordSupportGraph.lean) · [叶消去](../GCT/Branching/JointRecordForestPeeling.lean)

任意简单环都有交错的两组边。沿环行走，记左到右为正，右到左为负。每个顶点的边缘符号和为零，遍历边的权重绝对值为 1，环外为零。将正、负部分分别归一，得到边缘完全相同、支持不相交的两份概率律，总变差精确为 `1`。两份律都只用所选环的边。这证明无环性与「两侧边缘普遍识别联合」等价。[有向环权重](../GCT/Branching/JointRecordCycle.lean) · [联合概率构造](../GCT/Branching/JointRecordForest.lean)

给定额外实测的允许配对集 `M`，两侧边缘加这些配对的质量能够唯一识别所有允许边，当且仅当 `E \ M` 无环。充分性把已知配对质量从两侧边缘扣掉，再消去剩余叶边。必要性在尚未测到的环上构造两份概率律，使其在 `M` 的质量同为零。若每次补测的是一个选定配对，最少数量就是总边数减去可保留的最大无环子集大小。定理量化允许支持上的全部概率律。对概率受限的已选生成器，须额外核对环形见证是否由该生成器容许的先验或机制产生。[补测充要条件](../GCT/Branching/JointRecordForest.lean)

## 精确算例

- **不连通森林。** 三条边分属两个连通部分，另有未使用的记录值。两侧边缘仍足以恢复。
- **四边与六边环。** 四边沿用 T125 对照。六边各组交错边有三条，在每组分配 `1/3` 可得相同边缘和总变差 1。测到环上的 `(0,0)` 后，剩余为可逐叶删除的路径。
- **可失败的补测。** 从六边环另加允许配对 `(0,2)`。若只测这个新配对，环上的两份概率律仍有相同已测数据。再测 `(0,0)` 后剩余森林，恢复唯一。[全部算例](../Examples/JointRecordForest.lean)

## 独立 Lean 验收输入

分别送入 `lake env lean --stdin -DwarningAsError=true`。

### 支持图

输入 SHA-256 为 `6835be96e6a0a5ffa00c10783e16dab1cb27f8d91e45f615190691987d7d9e2f`。

```lean
import GCT.Branching.JointRecordSupportGraph

open GCT.Branching.JointRecord

example {L R : Type*} (edges : Finset (L × R)) (l : L) (r : R) :
    (supportGraph edges).Adj (Sum.inl l) (Sum.inr r) ↔ (l,r) ∈ edges :=
  supportGraph_adj_inl_inr edges l r

example {L R : Type*} {e f : Finset (L × R)} (h : e ⊆ f) :
    supportGraph e ≤ supportGraph f :=
  supportGraph_mono h
```

### 异型与不连通森林

输入 SHA-256 为 `56e424ec5facfa86eb6ff3285db2c866f4f9b3f86b8c92d5a375f6805564ee62`。

```lean
import GCT.Branching.JointRecordForestPeeling

open GCT.Branching.JointRecord

example {L R : Type*} [DecidableEq L] [DecidableEq R] {s : Finset (L × R)}
    (h : (supportGraph s).IsAcyclic) : LeafPeelable s := leafPeelable_of_isAcyclic h

private theorem smallSupport {L R : Type*} [DecidableEq L] [DecidableEq R] (s : Finset (L × R))
    (size : s.card ≤ 2) : (supportGraph s).IsAcyclic := by
  classical
  intro v p hc
  have sub : p.edges.toFinset ⊆ s.map taggedEdge := by
    intro e he
    have hem := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [supportGraph_edgeSet] at hem
    exact hem
  have bound : p.length ≤ s.card := by
    simpa [List.toFinset_card_of_nodup hc.isTrail.edges_nodup] using Finset.card_le_card sub
  have := hc.three_le_length
  omega

example : LeafPeelable (∅ : Finset (Nat × Bool)) :=
  leafPeelable_of_isAcyclic (smallSupport _ (by decide))

example : LeafPeelable ({(3,false), (10,true)} : Finset (Nat × Bool)) :=
  leafPeelable_of_isAcyclic (smallSupport _ (by decide))

#print axioms GCT.Branching.JointRecord.leafPeelable_of_isAcyclic
```

### 任意指定环

输入 SHA-256 为 `17975f3d47ff2471fb33a4606c8711c4aabc4688eea39fb42d1bb65b68437dc9`。

```lean
import GCT.Branching.JointRecordCycle
open GCT.Branching.JointRecord
example {L R : Type*} [DecidableEq L] [DecidableEq R] {edges : Finset (L × R)}
    {a : Sum L R} (p : (supportGraph edges).Walk a a) (hp : p.IsCycle) :
    ∃ e ∈ edges, walkWeight p e ≠ 0 := exists_nonzero_walkWeight_of_isCycle p hp
```

### 一般充要条件

输入 SHA-256 为 `e97569a7dc0d63e9b2842b2c45ebceba793feddf5b1d196eb4a6e37b3052e104`。

```lean
import GCT.Branching.JointRecordForest

open GCT.Branching.JointRecord GCT.Entropy

example {L R : Type*} [DecidableEq L] [DecidableEq R] (edges : Finset (L × R)) :
    LeafPeelable edges ↔ (supportGraph edges).IsAcyclic :=
  leafPeelable_iff_isAcyclic edges

example {L R : Type*} [DecidableEq L] [DecidableEq R] {edges measured : Finset (L × R)}
    (allowed : measured ⊆ edges) :
    IdentifiesJoint edges measured ↔ (supportGraph (edges \ measured)).IsAcyclic :=
  identifiesJoint_iff_isAcyclic allowed

example {L R : Type*} [DecidableEq L] [DecidableEq R] {edges : Finset (L × R)}
    (cycle : ¬ (supportGraph edges).IsAcyclic) :
    ∃ first second : Distribution edges,
      (∀ l, leftMass edges first.mass l = leftMass edges second.mass l) ∧
      (∀ r, rightMass edges first.mass r = rightMass edges second.mass r) ∧
      totalVariation first second = 1 :=
  disjoint_laws_of_not_acyclic cycle

example {L R : Type*} [DecidableEq L] [DecidableEq R] {edges : Finset (L × R)}
    {v : Sum L R} (p : (supportGraph edges).Walk v v) (cycle : p.IsCycle) :
    ∃ first second : Distribution edges,
      (∀ l, leftMass edges first.mass l = leftMass edges second.mass l) ∧
      (∀ r, rightMass edges first.mass r = rightMass edges second.mass r) ∧
      (∀ e, taggedEdge e ∉ p.edges → first.mass e = 0 ∧ second.mass e = 0) ∧
      totalVariation first second = 1 :=
  disjoint_laws_of_cycle p cycle
```

### 精确多边形与补测

输入 SHA-256 为 `8e32a6d17020c12938b79e10448ffc9187a60701dca870bb57efa8655baedbf3`。

```lean
import Examples.JointRecordForest

open GCT.Branching.JointRecord GCT.Entropy
open GCT.Examples.JointRecordForest

example : IdentifiesJoint disconnectedSupport ∅ := disconnected_support_identified

example : ¬ IdentifiesJoint GCT.Examples.JointRecordIdentifiability.rectangle ∅ :=
  rectangle_marginals_do_not_identify

example (vertex : Fin 3) :
    leftMass sixCycle sixCycleDiagonal.mass vertex = 1 / 3 ∧
    leftMass sixCycle sixCycleShifted.mass vertex = 1 / 3 ∧
    rightMass sixCycle sixCycleDiagonal.mass vertex = 1 / 3 ∧
    rightMass sixCycle sixCycleShifted.mass vertex = 1 / 3 :=
  six_cycle_fair_marginals vertex

example : totalVariation sixCycleDiagonal sixCycleShifted = 1 := six_cycle_total_variation

example : IdentifiesJoint sixCycle {(0, 0)} := six_cycle_one_measurement_identifies

example : ¬ IdentifiesJoint extendedSixCycle {(0, 2)} :=
  measuring_extra_atom_does_not_identify

example : (2 : Fin 3) ∉ disconnectedSupport.image Prod.snd := by
  norm_num [disconnectedSupport, Fin.ext_iff]

example : (Finset.card sixCycle) = 6 := by decide

example :
    sixCycleDiagonal.mass (0, 0) = 1 / 3 ∧ sixCycleDiagonal.mass (1, 1) = 1 / 3 ∧
    sixCycleDiagonal.mass (2, 2) = 1 / 3 ∧ sixCycleDiagonal.mass (0, 1) = 0 ∧
    sixCycleDiagonal.mass (1, 2) = 0 ∧ sixCycleDiagonal.mass (2, 0) = 0 ∧
    sixCycleShifted.mass (0, 0) = 0 ∧ sixCycleShifted.mass (1, 1) = 0 ∧
    sixCycleShifted.mass (2, 2) = 0 ∧ sixCycleShifted.mass (0, 1) = 1 / 3 ∧
    sixCycleShifted.mass (1, 2) = 1 / 3 ∧ sixCycleShifted.mass (2, 0) = 1 / 3 := by
  norm_num [sixCycleDiagonal, sixCycleShifted, Fin.ext_iff, Fin.val_add, Fin.coe_ofNat_eq_mod]

example :
    ∃ first second : Distribution extendedSixCycle,
      (∀ vertex, leftMass extendedSixCycle first.mass vertex =
        leftMass extendedSixCycle second.mass vertex) ∧
      (∀ vertex, rightMass extendedSixCycle first.mass vertex =
        rightMass extendedSixCycle second.mass vertex) ∧
      first.mass (0, 2) = 0 ∧ second.mass (0, 2) = 0 ∧
      totalVariation first second = 1 := by
  have cycle : ¬ (supportGraph sixCycle).IsAcyclic :=
    fun forest => six_cycle_marginals_do_not_identify ((identifiesJoint_empty_iff_isAcyclic _).mpr forest)
  obtain ⟨weights, leftZero, rightZero, nonzero⟩ := exists_balanced_weights_of_not_acyclic cycle
  have included : sixCycle ⊆ extendedSixCycle := Finset.subset_insert _ _
  obtain ⟨first, second, leftEq, rightEq, outside, distance⟩ :=
    disjoint_laws_of_balanced_weights included leftZero rightZero nonzero
  exact ⟨first, second, leftEq, rightEq, (outside (0, 2) (by decide)).1,
    (outside (0, 2) (by decide)).2, distance⟩

example : IdentifiesJoint extendedSixCycle {(0, 0), (0, 2)} := by
  apply (identifiesJoint_iff_isAcyclic (by decide)).mpr
  have residual : extendedSixCycle \ {(0, 0), (0, 2)} = sixCycle \ {(0, 0)} := by decide
  rw [residual]
  exact (identifiesJoint_iff_isAcyclic (by decide)).mp six_cycle_one_measurement_identifies

#print axioms disconnectedSupport
#print axioms sixCycle
#print axioms extendedSixCycle
#print axioms disconnected_support_acyclic
#print axioms disconnected_support_identified
#print axioms rectangle_marginals_do_not_identify
#print axioms sixCycleDiagonal
#print axioms sixCycleShifted
#print axioms six_cycle_fair_marginals
#print axioms six_cycle_total_variation
#print axioms six_cycle_marginals_do_not_identify
#print axioms six_cycle_one_measurement_identifies
#print axioms measuring_extra_atom_does_not_identify
```

## 版本与验收

固定 Lean `4.19.0`、Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。隔离源码树 `a3abc75f11f19a32a88ae1677600cf1dbb1aed52` 核对九个依赖及源码配置摘要，从空项目构建目录重新生成新模块。词面检查覆盖 312 个 Lean 文件、311 个项目模块。五份独立输入共 21 项断言通过。专项依赖审计通过新增模块的 108 项声明，源码和配置摘要未变。工作区全项目构建及独立规格、代码审查也通过。
