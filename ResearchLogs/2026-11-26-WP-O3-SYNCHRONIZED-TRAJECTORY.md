# WP-O3 跨时联合轨迹的辨识（GCT-T127）

固定甲乙两套可随时间变化、事前指定的布尔动作。比较同一对日程下的两个隐藏模式。模型从归一的三份独立公平位 `U,V,W` 开始，每个种子质量为 `1/8`。甲在时刻 0、1 的底层值为 `U,V`，乙为 `W,U xor h`。随后底层值恒假。各自的实际读出再异或本时刻的本地动作。[本轮设计](../docs/superpowers/specs/2026-11-25-unity-joint-records-design.md#wp-o3-跨时联合轨迹和可辨识边界) · [Lean 模型](../Examples/SynchronizedTrajectory.lean)

## 个体完整路径与同步跨时对照

`local_path_laws_agree` 比较两个模式在整个可测无限序列空间上的各自路径律。甲从未使用模式，乙可用公平种子中 `U` 的取反保持整个自有序列的概率律。`instantaneous_laws_agree` 同时验证任意时刻的甲乙配对律相同。时刻 0 无模式项，时刻 1 的甲只用 `V`，取反 `U` 可在乙端吸收模式变化。时刻 2 以后两边只读各自的动作。时刻 2 变更任一方的布尔动作，能把相应事件的概率从 0 改为 1。[路径和实际动作见证](../Examples/SynchronizedTrajectory.lean)

对跨时事件，撤掉两次已知的动作异或，再比较甲在时刻 0 的值与乙在时刻 1 的值。事件在两个隐藏模式下有概率 `1` 和 `0`，因此完整联合路径律不同。相等的各人完整记录和所有同时刻配对，仍可能缺失时序相关。独立验收还使用方向相反的局部日程，直接核对未纠正读出的不等事件为 1 对 0。[精确事件](../Examples/SynchronizedTrajectory.lean)

## 两种同层实现

第一种实现由预置共同种子生成两边的轨迹。第二种令甲在时刻零传出从自身读出扣除动作后的位，乙保留本地私有位并在下一时刻使用接收位。每个种子和任意匹配日程下，两种实现产生完全相同的联合路径，所有有限联合前缀自然相同。由此可以区分隐藏模式的跨时规律，但在本包的可测接口内，决定这一规律如何生成仍有两个具体竞争解释。对传递通道的独立干预会改变检验对象，属于后续另外界定的因果问题。[既有因果对照](2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md)

## 独立 Lean 验收输入

以下输入分别用 `lake env lean --stdin -DwarningAsError=true` 检验。

### 任意日程和精确跨时事件

输入 SHA-256 为 `457a82b4227c6affc813242afe79c3f9d9dc42faec979a35748454c8af26cc3d`。

```lean
import Examples.SynchronizedTrajectory

open GCT.Examples.SynchronizedTrajectory MeasureTheory Set
open scoped ENNReal

example : IsProbabilityMeasure seedLaw := inferInstance

example (u v w : Bool) : seedLaw {(u, v, w)} = 1 / 8 :=
  seed_atom (u, v, w)

example (u v w : Set Bool) :
    seedLaw (u ×ˢ (v ×ˢ w)) = fairBit u * (fairBit v * fairBit w) := by
  rw [seedLaw, Measure.prod_prod, Measure.prod_prod]

example (left right : ℕ → Bool) :
    leftLaw false left right = leftLaw true left right ∧
    rightLaw false left right = rightLaw true left right :=
  local_path_laws_agree left right

example (left right : ℕ → Bool) (time : ℕ) :
    instantaneousLaw false left right time = instantaneousLaw true left right time :=
  instantaneous_laws_agree left right time

example (left right : ℕ → Bool) :
    jointLaw false left right (crossTimeAgreement left right) = 1 ∧
    jointLaw true left right (crossTimeAgreement left right) = 0 :=
  cross_time_agreement_probability left right

example (mode : Bool) (left right : ℕ → Bool) :
    leftLaw mode (Function.update left 2 false) right trueAtTwo = 0 ∧
    leftLaw mode (Function.update left 2 true) right trueAtTwo = 1 ∧
    rightLaw mode left (Function.update right 2 false) trueAtTwo = 0 ∧
    rightLaw mode left (Function.update right 2 true) trueAtTwo = 1 := by
  exact ⟨by simpa using (local_action_at_two mode (Function.update left 2 false) right).1,
    by simpa using (local_action_at_two mode (Function.update left 2 true) right).1,
    by simpa using (local_action_at_two mode left (Function.update right 2 false)).2,
    by simpa using (local_action_at_two mode left (Function.update right 2 true)).2⟩

example (mode : Bool) (left right : ℕ → Bool) :
    transferLaw mode left right = jointLaw mode left right :=
  transfer_law_eq_joint_law mode left right

#print axioms fair_bit_atom
#print axioms seed_atom
#print axioms local_path_laws_agree
#print axioms instantaneous_laws_agree
#print axioms cross_time_agreement_probability
#print axioms joint_laws_differ
#print axioms local_action_at_two
#print axioms transfer_path_eq_joint_path
#print axioms transfer_law_eq_joint_law
#print axioms transfer_prefix_laws_agree
```

### 反向动作与整轮独立核查

输入 SHA-256 为 `ec0b03689945b12ded290c985a9ac8f763040a3fe3b81360825c4c2b7c760955`。

```lean
import Examples.JointRecordForest
import Examples.SynchronizedTrajectory
open GCT.Branching.JointRecord GCT.Examples.SynchronizedTrajectory MeasureTheory Set
-- Even an arbitrary finite support on infinite, different ambient types is identified
-- if every forest-complement edge and possibly additional allowed atoms are read.
example {edges tree measured : Finset (ℕ × ℤ)} (covers : edges \ measured ⊆ tree)
    (allowed : measured ⊆ edges) (forest : (supportGraph tree).IsAcyclic) :
    IdentifiesJoint edges measured := by
  apply (identifiesJoint_iff_isAcyclic allowed).2
  intro v walk cycle
  exact forest _ (cycle.mapLe (supportGraph_mono covers))
example (edges : Finset (ℕ × ℤ)) : IdentifiesJoint edges edges := by
  rw [identifiesJoint_iff_isAcyclic (Finset.Subset.refl _), Finset.sdiff_self]
  exact leafPeelable_iff_isAcyclic _ |>.mp LeafPeelable.empty
-- Under an unbalanced schedule, the raw mismatch, instead of raw equality,
-- distinguishes mode false. This tests that the prescribed action correction is essential.
example :
    transferLaw false (fun _ => true) (fun _ => false) {p | (p 1).2 ≠ (p 0).1} = 1 ∧
    transferLaw true (fun _ => true) (fun _ => false) {p | (p 1).2 ≠ (p 0).1} = 0 := by
  have event : crossTimeAgreement (fun _ => true) (fun _ => false) =
      {p : JointPath | (p 1).2 ≠ (p 0).1} := by
    ext p
    cases a : (p 1).2 <;> cases b : (p 0).1 <;>
      simp [crossTimeAgreement, a, b]
  rw [transfer_law_eq_joint_law, transfer_law_eq_joint_law, ← event]
  exact cross_time_agreement_probability _ _
```

## 冻结版本综合复验

Lean `4.19.0` 和九个固定依赖在隔离 Git 源码树 `09e7c80b1c4e0609cff69059a3c69a2737884668` 核验。空项目构建目录重建全部 312 个项目模块，词面检查覆盖 313 个 Lean 文件。三包十份输入共 45 项独立断言通过，其中本包记录 11 项，含异型无限记录域、反向日程和已测原子的独立核查。全项目基础依赖审计通过 5,341 项声明。新增路径算例单独审计通过 85 项声明。源码与配置摘要在复验前后相同。[综合报告](../docs/UNITY_JOINT_RECORDS.md)
