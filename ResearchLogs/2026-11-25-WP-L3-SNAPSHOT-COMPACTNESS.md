# WP-L3 无限尺度快照的共同源态（GCT-T121）

从 WP-L2 的 `7385f5efdc64f5c4725d1262835b060f578801c8` 接续。快照沿用 T110 的联合读出接口，包含一个固定的内在日期和各观测尺度的指定读数。各尺度可使用不同值域。所求见证必须属于原模型的合法域，日期和值都用这个状态核对。[T110 多尺度快照](2026-11-25-WP-S2-DATED-SNAPSHOT.md) · [既有快照接口](../GCT/Branching/SnapshotInitialization.lean)

## 有限约束何时足够

设既定合法域紧致，匹配指定日期的状态集合是闭集，且匹配每个指定尺度读数的状态集合分别是闭集。存在一个合法状态提供完整快照，当且仅当任意有限尺度组存在同日期的共同合法状态。空尺度组也要求目标日期有合法状态。必要性直接限制同一见证。充分性先把日期固定在紧致合法域内，再用闭集的有限交性质取共同见证。从合法域所在空间到 Hausdorff 值域的连续日期和读出映射满足所需闭性。[紧致域的快照定理](../GCT/Branching/SnapshotCompactness.lean)

## 两种无限尺度模型

- 合法状态含布尔日期和一条无限布尔序列，第 `n` 个尺度记录到位置 `n` 的有限前缀。状态域在积拓扑下紧致，前缀读出连续。任何有限组匹配都容许漏掉后续坐标的状态，完整的全真序列提供了所有尺度同时匹配的见证。
- 以离散自然数为合法域，固定日期，第 `n` 个尺度的目标值要求状态至少为 `n`。任意有限组可取不小于其最大阈值的自然数。整个尺度族无法共同实现，因为对任一状态，再取比它更大的阈值即可排除。这些读数纤维闭合，合法自然数域的非紧致性导致失败。[可数尺度的正例与反例](../Examples/SnapshotCompactness.lean)

结论给出完整快照的存在性，后续轨迹是否唯一还取决于合法完成间的响应是否一致。这里的日期和尺度是模型里的读出，物理归因沿用既有证据条件。[快照充分性与证据范围](../docs/SNAPSHOT_BRANCHING.md)

## 构建与独立验收

固定 Lean `4.19.0` 和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。两个新增模块通过定向构建，18 项声明通过现有依赖审计。独立验收核对两个边界。层级类型为空时，目标仍须匹配合法日期。紧致合法域仅含自然数 `2`、`3` 时，域外状态即使有相同读出也不属于合法见证。两项独立断言通过警告即错误的编译，传递依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。

输入 SHA-256 为 `b6b551fb35cdbf14491a56031eb5f97bee4f949c3e968a7c14a48abf4a445fec`。

```lean
import GCT.Branching.SnapshotCompactness

namespace WPIndependent.L3

open GCT.Branching

theorem empty_levels_still_require_legal_date :
    ¬ ∃ state ∈ ({false} : Set Bool),
      datedSnapshot id (fun (_ : Empty) (_ : Bool) => ()) state =
        ((true, fun _ => ()) : Bool × (Empty → Unit)) := by
  rw [dated_snapshot_attainable_iff_finite_on_compact_of_continuous _ isCompact_singleton _ _ _
    continuous_id (fun _ => continuous_const)]
  intro witnesses
  obtain ⟨state, belongs, dated, _⟩ := witnesses ∅
  have same : state = false := Set.mem_singleton_iff.mp belongs
  subst state
  exact Bool.false_ne_true dated

theorem proper_compact_legal_domain_has_a_snapshot :
    let legal : Set ℕ := {2, 3}
    let date (state : ℕ) : Bool := decide (state % 2 = 0)
    let observe (level state : ℕ) : Bool := decide (state ≤ level + 2)
    let snapshot : Bool × (ℕ → Bool) := (true, fun _ => true)
    (∃ state ∈ legal, datedSnapshot date observe state = snapshot) ∧
      0 ∉ legal ∧ datedSnapshot date observe 0 = snapshot := by
  intro legal date observe snapshot
  have compact : IsCompact legal := (isCompact_singleton : IsCompact ({3} : Set ℕ)).insert 2
  refine ⟨?_, by simp [legal], ?_⟩
  · apply (dated_snapshot_attainable_iff_finite_on_compact legal compact date observe snapshot
      (isClosed_discrete _) (fun _ => isClosed_discrete _)).mpr
    intro levels
    refine ⟨2, by simp [legal], rfl, fun level _ => ?_⟩
    have bound : 2 ≤ level + 2 := by omega
    simp [observe, snapshot, bound]
  · exact (dated_snapshot_eq_iff date observe 0 snapshot).mpr ⟨rfl, fun level => by
      simp [observe, snapshot]⟩

end WPIndependent.L3

#print axioms WPIndependent.L3.empty_levels_still_require_legal_date
#print axioms WPIndependent.L3.proper_compact_legal_domain_has_a_snapshot
```
