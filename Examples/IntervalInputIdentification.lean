import VerifiedIdent.Causality.IntervalInputIdentification
import Mathlib.Tactic.NormNum

namespace VerifiedIdent.Examples.IntervalInputIdentification

open VerifiedIdent.Causality.IntervalInputIdentification

private noncomputable def anchors : Finset ℕ := {10, 20}

private noncomputable def responseLower (x : ℕ) : ℝ := if x = 10 then 824 / 983 else 973 / 983

private noncomputable def responseUpper (x : ℕ) : ℝ := if x = 10 then 835 / 983 else 975 / 983

private theorem in_anchors {x : ℕ} : x ∈ anchors ↔ x = 10 ∨ x = 20 := by
  simp [anchors]

private theorem responseValid : ValidInputIntervals anchors responseLower responseUpper := by
  intro i hi
  rcases in_anchors.mp hi with rfl | rfl <;> norm_num [responseLower, responseUpper]

private theorem responseOrdered : OrderConsistentInputIntervals anchors responseLower responseUpper := by
  intro i hi j hj order
  rcases in_anchors.mp hi with rfl | rfl <;> rcases in_anchors.mp hj with rfl | rfl <;>
    norm_num [responseLower, responseUpper] at order ⊢

private theorem halfwayLower : intervalInputLower anchors responseLower 15 = 824 / 983 := by
  apply le_antisymm
  · refine intervalInputLower_le_iff.mpr ⟨by norm_num, fun i hi order => ?_⟩
    rcases in_anchors.mp hi with rfl | rfl <;> norm_num [responseLower] at order ⊢
  · have pred := (intervalInputLower_le_iff.mp
      (le_rfl : intervalInputLower anchors responseLower 15 ≤ _)).2
    simpa [responseLower] using pred 10 (in_anchors.mpr (Or.inl rfl)) (by decide)

private theorem halfwayUpper : intervalInputUpper anchors responseUpper 15 = 975 / 983 := by
  apply le_antisymm
  · have succ := (le_intervalInputUpper_iff.mp
      (le_rfl : _ ≤ intervalInputUpper anchors responseUpper 15)).2
    simpa [responseUpper] using succ 20 (in_anchors.mpr (Or.inr rfl)) (by decide)
  · refine le_intervalInputUpper_iff.mpr ⟨by norm_num, fun i hi order => ?_⟩
    rcases in_anchors.mp hi with rfl | rfl <;> norm_num [responseUpper] at order ⊢

/-- Sharp bounds over monotone real-valued tables given just the two anchor intervals. -/
theorem probe_horizon_query (value : ℝ) :
    (∃ table : ℕ → ℝ, CompatibleIntervalInputTable anchors responseLower responseUpper table ∧
      table 15 = value) ↔ (824 / 983 : ℝ) ≤ value ∧ value ≤ 975 / 983 := by
  rw [intervalInput_value_exists_iff responseValid responseOrdered, halfwayLower, halfwayUpper]

private noncomputable def badLower (x : ℕ) : ℝ := if x = 10 then 3 / 5 else 1 / 5

private noncomputable def badUpper (x : ℕ) : ℝ := if x = 10 then 4 / 5 else 2 / 5

theorem valid_intervals_can_be_incompatible :
    ValidInputIntervals anchors badLower badUpper ∧
      ¬ (∃ table : ℕ → ℝ, CompatibleIntervalInputTable anchors badLower badUpper table) := by
  have valid : ValidInputIntervals anchors badLower badUpper := by
    intro i hi
    rcases in_anchors.mp hi with rfl | rfl <;> norm_num [badLower, badUpper]
  refine ⟨valid, fun existsTable => ?_⟩
  have impossible := (compatibleIntervalInputTable_exists_iff valid).mp existsTable 10
    (in_anchors.mpr (Or.inl rfl)) 20 (in_anchors.mpr (Or.inr rfl)) (by decide)
  norm_num [badLower, badUpper] at impossible

theorem empty_measurements_have_unit_envelope (x : ℕ) (l u : ℕ → ℝ) :
    intervalInputLower ∅ l x = 0 ∧ intervalInputUpper ∅ u x = 1 := by
  constructor
  · apply le_antisymm (intervalInputLower_le_iff.mpr ⟨le_rfl, by simp⟩)
    exact (intervalInputLower_le_iff.mp le_rfl).1
  · apply le_antisymm (le_intervalInputUpper_iff.mp le_rfl).1
    exact le_intervalInputUpper_iff.mpr ⟨le_rfl, by simp⟩

theorem incomparable_measurement_does_not_constrain_query (l u : ℕ × ℕ → ℝ) :
    intervalInputLower {(1, 0)} l (0, 1) = 0 ∧
      intervalInputUpper {(1, 0)} u (0, 1) = 1 := by
  constructor
  · refine le_antisymm (intervalInputLower_le_iff.mpr ⟨le_rfl, ?_⟩)
      (intervalInputLower_le_iff.mp le_rfl).1
    intro i hi h
    rw [Finset.mem_singleton] at hi
    cases hi
    exact (by decide : ¬ (1 : ℕ) ≤ 0) h.1 |> False.elim
  · refine le_antisymm (le_intervalInputUpper_iff.mp le_rfl).1
      (le_intervalInputUpper_iff.mpr ⟨le_rfl, ?_⟩)
    intro i hi h
    rw [Finset.mem_singleton] at hi
    cases hi
    exact (by decide : ¬ (1 : ℕ) ≤ 0) h.2 |> False.elim

theorem exact_true_measurement_forces_its_successor (table : ℕ → ℝ)
    (compatible : CompatibleIntervalInputTable {1} (fun _ => 1) (fun _ => 1) table) :
    table 2 = 1 := by
  have measured := (compatible.2.2 1 (by simp)).1
  exact (compatible.2.1 2).2.antisymm (measured.trans (compatible.1 (by decide : 1 ≤ 2)))

end VerifiedIdent.Examples.IntervalInputIdentification
