import GCT.Branching.JointRecordForest
import Examples.JointRecordIdentifiability

namespace GCT.Examples.JointRecordForest

open GCT.Branching.JointRecord GCT.Entropy
open GCT.Examples.JointRecordIdentifiability
open scoped BigOperators

/-- Two separate edges with an unused right record. -/
noncomputable def disconnectedSupport : Finset (Bool × Fin 3) := {(false, 0), (true, 1)}

theorem disconnected_support_acyclic : (supportGraph disconnectedSupport).IsAcyclic := by
  apply (leafPeelable_iff_isAcyclic _).mp
  unfold disconnectedSupport
  refine LeafPeelable.addLeft (edge := (false, 0)) (by simp) ?_
  simpa only [Finset.insert_empty] using
    (LeafPeelable.addLeft (edge := (true, 1)) (by simp) LeafPeelable.empty)

theorem disconnected_support_identified : IdentifiesJoint disconnectedSupport ∅ :=
  (identifiesJoint_empty_iff_isAcyclic _).mpr disconnected_support_acyclic

theorem rectangle_marginals_do_not_identify : ¬ IdentifiesJoint rectangle ∅ := by
  intro identifies
  have leftEq (bit : Bool) := (rectangle_fair_marginals bit).1.trans
    (rectangle_fair_marginals bit).2.1.symm
  have rightEq (bit : Bool) := (rectangle_fair_marginals bit).2.2.1.trans
    (rectangle_fair_marginals bit).2.2.2.symm
  have atom := identifies diagonalLaw offDiagonalLaw leftEq rightEq (by simp)
    (false, false) (by simp [rectangle])
  norm_num [diagonalLaw, offDiagonalLaw] at atom

private noncomputable def remainingPath : Finset (Fin 3 × Fin 3) :=
  {(2, 0), (2, 2), (1, 2), (1, 1), (0, 1)}

/-- The union of the diagonal and a one-step cyclic shift. -/
noncomputable def sixCycle : Finset (Fin 3 × Fin 3) := insert (0, 0) remainingPath

private theorem sum_six_cycle (f : Fin 3 × Fin 3 → ℝ) :
    (∑ edge ∈ sixCycle, f edge) =
      f (0, 0) + (f (2, 0) + (f (2, 2) + (f (1, 2) + (f (1, 1) + f (0, 1))))) := by
  norm_num [sixCycle, remainingPath, Finset.sum_insert, Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def sixCycleDiagonal : Distribution sixCycle where
  mass edge := if edge.1 = edge.2 then 1 / 3 else 0
  nonnegative := by
    intro edge _
    split <;> norm_num
  normalized := by
    norm_num [sum_six_cycle, Fin.ext_iff, Fin.val_add, Fin.coe_ofNat_eq_mod]

noncomputable def sixCycleShifted : Distribution sixCycle where
  mass edge := if edge.2 = edge.1 + 1 then 1 / 3 else 0
  nonnegative := by
    intro edge _
    split <;> norm_num
  normalized := by
    norm_num [sum_six_cycle, Fin.ext_iff, Fin.val_add, Fin.coe_ofNat_eq_mod]

theorem six_cycle_fair_marginals (vertex : Fin 3) :
    leftMass sixCycle sixCycleDiagonal.mass vertex = 1 / 3 ∧
    leftMass sixCycle sixCycleShifted.mass vertex = 1 / 3 ∧
    rightMass sixCycle sixCycleDiagonal.mass vertex = 1 / 3 ∧
    rightMass sixCycle sixCycleShifted.mass vertex = 1 / 3 := by
  simp only [leftMass, rightMass, Finset.sum_filter, sum_six_cycle, sixCycleDiagonal, sixCycleShifted]
  have vertices : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases vertices vertex with rfl | rfl | rfl <;>
    norm_num [Fin.ext_iff, Fin.val_add, Fin.coe_ofNat_eq_mod]

theorem six_cycle_total_variation : totalVariation sixCycleDiagonal sixCycleShifted = 1 := by
  norm_num [totalVariation, sum_six_cycle, sixCycleDiagonal, sixCycleShifted,
    Fin.ext_iff, Fin.val_add, Fin.coe_ofNat_eq_mod, abs_of_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / 3 by norm_num)]

theorem six_cycle_marginals_do_not_identify : ¬ IdentifiesJoint sixCycle ∅ := by
  intro identifies
  have leftEq (vertex : Fin 3) := (six_cycle_fair_marginals vertex).1.trans
    (six_cycle_fair_marginals vertex).2.1.symm
  have rightEq (vertex : Fin 3) := (six_cycle_fair_marginals vertex).2.2.1.trans
    (six_cycle_fair_marginals vertex).2.2.2.symm
  have atom := identifies sixCycleDiagonal sixCycleShifted leftEq rightEq (by simp)
    (0, 0) (by simp [sixCycle])
  norm_num [sixCycleDiagonal, sixCycleShifted, Fin.ext_iff, Fin.val_add, Fin.coe_ofNat_eq_mod] at atom

private theorem remaining_path_leaf_peelable : LeafPeelable remainingPath := by
  unfold remainingPath
  refine LeafPeelable.addRight (edge := (2, 0)) (by decide) ?_
  refine LeafPeelable.addLeft (edge := (2, 2)) (by decide) ?_
  refine LeafPeelable.addRight (edge := (1, 2)) (by decide) ?_
  refine LeafPeelable.addLeft (edge := (1, 1)) (by decide) ?_
  simpa only [Finset.insert_empty] using
    (LeafPeelable.addRight (edge := (0, 1)) (by simp) LeafPeelable.empty)

theorem six_cycle_one_measurement_identifies : IdentifiesJoint sixCycle {(0, 0)} := by
  apply (identifiesJoint_iff_isAcyclic (by simp [sixCycle])).mpr
  have residual : sixCycle \ {(0, 0)} = remainingPath := by
    rw [Finset.sdiff_singleton_eq_erase, sixCycle, Finset.erase_insert]
    decide
  rw [residual]
  exact (leafPeelable_iff_isAcyclic _).mp remaining_path_leaf_peelable

/-- The six-cycle with one additional allowed pair. -/
noncomputable def extendedSixCycle : Finset (Fin 3 × Fin 3) := insert (0, 2) sixCycle

theorem measuring_extra_atom_does_not_identify : ¬ IdentifiesJoint extendedSixCycle {(0, 2)} := by
  rw [identifiesJoint_iff_isAcyclic (by simp [extendedSixCycle])]
  have residual : extendedSixCycle \ {(0, 2)} = sixCycle := by
    rw [Finset.sdiff_singleton_eq_erase, extendedSixCycle, Finset.erase_insert]
    decide
  rw [residual, ← identifiesJoint_empty_iff_isAcyclic]
  exact six_cycle_marginals_do_not_identify

end GCT.Examples.JointRecordForest
