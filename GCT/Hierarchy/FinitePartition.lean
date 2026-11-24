import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Finite.Card

namespace GCT.Hierarchy

private theorem quotient_map_surjective {finer coarser : Setoid State} (refines : finer ≤ coarser) :
    Function.Surjective (Setoid.map_of_le refines) := by
  intro target
  induction target using Quotient.inductionOn with
  | _ state => exact ⟨Quotient.mk finer state, rfl⟩

private theorem quotient_card_strict [Finite State] {finer coarser : Setoid State}
    (refines : finer ≤ coarser) (different : finer ≠ coarser) :
    Nat.card (Quotient coarser) < Nat.card (Quotient finer) := by
  have surjective := quotient_map_surjective refines
  apply lt_of_le_of_ne (Nat.card_le_card_of_surjective _ surjective)
  intro equal
  have injective := ((Nat.bijective_iff_surjective_and_card (Setoid.map_of_le refines)).mpr
    ⟨surjective, equal.symm⟩).1
  apply different (le_antisymm refines ?_)
  intro first second related
  exact Quotient.exact (injective (Quotient.sound related))

theorem finite_partitions_settle_within_class_bound {State : Type u} [Finite State]
    (partition : Nat → Setoid State) (shrinks : ∀ horizon, partition (horizon + 1) ≤ partition horizon) :
    ∃ horizon, horizon ≤ Nat.card State - Nat.card (Quotient (partition 0)) ∧
      partition (horizon + 1) = partition horizon := by
  classical
  let classes (horizon : Nat) := Nat.card (Quotient (partition horizon))
  let bound := Nat.card State - classes 0
  change ∃ horizon, horizon ≤ bound ∧ partition (horizon + 1) = partition horizon
  by_contra unsettled
  have classesLe (horizon : Nat) : classes horizon ≤ Nat.card State :=
    Nat.card_le_card_of_surjective (Quotient.mk (partition horizon)) Quotient.mk_surjective
  have increases (horizon : Nat) (within : horizon ≤ bound) : classes horizon < classes (horizon + 1) :=
    quotient_card_strict (shrinks horizon) (fun equal => unsettled ⟨horizon, within, equal⟩)
  have growth (horizon : Nat) (within : horizon ≤ bound + 1) : classes 0 + horizon ≤ classes horizon := by
    induction horizon with
    | zero => simp
    | succ horizon ih =>
      have previous := ih (by omega)
      have higher := increases horizon (by omega)
      omega
  have boundCount : classes 0 + bound = Nat.card State := Nat.add_sub_of_le (classesLe 0)
  have lower := growth (bound + 1) (Nat.le_refl _)
  have upper := classesLe (bound + 1)
  omega

end GCT.Hierarchy
