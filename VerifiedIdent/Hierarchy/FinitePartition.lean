import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Finite.Card

namespace VerifiedIdent.Hierarchy

theorem finite_card_le_of_complete_list {State : Type u} (states : List State)
    (covers : ∀ state, state ∈ states) : Finite State ∧ Nat.card State ≤ states.length := by
  let fromIndex (index : Fin states.length) := states[index.val]'index.isLt
  have surjective : Function.Surjective fromIndex := by
    intro state
    obtain ⟨index, within, reads⟩ := List.mem_iff_getElem.mp (covers state)
    exact ⟨⟨index, within⟩, reads⟩
  refine ⟨Finite.of_surjective fromIndex surjective, ?_⟩
  simpa only [Nat.card_eq_fintype_card (α := Fin states.length), Fintype.card_fin] using
    Nat.card_le_card_of_surjective fromIndex surjective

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

theorem partition_iteration_eq_add_of_settled {State : Type u}
    (round : Nat → Setoid State) (update : Setoid State → Setoid State)
    (next : ∀ depth, round (depth + 1) = update (round depth)) (depth extra : Nat)
    (settled : round (depth + 1) = round depth) : round (depth + extra) = round depth := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change round (depth + extra + 1) = round depth
    rw [next (depth + extra), ih, ← next depth]
    exact settled

theorem finite_partition_iteration_coarsest {State : Type u} [Finite State]
    (round : Nat → Setoid State) (update : Setoid State → Setoid State)
    (next : ∀ depth, round (depth + 1) = update (round depth))
    (retains : ∀ partition, update partition ≤ round 0) (mono : Monotone update) :
    let settled := round (Nat.card State - Nat.card (Quotient (round 0)))
    settled ≤ round 0 ∧ update settled = settled ∧
      ∀ finer : Setoid State, finer ≤ round 0 → finer ≤ update finer → finer ≤ settled := by
  let bound := Nat.card State - Nat.card (Quotient (round 0))
  change round bound ≤ round 0 ∧ update (round bound) = round bound ∧
    ∀ finer : Setoid State, finer ≤ round 0 → finer ≤ update finer → finer ≤ round bound
  have shrinks (depth : Nat) : round (depth + 1) ≤ round depth := by
    induction depth with
    | zero => rw [next 0]; exact retains _
    | succ depth ih =>
      calc
        round (depth + 1 + 1) = update (round (depth + 1)) := next _
        _ ≤ update (round depth) := mono ih
        _ = round (depth + 1) := (next depth).symm
  obtain ⟨depth, within, settled⟩ := finite_partitions_settle_within_class_bound round shrinks
  have atBound : round bound = round depth := by
    calc
      round bound = round (depth + (bound - depth)) := congrArg round (Nat.add_sub_of_le within).symm
      _ = round depth := partition_iteration_eq_add_of_settled round update next depth (bound - depth) settled
  have fixedPoint : update (round bound) = round bound := by
    rw [atBound, ← next depth]
    exact settled
  refine ⟨fixedPoint.symm.le.trans (retains _), fixedPoint, ?_⟩
  intro finer refines preserved
  have belowRound (depth : Nat) : finer ≤ round depth := by
    induction depth with
    | zero => exact refines
    | succ depth ih =>
      rw [next depth]
      exact le_trans preserved (mono ih)
  exact belowRound bound

end VerifiedIdent.Hierarchy
