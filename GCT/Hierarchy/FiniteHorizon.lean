import GCT.Hierarchy.ResponseRefinement
import Mathlib.Data.Finite.Card

namespace GCT.Hierarchy

noncomputable def truncatedResponseSetoid (model : SourceModel Raw Action Observation) (horizon : Nat) :
    Setoid model.State where
  r first second := ∀ actions, actions.length ≤ horizon →
    model.response first actions = model.response second actions
  iseqv := ⟨fun _ _ _ => rfl, fun equal actions within => (equal actions within).symm,
    fun first second actions within => (first actions within).trans (second actions within)⟩

theorem truncated_zero_iff (model : SourceModel Raw Action Observation) (first second : model.State) :
    truncatedResponseSetoid model 0 first second ↔ model.observe first = model.observe second := by
  constructor
  · intro agrees
    exact agrees [] (Nat.le_refl 0)
  · intro agrees actions within
    cases actions with
    | nil => exact agrees
    | cons _ _ => simp at within

theorem truncated_next_le (model : SourceModel Raw Action Observation) (horizon : Nat) :
    truncatedResponseSetoid model (horizon + 1) ≤ truncatedResponseSetoid model horizon := by
  intro _ _ agrees actions within
  exact agrees actions (Nat.le_trans within (Nat.le_succ horizon))

theorem truncated_eq_response_of_settled (model : SourceModel Raw Action Observation) (horizon : Nat)
    (settled : truncatedResponseSetoid model (horizon + 1) = truncatedResponseSetoid model horizon) :
    truncatedResponseSetoid model horizon = model.responseSetoid := by
  apply le_antisymm
  · intro first second agrees
    change model.response first = model.response second
    funext actions
    induction actions generalizing first second with
    | nil => exact agrees [] (Nat.zero_le horizon)
    | cons action rest ih =>
      have next : truncatedResponseSetoid model (horizon + 1) first second := settled.symm ▸ agrees
      exact @ih (model.act action first) (model.act action second)
        (fun suffix within => next (action :: suffix) (Nat.succ_le_succ within))
  · intro first second equal actions _
    exact congrFun equal actions

private theorem quotient_map_surjective {finer coarser : Setoid Source} (refines : finer ≤ coarser) :
    Function.Surjective (Setoid.map_of_le refines) := by
  intro target
  induction target using Quotient.inductionOn with
  | _ state => exact ⟨Quotient.mk finer state, rfl⟩

private theorem quotient_card_strict [Finite Source] {finer coarser : Setoid Source}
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

theorem truncated_settles_within_class_bound (model : SourceModel Raw Action Observation)
    [Finite model.State] :
    ∃ horizon, horizon ≤ Nat.card model.State - Nat.card (Quotient (truncatedResponseSetoid model 0)) ∧
      truncatedResponseSetoid model (horizon + 1) = truncatedResponseSetoid model horizon := by
  classical
  let classes (horizon : Nat) := Nat.card (Quotient (truncatedResponseSetoid model horizon))
  let bound := Nat.card model.State - classes 0
  change ∃ horizon, horizon ≤ bound ∧
    truncatedResponseSetoid model (horizon + 1) = truncatedResponseSetoid model horizon
  by_contra unsettled
  have classesLe (horizon : Nat) : classes horizon ≤ Nat.card model.State :=
    Nat.card_le_card_of_surjective (Quotient.mk (truncatedResponseSetoid model horizon)) Quotient.mk_surjective
  have increases (horizon : Nat) (within : horizon ≤ bound) : classes horizon < classes (horizon + 1) :=
    quotient_card_strict (truncated_next_le model horizon) (fun equal => unsettled ⟨horizon, within, equal⟩)
  have growth (horizon : Nat) (within : horizon ≤ bound + 1) : classes 0 + horizon ≤ classes horizon := by
    induction horizon with
    | zero => simp
    | succ horizon ih =>
      have previous := ih (by omega)
      have higher := increases horizon (by omega)
      omega
  have boundCount : classes 0 + bound = Nat.card model.State := Nat.add_sub_of_le (classesLe 0)
  have lower := growth (bound + 1) (Nat.le_refl _)
  have upper := classesLe (bound + 1)
  omega

theorem response_eq_of_agreement_through_class_bound (model : SourceModel Raw Action Observation)
    [Finite model.State] (first second : model.State)
    (agrees : ∀ actions, actions.length ≤
      Nat.card model.State - Nat.card (Quotient (truncatedResponseSetoid model 0)) →
      model.response first actions = model.response second actions) :
    model.response first = model.response second := by
  obtain ⟨horizon, within, settled⟩ := truncated_settles_within_class_bound model
  have related : truncatedResponseSetoid model horizon first second :=
    fun actions short => agrees actions (Nat.le_trans short within)
  rw [truncated_eq_response_of_settled model horizon settled] at related
  exact related

theorem distinguishing_word_within_state_bound (model : SourceModel Raw Action Observation)
    [Finite model.State] (first second : model.State) (different : model.response first ≠ model.response second) :
    ∃ actions, actions.length ≤ Nat.card model.State - 2 ∧
      model.response first actions ≠ model.response second actions := by
  classical
  obtain ⟨word, separates⟩ := Function.ne_iff.mp different
  let initial := truncatedResponseSetoid model 0
  have differentClasses : Quotient.mk initial (model.run word first) ≠
      Quotient.mk initial (model.run word second) := by
    intro same
    exact separates ((truncated_zero_iff model _ _).mp (Quotient.exact same))
  letI : Nontrivial (Quotient initial) := ⟨_, _, differentClasses⟩
  have initialTwo : 2 ≤ Nat.card (Quotient initial) := Finite.one_lt_card
  apply Classical.byContradiction
  intro missing
  apply different
  apply response_eq_of_agreement_through_class_bound model
  intro actions within
  have bounded := Nat.le_trans within (Nat.sub_le_sub_left initialTwo (Nat.card model.State))
  exact Classical.byContradiction fun unequal => missing ⟨actions, bounded, unequal⟩

end GCT.Hierarchy
