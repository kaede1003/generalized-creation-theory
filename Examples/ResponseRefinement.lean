import VerifiedIdent.Hierarchy.ResponseRefinement
import Mathlib.Data.Fintype.Prod

namespace VerifiedIdent.Examples.ResponseRefinement

open VerifiedIdent.Hierarchy

noncomputable def countdown (limit : Nat) : SourceModel (Fin (limit + 1) × Bool) Unit Bool where
  admissible := fun _ => True
  act := fun _ state =>
    ⟨(⟨state.val.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) state.val.1.isLt⟩, state.val.2), True.intro⟩
  observe := fun state => if state.val.1.val = 0 then state.val.2 else false

noncomputable def countdownStart (limit : Nat) (bit : Bool) : (countdown limit).State :=
  ⟨(⟨limit, Nat.lt_succ_self limit⟩, bit), True.intro⟩

theorem countdown_state_finite (limit : Nat) : Finite (countdown limit).State :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem countdown_response (limit : Nat) (actions : List Unit) (state : (countdown limit).State) :
    (countdown limit).response state actions =
      (if state.val.1.val - actions.length = 0 then state.val.2 else false) := by
  induction actions generalizing state with
  | nil => simp [SourceModel.response, SourceModel.run, countdown]
  | cons action rest ih =>
    change (countdown limit).response ((countdown limit).act action state) rest =
      (if state.val.1.val - (rest.length + 1) = 0 then state.val.2 else false)
    rw [ih]
    change (if state.val.1.val - 1 - rest.length = 0 then state.val.2 else false) = _
    rw [Nat.sub_sub, Nat.add_comm 1 rest.length]

theorem first_difference_at_limit (limit : Nat) :
    (∀ actions : List Unit, actions.length < limit →
      (countdown limit).response (countdownStart limit false) actions =
        (countdown limit).response (countdownStart limit true) actions) ∧
    (countdown limit).response (countdownStart limit false) (List.replicate limit ()) ≠
      (countdown limit).response (countdownStart limit true) (List.replicate limit ()) := by
  constructor
  · intro actions shorter
    simp [countdown_response, countdownStart, Nat.sub_ne_zero_of_lt shorter]
  · simp [countdown_response, countdownStart]

theorem positive_limit_observation_is_unstable (limit : Nat) (positive : 0 < limit) :
    ¬ ∀ action, PreservesFibers ((countdown limit).act action) (countdown limit).observe := by
  intro stable
  have refines := (observation_stable_iff_refines_response (countdown limit)).mp stable
  obtain ⟨shortAgrees, differs⟩ := first_difference_at_limit limit
  have same := refines (countdownStart limit false) (countdownStart limit true) (shortAgrees [] positive)
  exact differs (congrFun same (List.replicate limit ()))

theorem cutoff_at_limit_is_complete (limit : Nat) (first second : (countdown limit).State) :
    (∀ actions : List Unit, actions.length ≤ limit →
      (countdown limit).response first actions = (countdown limit).response second actions) ↔
    (countdown limit).response first = (countdown limit).response second := by
  constructor
  · intro agrees
    have firstWithin : first.val.1.val ≤ limit := Nat.le_of_lt_succ first.val.1.isLt
    have secondWithin : second.val.1.val ≤ limit := Nat.le_of_lt_succ second.val.1.isLt
    have payloads : first.val.2 = second.val.2 := by
      simpa [countdown_response, Nat.sub_eq_zero_of_le firstWithin, Nat.sub_eq_zero_of_le secondWithin]
        using agrees (List.replicate limit ()) (by simp)
    funext actions
    by_cases short : actions.length ≤ limit
    · exact agrees actions short
    · have firstZero : first.val.1.val - actions.length = 0 := by omega
      have secondZero : second.val.1.val - actions.length = 0 := by omega
      simpa [countdown_response, firstZero, secondZero] using payloads
  · intro same actions _
    exact congrFun same actions

theorem full_response_can_hide_counter :
    ∃ first second : (countdown 1).State, first.val.1.val ≠ second.val.1.val ∧
      (countdown 1).response first = (countdown 1).response second := by
  refine ⟨countdownStart 1 false, ⟨(0, false), True.intro⟩, by decide, ?_⟩
  funext actions
  simp [countdown_response, countdownStart]

end VerifiedIdent.Examples.ResponseRefinement
