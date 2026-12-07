import VerifiedIdent.Branching.SharedReunion
import Mathlib.Tactic.FinCases

namespace VerifiedIdent.Examples.SharedReunion

noncomputable def threeStates : SourceModel (Fin 3) Bool (Fin 3) where
  admissible := fun _ => True
  act action state := ⟨if state.val = (if action then 2 else 1) then 0 else state.val, trivial⟩
  observe state := state.val

theorem two_actions_merge_all (s t : threeStates.State) :
    threeStates.run [false, true] s = threeStates.run [false, true] t := by
  rcases s with ⟨s, hs⟩
  rcases t with ⟨t, ht⟩
  fin_cases s <;> fin_cases t <;> rfl

theorem neither_single_action_merges_all (action : Bool) :
    ¬ ∀ s t : threeStates.State, threeStates.run [action] s = threeStates.run [action] t := by
  intro allEqual
  cases action
  · have h := congrArg threeStates.observe (allEqual ⟨0, trivial⟩ ⟨2, trivial⟩)
    exact (by decide : (0 : Fin 3) ≠ 2) h
  · have h := congrArg threeStates.observe (allEqual ⟨0, trivial⟩ ⟨1, trivial⟩)
    exact (by decide : (0 : Fin 3) ≠ 1) h

noncomputable def countdown : SourceModel ℕ Unit ℕ where
  admissible := fun _ => True
  act _ state := ⟨state.val - 1, trivial⟩
  observe state := state.val

theorem countdown_reading (word : List Unit) (state : countdown.State) :
    countdown.observe (countdown.run word state) = state.val - word.length := by
  induction word generalizing state with
  | nil => simp [SourceModel.run, countdown]
  | cons u rest ih =>
    simpa [SourceModel.run, countdown, Nat.sub_sub, Nat.add_comm] using ih (countdown.act u state)

theorem infinite_pairwise_merge (s t : countdown.State) :
    ∃ word : List Unit, countdown.run word s = countdown.run word t := by
  refine ⟨List.replicate (max s.val t.val) (), Subtype.ext ?_⟩
  change countdown.observe _ = countdown.observe _
  rw [countdown_reading, countdown_reading, List.length_replicate,
    Nat.sub_eq_zero_of_le (le_max_left _ _), Nat.sub_eq_zero_of_le (le_max_right _ _)]

theorem no_infinite_shared_merge :
    ¬ ∃ word : List Unit, ∀ s t : countdown.State, countdown.run word s = countdown.run word t := by
  rintro ⟨word, allEqual⟩
  have h := congrArg countdown.observe (allEqual ⟨0, trivial⟩ ⟨word.length + 1, trivial⟩)
  rw [countdown_reading, countdown_reading] at h
  change 0 - word.length = word.length + 1 - word.length at h
  omega

end VerifiedIdent.Examples.SharedReunion
