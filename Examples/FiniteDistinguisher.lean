import VerifiedIdent.Hierarchy.FiniteDistinguisher

namespace VerifiedIdent.Examples.FiniteDistinguisher

open VerifiedIdent.Hierarchy

def swapState (exchange : Bool) (state : Bool × Bool) : Bool × Bool :=
  if exchange then (state.2, state.1) else state

def swapResponse (state : Bool × Bool) : List Bool → Bool
  | [] => state.1
  | action :: rest => swapResponse (swapState action state) rest

noncomputable def machine : SourceModel (Bool × Bool) Bool Bool where
  admissible := fun _ => True
  act := fun exchange state =>
    ⟨swapState exchange state.val, True.intro⟩
  observe := fun state => state.val.1

noncomputable def state (first second : Bool) : machine.State := ⟨(first, second), True.intro⟩

noncomputable def states : List machine.State :=
  [state false false, state false true, state true false, state true true]

theorem executable_response_matches_model (point : machine.State) :
    swapResponse point.val = machine.response point := by
  funext word
  induction word generalizing point with
  | nil => rfl
  | cons action rest ih => exact ih (machine.act action point)

theorem states_cover (point : machine.State) : point ∈ states := by
  rcases point with ⟨⟨first, second⟩, _⟩
  cases first <;> cases second <;> simp [states, state]

theorem listed_search_is_exact (first second : machine.State) :
    findDifference [false, true] (states.length - 2) (machine.response first) (machine.response second) = none ↔
      machine.response first = machine.response second :=
  find_difference_none_iff_response_eq_of_lists machine [false, true]
    (by intro action; cases action <;> simp) states states_cover first second

theorem swap_separates : machine.response (state false false) [true] ≠ machine.response (state false true) [true] :=
  Bool.false_ne_true

theorem short_horizon_misses_difference :
    findDifference [false, true] 0 (machine.response (state false false))
      (machine.response (state false true)) = none := rfl

theorem missing_action_hides_difference (horizon : Nat) :
    findDifference [false] horizon (machine.response (state false false))
      (machine.response (state false true)) = none := by
  apply (find_difference_none_iff _ _ _ _).mpr
  intro word within usesAlphabet
  clear within
  induction word with
  | nil => rfl
  | cons action rest ih =>
    have entry : action = false := List.mem_singleton.mp (usesAlphabet action (by simp))
    subst action
    exact ih (fun later member => usesAlphabet later (List.mem_cons_of_mem false member))

theorem one_step_search_finds_swap :
    findDifference [false, true] 1 (machine.response (state false false))
      (machine.response (state false true)) = some [true] := rfl

theorem listed_search_returns_a_word :
    findDifference [false, true] (states.length - 2) (machine.response (state false false))
      (machine.response (state false true)) = some [false, true] := rfl

end VerifiedIdent.Examples.FiniteDistinguisher
