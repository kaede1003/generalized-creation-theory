import GCT.Entropy.Fibers

namespace GCT.Examples.Fibers

open GCT.Entropy

example :
    (fiber [false, true] id false).length <
      (fiber [false, true] (fun _ => false) false).length := by decide

example :
    (fiber [false, true] id false).length = (fiber [false, true] (id ∘ id) false).length :=
  (length_le_and_eq_iff [false, true] id id false).2.2 (fun _ _ same => same)

abbrev State := Bool × Bool

def states : List State := [(false, false), (false, true), (true, false), (true, true)]

def observe (state : State) : Bool := state.1 && state.2

def flip (state : State) : State := (!state.1, state.2)

theorem flip_involutive (state : State) : flip (flip state) = state := by
  rcases state with ⟨first, second⟩
  cases first <;> rfl

noncomputable def ambiguity (state : State) : Nat :=
  (fiber states observe (observe state)).length

theorem reversible_fiber_count_varies :
    ambiguity (false, true) = 3 ∧
      ambiguity (flip (false, true)) = 1 ∧
      ambiguity (flip (flip (false, true))) = 3 := by decide

end GCT.Examples.Fibers
