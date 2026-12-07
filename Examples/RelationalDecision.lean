import VerifiedIdent.Hierarchy.RelationalDecision

namespace VerifiedIdent.Examples.RelationalDecision

open VerifiedIdent.Hierarchy

abbrev State := Bool × Bool

def actions : List Unit := [()]

def states : List State := [(false, false), (false, true), (true, false), (true, true)]

def edge (_ : Unit) (start finish : State) : Bool := start.1 && finish.1

def observe (_ : State) : Unit := ()

theorem actions_cover (action : Unit) : action ∈ actions := by
  cases action
  simp [actions]

theorem states_cover (state : State) : state ∈ states := by
  rcases state with ⟨enabled, hidden⟩
  cases enabled <;> cases hidden <;> simp [states]

theorem complete_check_is_enabledness (first second : State) :
    checkBranchingEquivalence actions states edge observe first second = (first.1 == second.1) := by
  rcases first with ⟨firstEnabled, firstHidden⟩
  rcases second with ⟨secondEnabled, secondHidden⟩
  cases firstEnabled <;> cases firstHidden <;> cases secondEnabled <;> cases secondHidden <;> rfl

theorem branching_readout_eq_iff_enabledness (first second : State) :
    branchingReadout (fun action start finish => edge action start finish = true) observe first =
        branchingReadout (fun action start finish => edge action start finish = true) observe second ↔
      first.1 = second.1 := by
  rw [← check_branching_equivalence_correct actions states edge observe actions_cover states_cover first second,
    complete_check_is_enabledness]
  simp

theorem complete_check_separates_deadlock :
    checkBranchingEquivalence actions states edge observe (false, false) (true, false) = false := rfl

theorem complete_check_merges_hidden_variants :
    checkBranchingEquivalence actions states edge observe (true, false) (true, true) = true := rfl

theorem insufficient_depth_hides_deadlock :
    checkRelationalRound actions states edge observe 0 (false, false) (true, false) = true := rfl

theorem missing_live_destinations_hide_deadlock :
    let restrictedEdge (action : Unit) (start finish : State) := edge action start finish && finish.2
    checkRelationalRound actions [(false, false), (true, false)] restrictedEdge observe
      (states.length - 1) (false, false) (true, false) = true ∧
      checkRelationalRound actions states restrictedEdge observe
        (states.length - 1) (false, false) (true, false) = false :=
  ⟨rfl, rfl⟩

theorem missing_action_hides_deadlock :
    checkBranchingEquivalence [] states edge observe (false, false) (true, false) = true := rfl

end VerifiedIdent.Examples.RelationalDecision
