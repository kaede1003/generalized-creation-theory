import VerifiedIdent.Hierarchy.RelationalRounds

namespace VerifiedIdent.Hierarchy

variable {State : Type u} {Action : Type v} {Observation : Type w}

private def matchesListed (actions : List Action) (states : List State)
    (edge : Action → State → State → Bool) (previous : State → State → Bool)
    (start other : State) : Bool :=
  actions.all fun action => states.all fun finish =>
    (!edge action start finish) || states.any fun next => edge action other next && previous finish next

def checkRelationalRound [DecidableEq Observation] (actions : List Action) (states : List State)
    (edge : Action → State → State → Bool) (observe : State → Observation) : Nat → State → State → Bool
  | 0, first, second => decide (observe first = observe second)
  | depth + 1, first, second =>
    let previous := checkRelationalRound actions states edge observe depth
    decide (observe first = observe second) && (matchesListed actions states edge previous first second &&
      matchesListed actions states edge previous second first)

private theorem boolean_implication (challenge answer : Bool) :
    ((!challenge) || answer) = true ↔ (challenge = true → answer = true) := by
  cases challenge <;> simp

private theorem matches_listed_iff (actions : List Action) (states : List State)
    (edge : Action → State → State → Bool) (previous : State → State → Bool)
    (actionsCover : ∀ action, action ∈ actions) (statesCover : ∀ state, state ∈ states)
    (partition : Setoid State) (correctPrevious : ∀ first second, previous first second = true ↔ partition first second)
    (start other : State) : matchesListed actions states edge previous start other = true ↔
      MatchesSuccessors (fun action first second => edge action first second = true) partition start other := by
  simp only [matchesListed, List.all_eq_true, boolean_implication, List.any_eq_true, Bool.and_eq_true]
  constructor
  · intro listed action finish moves
    obtain ⟨next, _, movesNext, related⟩ := listed action (actionsCover action) finish (statesCover finish) moves
    exact ⟨next, movesNext, (correctPrevious finish next).mp related⟩
  · intro matching action _ finish _ moves
    obtain ⟨next, movesNext, related⟩ := matching action finish moves
    exact ⟨next, statesCover next, movesNext, (correctPrevious finish next).mpr related⟩

theorem check_relational_round_correct [DecidableEq Observation] (actions : List Action) (states : List State)
    (edge : Action → State → State → Bool) (observe : State → Observation)
    (actionsCover : ∀ action, action ∈ actions) (statesCover : ∀ state, state ∈ states)
    (depth : Nat) (first second : State) : checkRelationalRound actions states edge observe depth first second = true ↔
      relationalRound (fun action start finish => edge action start finish = true) observe depth first second := by
  induction depth generalizing first second with
  | zero => simp [checkRelationalRound, relationalRound, Setoid.ker_def]
  | succ depth ih =>
    let step := fun action start finish => edge action start finish = true
    change _ ↔ observe first = observe second ∧
      MatchesSuccessors step (relationalRound step observe depth) first second ∧
      MatchesSuccessors step (relationalRound step observe depth) second first
    simp only [checkRelationalRound, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr Iff.rfl (and_congr
      (matches_listed_iff actions states edge _ actionsCover statesCover _ ih first second)
      (matches_listed_iff actions states edge _ actionsCover statesCover _ ih second first))

def checkBranchingEquivalence [DecidableEq Observation] (actions : List Action) (states : List State)
    (edge : Action → State → State → Bool) (observe : State → Observation) (first second : State) : Bool :=
  checkRelationalRound actions states edge observe (states.length - 1) first second

theorem check_branching_equivalence_correct [DecidableEq Observation] (actions : List Action) (states : List State)
    (edge : Action → State → State → Bool) (observe : State → Observation)
    (actionsCover : ∀ action, action ∈ actions) (statesCover : ∀ state, state ∈ states) (first second : State) :
    checkBranchingEquivalence actions states edge observe first second = true ↔
      branchingReadout (fun action start finish => edge action start finish = true) observe first =
        branchingReadout (fun action start finish => edge action start finish = true) observe second := by
  obtain ⟨finite, count⟩ := finite_card_le_of_complete_list states statesCover
  letI : Finite State := finite
  letI : Nonempty (Quotient (Setoid.ker observe)) := ⟨Quotient.mk _ first⟩
  have positive : 0 < Nat.card (Quotient (Setoid.ker observe)) := Finite.card_pos
  have enough : Nat.card State - Nat.card (Quotient (Setoid.ker observe)) ≤ states.length - 1 := by omega
  unfold checkBranchingEquivalence
  rw [check_relational_round_correct actions states edge observe actionsCover statesCover]
  rw [relational_round_eq_branching_of_enough (fun action start finish => edge action start finish = true) observe _ enough]
  exact Iff.rfl

end VerifiedIdent.Hierarchy
