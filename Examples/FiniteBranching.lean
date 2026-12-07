import VerifiedIdent.Hierarchy.RelationalLimit

namespace VerifiedIdent.Examples.FiniteBranching

open VerifiedIdent.Hierarchy

abbrev State := Nat × Bool

def countdown (_ : Unit) (start finish : State) : Prop :=
  finish.1 + 1 = start.1

def observe (_ : State) : Unit := ()

theorem infinitely_many_states : Infinite State :=
  Infinite.of_injective (fun count : Nat => (count, false)) fun _ _ same => congrArg Prod.fst same

theorem finite_successors (action : Unit) (start : State) : Finite { finish // countdown action start finish } := by
  apply Finite.of_injective (fun point : { finish // countdown action start finish } => point.val.2)
  intro first second sameHidden
  apply Subtype.ext
  exact Prod.ext (Nat.add_right_cancel (first.property.trans second.property.symm)) sameHidden

theorem two_distinct_successors :
    ∃ first second : State, first ≠ second ∧
      countdown () (1, false) first ∧ countdown () (1, false) second := by
  refine ⟨(0, false), (0, true), ?_, rfl, rfl⟩
  intro same
  exact Bool.false_ne_true (congrArg Prod.snd same)

private theorem same_count_matches (depth : Nat) {first second : State} (same : first.1 = second.1) :
    relationalRound countdown observe depth first second := by
  cases depth with
  | zero => rfl
  | succ depth =>
    have transfer (start other : State) (countEqual : start.1 = other.1) :
        MatchesSuccessors countdown (relationalRound countdown observe depth) start other := by
      intro _ finish moves
      exact ⟨finish, moves.trans countEqual, (relationalRound countdown observe depth).refl' finish⟩
    exact ⟨rfl, transfer first second same, transfer second first same.symm⟩

theorem hidden_bits_merge (count : Nat) :
    branchingReadout countdown observe (count, false) = branchingReadout countdown observe (count, true) :=
  (all_relational_rounds_iff_branching_of_finite_successors countdown observe finite_successors
    (count, false) (count, true)).mp fun depth => same_count_matches depth rfl

private theorem matches_before_deadlock (depth : Nat) (first second : State)
    (firstEnough : depth ≤ first.1) (secondEnough : depth ≤ second.1) :
    relationalRound countdown observe depth first second := by
  induction depth generalizing first second with
  | zero => rfl
  | succ depth ih =>
    have transfer (start other : State) (startEnough : depth + 1 ≤ start.1) (otherEnough : depth + 1 ≤ other.1) :
        MatchesSuccessors countdown (relationalRound countdown observe depth) start other := by
      intro action finish moves
      let next : State := (other.1 - 1, false)
      have movesNext : countdown action other next := by
        change other.1 - 1 + 1 = other.1
        omega
      change finish.1 + 1 = start.1 at moves
      refine ⟨next, movesNext, ih finish next (by omega) ?_⟩
      change depth ≤ other.1 - 1
      omega
    exact ⟨rfl, transfer first second firstEnough secondEnough, transfer second first secondEnough firstEnough⟩

private theorem adjacent_counts_separate (count : Nat) (firstHidden secondHidden : Bool) :
    ¬ relationalRound countdown observe (count + 1) (count, firstHidden) (count + 1, secondHidden) := by
  induction count generalizing firstHidden secondHidden with
  | zero =>
    intro related
    obtain ⟨next, impossible, _⟩ := related.2.2 () (0, false) rfl
    change next.1 + 1 = 0 at impossible
    omega
  | succ count ih =>
    intro related
    obtain ⟨next, moves, same⟩ := related.2.2 () (count + 1, false) rfl
    have nextCount : next.1 = count := Nat.add_right_cancel moves
    have nextAtCount : next = (count, next.2) := Prod.ext nextCount rfl
    rw [nextAtCount] at same
    exact ih next.2 false ((relationalRound countdown observe (count + 1)).symm' same)

theorem no_uniform_depth (depth : Nat) :
    ∃ first second : State, relationalRound countdown observe depth first second ∧
      branchingReadout countdown observe first ≠ branchingReadout countdown observe second := by
  refine ⟨(depth, false), (depth + 1, true),
    matches_before_deadlock depth _ _ (Nat.le_refl _) (Nat.le_succ _), ?_⟩
  intro same
  exact adjacent_counts_separate depth false true (branching_kernel_le_relational_round countdown observe _ same)

end VerifiedIdent.Examples.FiniteBranching
