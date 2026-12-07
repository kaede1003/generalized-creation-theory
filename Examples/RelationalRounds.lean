import VerifiedIdent.Hierarchy.RelationalRounds

namespace VerifiedIdent.Examples.RelationalRounds

open VerifiedIdent.Hierarchy

def loopOnlyTrue (_ : Unit) (start finish : Bool) : Prop :=
  start = true ∧ finish = true

theorem deadlock_requires_one_round :
    relationalRound loopOnlyTrue (fun _ => ()) 0 false true ∧
      ¬ relationalRound loopOnlyTrue (fun _ => ()) 1 false true := by
  refine ⟨rfl, ?_⟩
  intro related
  obtain ⟨_, moves, _⟩ := related.2.2 () true ⟨rfl, rfl⟩
  exact Bool.false_ne_true moves.1

def countdownStep {limit : Nat} (_ : Unit) (start finish : Fin (limit + 1)) : Prop :=
  finish.val + 1 = start.val

private noncomputable def previous {limit : Nat} (point : Fin (limit + 1)) : Fin (limit + 1) :=
  ⟨point.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) point.isLt⟩

private theorem moves_to_previous {limit : Nat} (point : Fin (limit + 1))
    (positive : 0 < point.val) : countdownStep () point (previous point) := by
  change point.val - 1 + 1 = point.val
  omega

theorem countdown_round_iff_min {limit : Nat} (depth : Nat) (first second : Fin (limit + 1)) :
    relationalRound countdownStep (fun _ => ()) depth first second ↔
      min first.val depth = min second.val depth := by
  induction depth generalizing first second with
  | zero =>
    change (() : Unit) = () ↔ min first.val 0 = min second.val 0
    simp
  | succ depth ih =>
    change ((() : Unit) = () ∧
      MatchesSuccessors countdownStep (relationalRound countdownStep (fun _ => ()) depth) first second ∧
      MatchesSuccessors countdownStep (relationalRound countdownStep (fun _ => ()) depth) second first) ↔
      min first.val (depth + 1) = min second.val (depth + 1)
    constructor
    · rintro ⟨_, forward, backward⟩
      by_cases firstPositive : 0 < first.val
      · obtain ⟨next, moves, related⟩ := forward () _ (moves_to_previous first firstPositive)
        have equal := (ih (previous first) next).mp related
        change min (first.val - 1) depth = min next.val depth at equal
        change next.val + 1 = second.val at moves
        omega
      · by_cases secondPositive : 0 < second.val
        · obtain ⟨next, moves, _⟩ := backward () _ (moves_to_previous second secondPositive)
          change next.val + 1 = first.val at moves
          omega
        · omega
    · intro equal
      have transfer (start other : Fin (limit + 1))
          (same : min start.val (depth + 1) = min other.val (depth + 1)) :
          MatchesSuccessors countdownStep (relationalRound countdownStep (fun _ => ()) depth) start other := by
        intro _ finish moves
        change finish.val + 1 = start.val at moves
        have positive : 0 < other.val := by omega
        refine ⟨previous other, moves_to_previous other positive, (ih finish (previous other)).mpr ?_⟩
        change min finish.val depth = min (other.val - 1) depth
        omega
      exact ⟨rfl, transfer first second equal, transfer second first equal.symm⟩

theorem countdown_round_bound_is_sharp (depth : Nat) :
    ∃ first second : Fin (depth + 2),
      relationalRound countdownStep (fun _ => ()) depth first second ∧
        ¬ relationalRound countdownStep (fun _ => ()) (depth + 1) first second := by
  let low : Fin (depth + 2) := ⟨depth, by omega⟩
  let high : Fin (depth + 2) := ⟨depth + 1, Nat.lt_succ_self _⟩
  refine ⟨low, high, (countdown_round_iff_min depth low high).mpr ?_, ?_⟩
  · change min depth depth = min (depth + 1) depth
    omega
  · intro related
    have equal := (countdown_round_iff_min (depth + 1) low high).mp related
    change min depth (depth + 1) = min (depth + 1) (depth + 1) at equal
    omega

end VerifiedIdent.Examples.RelationalRounds
