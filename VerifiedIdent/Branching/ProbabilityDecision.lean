import VerifiedIdent.Branching.ProbabilityRefinement
import VerifiedIdent.Branching.ProbabilityTable

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {actionCount stateCount : Nat} {Observation : Type u}

@[noinline, nospecialize] private def agreesOnClasses (actions : List Action) (states : List State)
    (weights : Action → State → State → ℚ) (related : State → State → Bool) (first second : State) : Bool :=
  actions.all fun action => states.all fun representative =>
    let inClass := fun finish => related finish representative
    decide (ProbabilityTable.sumMatching (weights action first) inClass states =
      ProbabilityTable.sumMatching (weights action second) inClass states)

def checkProbabilityRound [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (depth : Nat) (first second : Fin stateCount) : Bool :=
  let states := List.finRange stateCount
  let readsSame := fun left right => decide (observe left = observe right)
  ProbabilityTable.check states readsSame
    (fun related left right =>
      readsSame left right && agreesOnClasses (List.finRange actionCount) states weights related left right)
    depth first second

def checkProbabilityEquivalence [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (first second : Fin stateCount) : Bool :=
  checkProbabilityRound weights observe (stateCount - 1) first second

noncomputable def rationalKernel (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1)
    (action : Fin actionCount) (start : Fin stateCount) : Distribution (Finset.univ : Finset (Fin stateCount)) where
  mass finish := weights action start finish
  nonnegative finish _ := Rat.cast_nonneg.mpr (nonnegative action start finish)
  normalized := by
    simpa only [Rat.cast_sum, Rat.cast_one] using congrArg (fun value : ℚ => (value : ℝ)) (normalized action start)

private theorem sum_matching_cast_eq_class_probability (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1) (action : Fin actionCount)
    (start representative : Fin stateCount) (partition : Setoid (Fin stateCount)) (inClass : Fin stateCount → Bool)
    (correct : ∀ finish, inClass finish = true ↔ partition finish representative) :
    (ProbabilityTable.sumMatching (Weight := ℚ) (weights action start) inClass (List.finRange stateCount) : ℝ) =
      classProbability (rationalKernel weights nonnegative normalized action start) partition representative := by
  classical
  unfold classProbability
  exact ProbabilityTable.cast_sum_matching_eq_filter_mass (weights action start) inClass _ correct

theorem check_probability_round_correct [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1)
    (depth : Nat) (first second : Fin stateCount) :
    checkProbabilityRound weights observe depth first second = true ↔
      probabilityRound (rationalKernel weights nonnegative normalized) observe depth first second := by
  induction depth generalizing first second with
  | zero =>
    unfold checkProbabilityRound
    rw [ProbabilityTable.check_zero_iff (covers := fun _ => List.mem_finRange _)]
    simp [probabilityRound, Setoid.ker_def]
  | succ depth ih =>
    let actions := List.finRange actionCount
    let states := List.finRange stateCount
    let related := checkProbabilityRound weights observe depth
    let transition := rationalKernel weights nonnegative normalized
    let partition := probabilityRound transition observe depth
    change checkProbabilityRound weights observe (depth + 1) first second = true ↔
      observe first = observe second ∧ ∀ action representative,
        classProbability (transition action first) partition representative =
          classProbability (transition action second) partition representative
    have observationAndClasses :
        checkProbabilityRound weights observe (depth + 1) first second = true ↔
          observe first = observe second ∧
          agreesOnClasses actions states weights related first second = true := by
      unfold checkProbabilityRound
      rw [ProbabilityTable.check_succ_iff (covers := fun _ => List.mem_finRange _)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rfl
    rw [observationAndClasses]
    refine and_congr Iff.rfl ?_
    simp only [agreesOnClasses, List.all_eq_true, decide_eq_true_eq, actions, states, List.mem_finRange, true_implies]
    have compare (action : Fin actionCount) (representative : Fin stateCount) :
        ProbabilityTable.sumMatching (weights action first) (fun finish => related finish representative) states =
          ProbabilityTable.sumMatching (weights action second) (fun finish => related finish representative) states ↔
        classProbability (transition action first) partition representative =
          classProbability (transition action second) partition representative := by
      have correct (finish : Fin stateCount) :
        related finish representative = true ↔ partition finish representative := ih finish representative
      have classMass (start : Fin stateCount) :=
        sum_matching_cast_eq_class_probability weights nonnegative normalized action start representative partition _ correct
      rw [← classMass first, ← classMass second, Rat.cast_inj]
    exact ⟨fun agree action representative => (compare action representative).mp (agree action representative),
      fun agree action representative => (compare action representative).mpr (agree action representative)⟩

theorem check_probability_equivalence_correct [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1) (first second : Fin stateCount) :
    checkProbabilityEquivalence weights observe first second = true ↔
      probabilityRound (rationalKernel weights nonnegative normalized) observe
        (Nat.card (Fin stateCount) - Nat.card (Quotient (Setoid.ker observe))) first second := by
  letI : Nonempty (Quotient (Setoid.ker observe)) := ⟨Quotient.mk _ first⟩
  have positive : 0 < Nat.card (Quotient (Setoid.ker observe)) := Finite.card_pos
  have count : Nat.card (Fin stateCount) = stateCount := by simp [Nat.card_eq_fintype_card]
  have enough : Nat.card (Fin stateCount) - Nat.card (Quotient (Setoid.ker observe)) ≤ stateCount - 1 := by omega
  unfold checkProbabilityEquivalence
  rw [check_probability_round_correct weights observe nonnegative normalized,
    probability_round_eq_coarsest_of_enough (rationalKernel weights nonnegative normalized) observe _ enough]

end VerifiedIdent.Branching
