import VerifiedIdent.Branching.FluxProbabilityRefinement
import VerifiedIdent.Branching.ProbabilityDecision
import VerifiedIdent.Branching.ProbabilityTable

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {actionCount stateCount : Nat} {Observation : Type u} {Flux : Type v}

private def rowLabels (states : List State) (firstLabel secondLabel : State → Flux) : List Flux :=
  states.map firstLabel ++ states.map secondLabel

@[noinline, nospecialize] private def agreesOnFluxClasses [DecidableEq Flux]
    (actions : List Action) (states : List State) (weights : Action → State → State → ℚ)
    (flux : Action → State → State → Flux) (related : State → State → Bool) (first second : State) : Bool :=
  actions.all fun action =>
    let labels := rowLabels states (flux action first) (flux action second)
    states.all fun representative => labels.all fun label =>
      decide (ProbabilityTable.sumMatching (weights action first)
          (fun finish => related finish representative && decide (flux action first finish = label)) states =
        ProbabilityTable.sumMatching (weights action second)
          (fun finish => related finish representative && decide (flux action second finish = label)) states)

def checkFluxProbabilityRound [DecidableEq Observation] [DecidableEq Flux]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (flux : Fin actionCount → Fin stateCount → Fin stateCount → Flux)
    (depth : Nat) (first second : Fin stateCount) : Bool :=
  let states := List.finRange stateCount
  let readsSame := fun left right => decide (observe left = observe right)
  ProbabilityTable.check states readsSame
    (fun related left right =>
      readsSame left right && agreesOnFluxClasses (List.finRange actionCount) states weights flux related left right)
    depth first second

def checkFluxProbabilityEquivalence [DecidableEq Observation] [DecidableEq Flux]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (flux : Fin actionCount → Fin stateCount → Fin stateCount → Flux) (first second : Fin stateCount) : Bool :=
  checkFluxProbabilityRound weights observe flux (stateCount - 1) first second

private theorem class_flux_probability_zero_of_unlisted
    (weights : Distribution (Finset.univ : Finset (Fin stateCount))) (partition : Setoid (Fin stateCount))
    (labelOf : Fin stateCount → Flux) (representative : Fin stateCount) (label : Flux)
    (unlisted : label ∉ (List.finRange stateCount).map labelOf) :
    classFluxProbability weights partition labelOf representative label = 0 := by
  classical
  unfold classFluxProbability
  apply Finset.sum_eq_zero
  intro finish included
  exact (unlisted (List.mem_map.mpr ⟨finish, List.mem_finRange _, (Finset.mem_filter.mp included).2.2⟩)).elim

private theorem sum_matching_cast_eq_class_flux_probability
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1)
    (action : Fin actionCount) (start representative : Fin stateCount) (partition : Setoid (Fin stateCount))
    (labelOf : Fin stateCount → Flux) (label : Flux) (test : Fin stateCount → Bool)
    (correct : ∀ finish, test finish = true ↔ partition finish representative ∧ labelOf finish = label) :
    (ProbabilityTable.sumMatching (Weight := ℚ) (weights action start) test (List.finRange stateCount) : ℝ) =
      classFluxProbability (rationalKernel weights nonnegative normalized action start)
        partition labelOf representative label := by
  classical
  unfold classFluxProbability
  exact ProbabilityTable.cast_sum_matching_eq_filter_mass (weights action start) test _ correct

theorem check_flux_probability_round_correct [DecidableEq Observation] [DecidableEq Flux]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (flux : Fin actionCount → Fin stateCount → Fin stateCount → Flux)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1)
    (depth : Nat) (first second : Fin stateCount) :
    checkFluxProbabilityRound weights observe flux depth first second = true ↔
      fluxProbabilityRound (rationalKernel weights nonnegative normalized) observe flux depth first second := by
  induction depth generalizing first second with
  | zero =>
    unfold checkFluxProbabilityRound
    rw [ProbabilityTable.check_zero_iff (covers := fun _ => List.mem_finRange _)]
    simp [fluxProbabilityRound, Setoid.ker_def]
  | succ depth ih =>
    let actions := List.finRange actionCount
    let states := List.finRange stateCount
    let related := checkFluxProbabilityRound weights observe flux depth
    let transition := rationalKernel weights nonnegative normalized
    let partition := fluxProbabilityRound transition observe flux depth
    change checkFluxProbabilityRound weights observe flux (depth + 1) first second = true ↔
      observe first = observe second ∧ ∀ action representative label,
        classFluxProbability (transition action first) partition (flux action first) representative label =
          classFluxProbability (transition action second) partition (flux action second) representative label
    have observationAndClasses :
        checkFluxProbabilityRound weights observe flux (depth + 1) first second = true ↔
          observe first = observe second ∧ agreesOnFluxClasses actions states weights flux related first second = true := by
      unfold checkFluxProbabilityRound
      rw [ProbabilityTable.check_succ_iff (covers := fun _ => List.mem_finRange _)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rfl
    rw [observationAndClasses]
    refine and_congr Iff.rfl ?_
    simp only [agreesOnFluxClasses, List.all_eq_true, decide_eq_true_eq, actions, states, List.mem_finRange, true_implies]
    have compare (action : Fin actionCount) (representative : Fin stateCount) (label : Flux) :
        ProbabilityTable.sumMatching (weights action first)
            (fun finish => related finish representative && decide (flux action first finish = label)) states =
          ProbabilityTable.sumMatching (weights action second)
            (fun finish => related finish representative && decide (flux action second finish = label)) states ↔
        classFluxProbability (transition action first) partition (flux action first) representative label =
          classFluxProbability (transition action second) partition (flux action second) representative label := by
      have mass (start : Fin stateCount) :=
        sum_matching_cast_eq_class_flux_probability weights nonnegative normalized action start representative partition
          (flux action start) label
          (fun finish => related finish representative && decide (flux action start finish = label))
          (fun finish => by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact and_congr (ih finish representative) Iff.rfl)
      rw [← mass first, ← mass second, Rat.cast_inj]
    constructor
    · intro agrees action representative label
      by_cases listed : label ∈ rowLabels states (flux action first) (flux action second)
      · exact (compare action representative label).mp (agrees action representative label listed)
      · have missingFirst : label ∉ states.map (flux action first) :=
          fun member => listed (List.mem_append_left _ member)
        have missingSecond : label ∉ states.map (flux action second) :=
          fun member => listed (List.mem_append_right _ member)
        rw [class_flux_probability_zero_of_unlisted _ _ _ _ _ missingFirst,
          class_flux_probability_zero_of_unlisted _ _ _ _ _ missingSecond]
    · intro agrees action representative label _
      exact (compare action representative label).mpr (agrees action representative label)

theorem check_flux_probability_equivalence_correct [DecidableEq Observation] [DecidableEq Flux]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (flux : Fin actionCount → Fin stateCount → Fin stateCount → Flux)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1) (first second : Fin stateCount) :
    checkFluxProbabilityEquivalence weights observe flux first second = true ↔
      fluxProbabilityRound (rationalKernel weights nonnegative normalized) observe flux
        (Nat.card (Fin stateCount) - Nat.card (Quotient (Setoid.ker observe))) first second := by
  letI : Nonempty (Quotient (Setoid.ker observe)) := ⟨Quotient.mk _ first⟩
  have positive : 0 < Nat.card (Quotient (Setoid.ker observe)) := Finite.card_pos
  have count : Nat.card (Fin stateCount) = stateCount := by simp [Nat.card_eq_fintype_card]
  have enough : Nat.card (Fin stateCount) - Nat.card (Quotient (Setoid.ker observe)) ≤ stateCount - 1 := by omega
  unfold checkFluxProbabilityEquivalence
  rw [check_flux_probability_round_correct weights observe flux nonnegative normalized,
    flux_probability_round_eq_coarsest_of_enough (rationalKernel weights nonnegative normalized) observe flux _ enough]

end VerifiedIdent.Branching
