import GCT.Branching.ObservationDiscrimination
import Examples.PairedBranchObservations

namespace GCT.Examples.ObservationDiscrimination

open GCT.Branching GCT.Entropy
open GCT.Examples.BranchObservations (branches singleDraw observerWeighted)
open GCT.Examples.PairedBranchObservations
  (independentFair repeatedRead independent_fair_pair_probabilities repeated_draw_equal_probability
    repeated_draws_agree_on_pair_events)

noncomputable def independentPairObservedLaw : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  observedLaw independentFair id

noncomputable def repeatedPairObservedLaw : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  observedLaw singleDraw repeatedRead

def equalPairEvent (pair : Bool × Bool) : Prop := pair ∈ pairEqual

theorem independent_pair_equal_probability :
    predicateProbability independentPairObservedLaw equalPairEvent = 1 / 2 :=
  (predicate_probability_observed_law independentFair id pairEqual).trans independent_fair_pair_probabilities.2.2

theorem repeated_pair_equal_probability :
    predicateProbability repeatedPairObservedLaw equalPairEvent = 1 :=
  (predicate_probability_observed_law singleDraw repeatedRead pairEqual).trans (repeated_draw_equal_probability singleDraw)

/-- The midpoint is three quarters for the independent and repeated fair-bit models. -/
theorem sixteen_pair_midpoint_error_bounds :
    predicateProbability (independentSamples independentPairObservedLaw 16)
        (ChoosesHigherAtMidpoint equalPairEvent (1 / 2) 1) ≤ 1 / 4 ∧
      predicateProbability (independentSamples repeatedPairObservedLaw 16)
        (fun sample => ¬ ChoosesHigherAtMidpoint equalPairEvent (1 / 2) 1 sample) = 0 := by
  classical
  have ordered : predicateProbability independentPairObservedLaw equalPairEvent <
      predicateProbability repeatedPairObservedLaw equalPairEvent := by
    rw [independent_pair_equal_probability, repeated_pair_equal_probability]
    norm_num
  obtain ⟨lowerError, higherError⟩ :=
    event_midpoint_error_bounds independentPairObservedLaw repeatedPairObservedLaw equalPairEvent ordered 16 (by decide)
  rw [independent_pair_equal_probability, repeated_pair_equal_probability] at lowerError higherError
  have lowerBound : (4 : ℝ) * (1 / 2) * (1 - 1 / 2) / ((16 : ℕ) * (1 - 1 / 2) ^ 2) = 1 / 4 := by norm_num
  have higherBound : (4 : ℝ) * 1 * (1 - 1) / ((16 : ℕ) * (1 - 1 / 2) ^ 2) = 0 := by norm_num
  rw [lowerBound] at lowerError
  rw [higherBound] at higherError
  refine ⟨lowerError, le_antisymm higherError ?_⟩
  rw [predicate_probability_eq_sum_ite]
  apply Finset.sum_nonneg
  intro sample included
  split
  · exact (independentSamples repeatedPairObservedLaw 16).nonnegative sample included
  · exact le_rfl

theorem repeated_models_distinct_weights : singleDraw ≠ observerWeighted := by
  intro same
  have sameMass := congrArg (fun law : Distribution branches => law.mass 0) same
  change (1 / 4 : ℝ) = 1 / 8 at sameMass
  norm_num at sameMass

theorem repeated_models_equal_observed_laws :
    repeatedPairObservedLaw = observedLaw observerWeighted repeatedRead :=
  (observed_laws_eq_iff_event_probabilities_agree singleDraw repeatedRead observerWeighted repeatedRead).mpr
    repeated_draws_agree_on_pair_events

theorem randomized_repeated_pair_errors_sum_one (count : ℕ)
    (decision : (Fin count → Bool × Bool) → Distribution (Finset.univ : Finset Bool)) :
    (mixture (independentSamples repeatedPairObservedLaw count) decision).mass true +
      (mixture (independentSamples (observedLaw observerWeighted repeatedRead) count) decision).mass false = 1 :=
  randomized_errors_sum_one_of_equal_observed_laws _ _ repeated_models_equal_observed_laws count decision

end GCT.Examples.ObservationDiscrimination
