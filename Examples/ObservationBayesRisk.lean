import GCT.Branching.ObservationBayesRisk
import GCT.Entropy.TotalVariationOverlap
import Examples.ObservationDiscrimination

namespace GCT.Examples.ObservationBayesRisk

open GCT.Branching GCT.Entropy
open GCT.Examples.BranchObservations (branches coarse singleDraw)
open GCT.Examples.PairedBranchObservations (independentFair independentPairs repeatedRead)
open GCT.Examples.ObservationDiscrimination
  (independentPairObservedLaw repeatedPairObservedLaw equalPairEvent independent_pair_equal_probability)
open scoped BigOperators

private theorem independent_pair_mass (pair : Bool × Bool) :
    independentPairObservedLaw.mass pair = 1 / 4 := by
  rcases pair with ⟨first, second⟩
  change readingProbability independentFair id (first, second) = _
  cases first <;> cases second <;>
    norm_num [readingProbability, independentFair, independentPairs, Finset.filter_insert, Finset.filter_singleton]

private theorem repeated_pair_mass (pair : Bool × Bool) :
    repeatedPairObservedLaw.mass pair = (1 / 2) * eventIndicator equalPairEvent pair := by
  rcases pair with ⟨first, second⟩
  change readingProbability singleDraw repeatedRead (first, second) = _
  have firstWeight : singleDraw.mass 0 = 1 / 4 := rfl
  have secondWeight : singleDraw.mass 1 = 1 / 4 := rfl
  have thirdWeight : singleDraw.mass 2 = 1 / 2 := rfl
  cases first <;> cases second <;>
    norm_num [readingProbability, branches, repeatedRead, coarse, eventIndicator, equalPairEvent, pairEqual,
      Finset.filter_insert, Finset.filter_singleton, firstWeight, secondWeight, thirdWeight]

private theorem batch_shared_mass {count : ℕ} (sample : Fin count → Bool × Bool) :
    min ((independentSamples independentPairObservedLaw count).mass sample)
      ((independentSamples repeatedPairObservedLaw count).mass sample) =
      ∏ i, independentPairObservedLaw.mass (sample i) * eventIndicator equalPairEvent (sample i) := by
  classical
  by_cases allEqual : ∀ i, equalPairEvent (sample i)
  · have dominates : (independentSamples independentPairObservedLaw count).mass sample ≤
        (independentSamples repeatedPairObservedLaw count).mass sample := by
      change (∏ i, independentPairObservedLaw.mass (sample i)) ≤ ∏ i, repeatedPairObservedLaw.mass (sample i)
      apply Finset.prod_le_prod
      · intro i _
        rw [independent_pair_mass]
        norm_num
      · intro i _
        rw [independent_pair_mass, repeated_pair_mass]
        norm_num [eventIndicator, allEqual i]
    rw [min_eq_left dominates]
    change (∏ i, independentPairObservedLaw.mass (sample i)) = _
    simp [eventIndicator, allEqual]
  · obtain ⟨index, unequal⟩ := not_forall.mp allEqual
    have repeatedZero : (independentSamples repeatedPairObservedLaw count).mass sample = 0 := by
      change (∏ i, repeatedPairObservedLaw.mass (sample i)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ index) (by simp [repeated_pair_mass, eventIndicator, unequal])
    rw [repeatedZero, min_eq_right ((independentSamples independentPairObservedLaw count).nonnegative sample
      (Finset.mem_univ sample))]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ index)
    simp [eventIndicator, unequal]

/-- The shared mass of the two sample laws is the independent-bit probability that all recorded pairs agree. -/
theorem independent_repeated_pair_batch_overlap (count : ℕ) :
    (∑ sample, min ((independentSamples independentPairObservedLaw count).mass sample)
      ((independentSamples repeatedPairObservedLaw count).mass sample)) = (1 / 2 : ℝ) ^ count := by
  calc
    _ = ∑ sample : Fin count → Bool × Bool,
        ∏ i, independentPairObservedLaw.mass (sample i) * eventIndicator equalPairEvent (sample i) :=
      Finset.sum_congr rfl (fun sample _ => batch_shared_mass sample)
    _ = ∏ _ : Fin count, ∑ pair, independentPairObservedLaw.mass pair * eventIndicator equalPairEvent pair :=
      (Fintype.prod_sum fun (_ : Fin count) pair =>
        independentPairObservedLaw.mass pair * eventIndicator equalPairEvent pair).symm
    _ = _ := by
      change (∏ _ : Fin count, expectation independentPairObservedLaw (eventIndicator equalPairEvent)) = _
      simp [expectation_event_indicator_eq_probability, independent_pair_equal_probability]

theorem independent_repeated_pair_batch_total_variation (count : ℕ) :
    totalVariation (independentSamples independentPairObservedLaw count)
      (independentSamples repeatedPairObservedLaw count) = 1 - (1 / 2 : ℝ) ^ count := by
  rw [total_variation_eq_one_sub_sum_min_mass, independent_repeated_pair_batch_overlap]

private theorem pair_batch_error_bound_value (count : ℕ) :
    (1 - totalVariation (independentSamples independentPairObservedLaw count)
      (independentSamples repeatedPairObservedLaw count)) / 2 = (1 / 2 : ℝ) ^ (count + 1) := by
  rw [independent_repeated_pair_batch_total_variation, pow_succ]
  ring

theorem pair_batch_average_decision_error_lower_bound (count : ℕ)
    (decision : (Fin count → Bool × Bool) → Distribution (Finset.univ : Finset Bool)) :
    (1 / 2 : ℝ) ^ (count + 1) ≤ averageDecisionError (independentSamples independentPairObservedLaw count)
      (independentSamples repeatedPairObservedLaw count) decision := by
  rw [← pair_batch_error_bound_value]
  exact average_decision_error_ge_total_variation _ _ decision

/-- The likelihood rule attains the exact equal-prior error for any batch size. -/
theorem pair_batch_likelihood_decision_error (count : ℕ) :
    averageDecisionError (independentSamples independentPairObservedLaw count)
      (independentSamples repeatedPairObservedLaw count)
      (likelihoodDecision (independentSamples independentPairObservedLaw count)
        (independentSamples repeatedPairObservedLaw count)) = (1 / 2 : ℝ) ^ (count + 1) :=
  (optimal_likelihood_decision_error_eq _ _).trans (pair_batch_error_bound_value count)

end GCT.Examples.ObservationBayesRisk
