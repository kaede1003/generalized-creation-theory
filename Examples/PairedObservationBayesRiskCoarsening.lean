import GCT.Branching.ObservationBayesRiskCoarsening
import Examples.ObservationBayesRisk
import GCT.Causality.BinaryReturn

namespace GCT.Examples.PairedObservationBayesRiskCoarsening

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ObservationDiscrimination
  (independentPairObservedLaw repeatedPairObservedLaw equalPairEvent)
open GCT.Examples.ObservationBayesRisk
  (independent_pair_mass repeated_pair_mass pair_batch_likelihood_decision_error)
open scoped BigOperators

/-- One bit records whether every pair in the batch is diagonal. -/
noncomputable def batchEqualityReadout {count : ℕ} (sample : Fin count → Bool × Bool) : Bool := by
  classical
  exact decide (∀ index, equalPairEvent (sample index))

private theorem batch_equality_readout_true {count : ℕ} (sample : Fin count → Bool × Bool) :
    batchEqualityReadout sample = true ↔ ∀ index, equalPairEvent (sample index) := by
  classical
  simp [batchEqualityReadout]

private theorem independent_batch_mass_le_repeated_of_all_equal {count : ℕ}
    (sample : Fin count → Bool × Bool) (allEqual : ∀ index, equalPairEvent (sample index)) :
    (independentSamples independentPairObservedLaw count).mass sample ≤
      (independentSamples repeatedPairObservedLaw count).mass sample := by
  change (∏ index, independentPairObservedLaw.mass (sample index)) ≤
    ∏ index, repeatedPairObservedLaw.mass (sample index)
  apply Finset.prod_le_prod
  · intro index _
    exact independentPairObservedLaw.nonnegative _ (Finset.mem_univ _)
  · intro index _
    rw [independent_pair_mass, repeated_pair_mass]
    norm_num [eventIndicator, allEqual index]

private theorem repeated_batch_mass_zero_of_not_all_equal {count : ℕ}
    (sample : Fin count → Bool × Bool) (notAllEqual : ¬ ∀ index, equalPairEvent (sample index)) :
    (independentSamples repeatedPairObservedLaw count).mass sample = 0 := by
  obtain ⟨index, unequal⟩ := not_forall.mp notAllEqual
  change (∏ index, repeatedPairObservedLaw.mass (sample index)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ index) (by simp [repeated_pair_mass, eventIndicator, unequal])

theorem equality_readout_no_opposite_likelihood (count : ℕ) :
    NoOppositeLikelihoodInFiber (independentSamples independentPairObservedLaw count)
      (independentSamples repeatedPairObservedLaw count) batchEqualityReadout := by
  intro first firstIncluded second _ same firstStrict
  have firstAllEqual : ∀ index, equalPairEvent (first index) := by
    by_contra notAllEqual
    rw [repeated_batch_mass_zero_of_not_all_equal first notAllEqual] at firstStrict
    exact (not_lt_of_ge ((independentSamples independentPairObservedLaw count).nonnegative first firstIncluded))
      firstStrict
  have secondTrue : batchEqualityReadout second = true :=
    same.symm.trans ((batch_equality_readout_true first).mpr firstAllEqual)
  exact not_lt_of_ge (independent_batch_mass_le_repeated_of_all_equal second
    ((batch_equality_readout_true second).mp secondTrue))

theorem equality_readout_likelihood_error (count : ℕ) :
    let first := observedLaw (independentSamples independentPairObservedLaw count) batchEqualityReadout
    let second := observedLaw (independentSamples repeatedPairObservedLaw count) batchEqualityReadout
    averageDecisionError first second (likelihoodDecision first second) = (1 / 2 : ℝ) ^ (count + 1) := by
  have preserved := (optimal_likelihood_decision_error_pushforward_eq_iff_no_opposite_likelihood
    (independentSamples independentPairObservedLaw count) (independentSamples repeatedPairObservedLaw count)
    batchEqualityReadout Finset.univ (fun _ _ => Finset.mem_univ _)).mpr (equality_readout_no_opposite_likelihood count)
  exact preserved.trans (pair_batch_likelihood_decision_error count)

/-- The first-coordinate readout keeps one bit from each pair. -/
def firstCoordinateWord {count : ℕ} (sample : Fin count → Bool × Bool) (index : Fin count) : Bool :=
  (sample index).1

private theorem first_coordinate_laws_equal :
    observedLaw independentPairObservedLaw Prod.fst = observedLaw repeatedPairObservedLaw Prod.fst := by
  apply (binary_law_eq_iff_true_mass _ _).mpr
  change readingProbability independentPairObservedLaw Prod.fst true =
    readingProbability repeatedPairObservedLaw Prod.fst true
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [independent_pair_mass, repeated_pair_mass, eventIndicator, equalPairEvent, pairEqual]

private theorem first_coordinate_word_mass {count : ℕ}
    (law : Distribution (Finset.univ : Finset (Bool × Bool))) (word : Fin count → Bool) :
    (observedLaw (independentSamples law count) firstCoordinateWord).mass word =
      ∏ index, (observedLaw law Prod.fst).mass (word index) := by
  classical
  change (∑ sample ∈ Finset.univ with firstCoordinateWord sample = word, ∏ index, law.mass (sample index)) =
    ∏ index, ∑ pair ∈ Finset.univ with pair.1 = word index, law.mass pair
  simp only [Finset.sum_filter]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro sample _
  rw [Fintype.prod_ite_zero]
  by_cases same : ∀ index, (sample index).1 = word index
  · have wordEq : firstCoordinateWord sample = word := funext same
    simp only [if_pos same, if_pos wordEq]
  · have wordNe : firstCoordinateWord sample ≠ word := fun equal => same (congrFun equal)
    simp only [if_neg same, if_neg wordNe]

theorem first_coordinate_word_laws_equal (count : ℕ) :
    observedLaw (independentSamples independentPairObservedLaw count) firstCoordinateWord =
      observedLaw (independentSamples repeatedPairObservedLaw count) firstCoordinateWord := by
  apply distribution_eq_of_mass
  funext word
  rw [first_coordinate_word_mass, first_coordinate_word_mass, first_coordinate_laws_equal]

theorem first_coordinate_word_average_error_eq_half (count : ℕ)
    (decision : (Fin count → Bool) → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError
      (observedLaw (independentSamples independentPairObservedLaw count) firstCoordinateWord)
      (observedLaw (independentSamples repeatedPairObservedLaw count) firstCoordinateWord) decision = 1 / 2 := by
  rw [first_coordinate_word_laws_equal]
  exact average_decision_error_same_law _ decision

theorem first_coordinate_word_error_strictly_larger (count : ℕ) (positive : 0 < count)
    (decision : (Fin count → Bool) → Distribution (Finset.univ : Finset Bool)) :
    (1 / 2 : ℝ) ^ (count + 1) < averageDecisionError
      (observedLaw (independentSamples independentPairObservedLaw count) firstCoordinateWord)
      (observedLaw (independentSamples repeatedPairObservedLaw count) firstCoordinateWord) decision := by
  rw [first_coordinate_word_average_error_eq_half]
  exact pow_lt_self_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

end GCT.Examples.PairedObservationBayesRiskCoarsening
