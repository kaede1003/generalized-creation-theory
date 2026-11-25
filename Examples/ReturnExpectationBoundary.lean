import Examples.ReturnExpectation
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.ReturnExpectationBoundary

open GCT.Causality GCT.Entropy
open GCT.Examples.ReturnExpectation (mergedChannel merged_channel_first_rows_equal)
open scoped BigOperators

private abbrev Prior := Distribution (Finset.univ : Finset (Fin 3))

noncomputable def firstIndicator (state : Fin 3) : ℝ := if state.val = 0 then 1 else 0

private theorem expectation_at_point (chosen : Fin 3) (quantity : Fin 3 → ℝ) :
    expectation (pointDistribution chosen) quantity = quantity chosen := by
  unfold expectation
  rw [Finset.sum_eq_single_of_mem chosen (Finset.mem_univ chosen)]
  · simp
  · intro state _ different
    simp [point_distribution_mass_of_ne chosen state different]

private theorem return_at_point (chosen : Fin 3) : mixture (pointDistribution chosen) mergedChannel =
    mergedChannel chosen := by
  rw [binary_law_eq_iff_true_mass]
  exact expectation_at_point chosen (fun state => (mergedChannel state).mass true)

theorem point_priors_same_return :
    mixture (pointDistribution (0 : Fin 3)) mergedChannel = mixture (pointDistribution (1 : Fin 3)) mergedChannel := by
  rw [return_at_point, return_at_point, merged_channel_first_rows_equal]

theorem first_indicator_expectations :
    expectation (pointDistribution (0 : Fin 3)) firstIndicator = 1 ∧
      expectation (pointDistribution (1 : Fin 3)) firstIndicator = 0 := by
  simp [expectation_at_point, firstIndicator, Fin.coe_ofNat_eq_mod]

noncomputable def signedVariation (state : Fin 3) : ℝ :=
  (pointDistribution (0 : Fin 3)).mass state - (pointDistribution (1 : Fin 3)).mass state

theorem signed_variation_coordinates :
    signedVariation 0 = 1 ∧ signedVariation 1 = -1 ∧ signedVariation 2 = 0 := by
  have oneNeZero : (1 : Fin 3) ≠ 0 := by decide
  have twoNeZero : (2 : Fin 3) ≠ 0 := by decide
  have twoNeOne : (2 : Fin 3) ≠ 1 := by decide
  norm_num [signedVariation, oneNeZero, Ne.symm oneNeZero, twoNeZero, twoNeOne]

theorem invisible_variation_changes_expectation :
    (∑ state, signedVariation state) = 0 ∧
      (∀ outcome, finiteChannelEffect mergedChannel signedVariation outcome = 0) ∧
      (∑ state, signedVariation state * firstIndicator state) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [signedVariation, Finset.sum_sub_distrib, (pointDistribution (0 : Fin 3)).normalized,
      (pointDistribution (1 : Fin 3)).normalized, sub_self]
  · exact (finite_return_eq_iff_effect_zero mergedChannel _ _).mp point_priors_same_return
  · simp only [signedVariation, sum_weighted_mass_difference, first_indicator_expectations.1,
      first_indicator_expectations.2, sub_zero]

theorem first_indicator_not_recoverable :
    ¬ ∃ decode : Clock.Reading (fun prior : Prior => mixture prior mergedChannel) → ℝ,
      ∀ prior, decode (Clock.read (fun prior => mixture prior mergedChannel) prior) = expectation prior firstIndicator := by
  rintro ⟨decode, correct⟩
  have agrees (first second : Prior) (same : mixture first mergedChannel = mixture second mergedChannel) :
      expectation first firstIndicator = expectation second firstIndicator := by
    have equalReading : Clock.read (fun prior => mixture prior mergedChannel) first =
        Clock.read (fun prior => mixture prior mergedChannel) second := Subtype.ext same
    exact (correct first).symm.trans ((congrArg decode equalReading).trans (correct second))
  obtain ⟨zeroTotal, vanishes, changes⟩ := invisible_variation_changes_expectation
  have zero := (finite_return_expectation_eq_iff mergedChannel firstIndicator).mp agrees signedVariation zeroTotal vanishes
  rw [changes] at zero
  norm_num at zero

end GCT.Examples.ReturnExpectationBoundary
