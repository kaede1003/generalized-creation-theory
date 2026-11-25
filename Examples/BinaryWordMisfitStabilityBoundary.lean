import GCT.Causality.CrossBinaryMoments
import Examples.BinaryWordCalibrationBoundary

namespace GCT.Examples.BinaryWordMisfitStabilityBoundary

open GCT.Causality GCT.Entropy
open GCT.Examples.BinaryBiasGapStabilityBoundary (gapChannel)
open GCT.Examples.BinaryWordCalibrationBoundary (channel firstPrior secondPrior bias_errors_zero word_total_variation_eq_one)

noncomputable def referenceChannel := channel

noncomputable def fittedChannel := gapChannel (3 / 4) (by norm_num) (by norm_num)

noncomputable def referencePrior : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

noncomputable def fittedPrior : BinaryLaw := binaryDistribution (2 / 3) (by norm_num) (by norm_num)

noncomputable def referenceTarget := binaryBiasClass referenceChannel true

private theorem reference_class_mass (prior : BinaryLaw) :
    (binaryBiasPrior referenceChannel prior).mass referenceTarget = prior.mass true := by
  have selected (state : Bool) : binaryBiasClass referenceChannel state = referenceTarget ↔ state = true := by
    constructor
    · intro same
      have equal := congrArg Subtype.val same
      cases state
      · change (0 : ℝ) = 1 at equal
        norm_num at equal
      · rfl
    · rintro rfl
      rfl
  rw [binary_bias_prior_mass]
  simp [selected]

theorem calibration_error_at_true : |(referenceChannel true).mass true - (fittedChannel true).mass true| = 1 / 4 := by
  change |(1 : ℝ) - 3 / 4| = _
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 3 / 4)]
  norm_num

theorem calibration_errors_le_quarter (state : Bool) :
    |(referenceChannel state).mass true - (fittedChannel state).mass true| ≤ 1 / 4 := by
  cases state
  · change |(0 : ℝ) - 0| ≤ _
    norm_num
  · rw [calibration_error_at_true]

theorem fitted_word_law_agrees :
    mixture referencePrior (binaryWordChannel referenceChannel 1) =
      mixture fittedPrior (binaryWordChannel fittedChannel 1) := by
  apply (binary_word_return_eq_iff_cross_moments referenceChannel fittedChannel referencePrior fittedPrior 1).2
  intro degree bounded
  interval_cases degree <;>
    norm_num [expectation, Fintype.sum_bool, referenceChannel, channel, fittedChannel,
      gapChannel, referencePrior, fittedPrior, binaryDistribution]

theorem fitted_word_total_variation_zero :
    totalVariation (mixture referencePrior (binaryWordChannel referenceChannel 1))
      (mixture fittedPrior (binaryWordChannel fittedChannel 1)) = 0 := by
  rw [fitted_word_law_agrees, total_variation_self]

theorem reference_class_mass_error_eq_one_sixth :
    |(binaryBiasPrior referenceChannel referencePrior).mass referenceTarget -
      (binaryBiasPrior referenceChannel fittedPrior).mass referenceTarget| = 1 / 6 := by
  rw [reference_class_mass, reference_class_mass]
  change |(1 / 2 : ℝ) - 2 / 3| = _
  rw [abs_of_nonpos (by norm_num : (1 / 2 : ℝ) - 2 / 3 ≤ 0)]
  norm_num

theorem zero_calibration_with_positive_fit (reads : ℕ) (positive : 0 < reads) :
    (∀ state, |(referenceChannel state).mass true - (referenceChannel state).mass true| = 0) ∧
      totalVariation (mixture firstPrior (binaryWordChannel referenceChannel reads))
        (mixture secondPrior (binaryWordChannel referenceChannel reads)) = 1 ∧
      |(binaryBiasPrior referenceChannel firstPrior).mass referenceTarget -
        (binaryBiasPrior referenceChannel secondPrior).mass referenceTarget| = 1 := by
  refine ⟨bias_errors_zero, word_total_variation_eq_one reads positive, ?_⟩
  rw [reference_class_mass, reference_class_mass]
  norm_num [firstPrior, secondPrior]

end GCT.Examples.BinaryWordMisfitStabilityBoundary
