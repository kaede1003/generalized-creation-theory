import GCT.Causality.BinaryBiasGapStability
import Examples.BinaryWordStability

namespace GCT.Examples.BinaryBiasGapStability

open GCT.Causality GCT.Entropy
open GCT.Examples.BinaryMomentStability (firstPrior secondPrior)
open GCT.Examples.BinaryWordStability
  (channel targetClass two_bias_classes wordTotalVariation word_total_variation_eq_half
    class_selector_coefficient_sum class_error_bound_is_attained)

theorem half_bias_classes_separated (first second : ↥(binaryBiases channel)) (different : first ≠ second) :
    (1 / 2 : ℝ) ≤ |first.val - second.val| := by
  obtain ⟨firstState, rfl⟩ := binary_bias_class_surjective channel first
  obtain ⟨secondState, rfl⟩ := binary_bias_class_surjective channel second
  cases firstState <;> cases secondState
  · exact (different rfl).elim
  · change (1 / 2 : ℝ) ≤ |0 - 1 / 2|
    rw [zero_sub, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · change (1 / 2 : ℝ) ≤ |1 / 2 - 0|
    rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · exact (different rfl).elim

theorem gap_stability_bound :
    |(binaryBiasPrior channel firstPrior).mass targetClass - (binaryBiasPrior channel secondPrior).mass targetClass| ≤
      wordTotalVariation * (2 / (1 / 2) : ℝ) ^ ((binaryBiases channel).card - 1) :=
  abs_binary_bias_prior_mass_sub_le_word_total_variation_of_gap firstPrior secondPrior channel targetClass 1
    (by rw [two_bias_classes]) (1 / 2) (by norm_num) half_bias_classes_separated

theorem gap_upper_bound_eq_two : wordTotalVariation * (2 / (1 / 2) : ℝ) ^ ((binaryBiases channel).card - 1) = 2 := by
  rw [word_total_variation_eq_half, two_bias_classes]
  norm_num

theorem actual_class_mass_error_eq_one :
    |(binaryBiasPrior channel firstPrior).mass targetClass - (binaryBiasPrior channel secondPrior).mass targetClass| =
      1 := by
  rw [class_error_bound_is_attained, word_total_variation_eq_half, class_selector_coefficient_sum]
  norm_num

theorem gap_bound_is_strict :
    |(binaryBiasPrior channel firstPrior).mass targetClass - (binaryBiasPrior channel secondPrior).mass targetClass| <
      wordTotalVariation * (2 / (1 / 2) : ℝ) ^ ((binaryBiases channel).card - 1) := by
  rw [actual_class_mass_error_eq_one, gap_upper_bound_eq_two]
  norm_num

end GCT.Examples.BinaryBiasGapStability
