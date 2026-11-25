import GCT.Causality.BinaryWordMisfitStability

namespace GCT.Examples.BinaryWordMisfitStability

open GCT.Causality GCT.Entropy Polynomial
open scoped BigOperators

noncomputable def referencePrior : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

noncomputable def fittedPrior : BinaryLaw := binaryDistribution (3 / 4) (by norm_num) (by norm_num)

noncomputable def referenceChannel : Bool → BinaryLaw
  | false => binaryDistribution 0 le_rfl (by norm_num)
  | true => binaryDistribution 1 (by norm_num) le_rfl

noncomputable def fittedChannel : Bool → BinaryLaw
  | false => binaryDistribution 0 le_rfl (by norm_num)
  | true => binaryDistribution (3 / 4) (by norm_num) (by norm_num)

noncomputable def referenceTrueClass : ↥(binaryBiases referenceChannel) := binaryBiasClass referenceChannel true

noncomputable def wordMisfit : ℝ :=
  totalVariation (mixture referencePrior (binaryWordChannel referenceChannel 1))
    (mixture fittedPrior (binaryWordChannel fittedChannel 1))

noncomputable def weightedCalibration : ℝ :=
  expectation fittedPrior (fun state =>
    1 - (1 - |(referenceChannel state).mass true - (fittedChannel state).mass true|) ^ 1)

noncomputable def trueClassError : ℝ :=
  |(binaryBiasPrior referenceChannel referencePrior).mass referenceTrueClass -
    (binaryBiasPrior referenceChannel fittedPrior).mass referenceTrueClass|

theorem reference_fitted_true_probabilities :
    (mixture referencePrior (binaryWordChannel referenceChannel 1)).mass (fun _ => true) = 1 / 2 ∧
      (mixture fittedPrior (binaryWordChannel fittedChannel 1)).mass (fun _ => true) = 9 / 16 := by
  simp only [mixture, binary_word_channel_all_true, pow_one, Fintype.sum_bool]
  norm_num [referencePrior, fittedPrior, referenceChannel, fittedChannel, binaryDistribution]

theorem fit_tv_eq_one_sixteenth : wordMisfit = 1 / 16 := by
  rw [wordMisfit, one_read_binary_total_variation_eq_abs_moment_sub_of_channels]
  norm_num [expectation, Fintype.sum_bool, referencePrior, fittedPrior, referenceChannel, fittedChannel,
    binaryDistribution]

theorem weighted_calibration_eq_three_sixteenths : weightedCalibration = 3 / 16 := by
  norm_num [weightedCalibration, expectation, Fintype.sum_bool, fittedPrior, referenceChannel, fittedChannel,
    binaryDistribution, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)]

private theorem reference_class_injective : Function.Injective (binaryBiasClass referenceChannel) := by
  intro first second same
  have biases := congrArg Subtype.val same
  change (referenceChannel first).mass true = (referenceChannel second).mass true at biases
  cases first <;> cases second <;> norm_num [referenceChannel, binaryDistribution] at biases ⊢

theorem reference_two_bias_classes : (binaryBiases referenceChannel).card = 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_bool]
  exact (Fintype.card_congr (Equiv.ofBijective _ ⟨reference_class_injective,
    binary_bias_class_surjective referenceChannel⟩)).symm

private theorem mass_at_reference_true_class (prior : BinaryLaw) :
    (binaryBiasPrior referenceChannel prior).mass referenceTrueClass = prior.mass true := by
  rw [binary_bias_prior_mass]
  simp [referenceTrueClass, reference_class_injective.eq_iff]

theorem true_class_error_eq_quarter : trueClassError = 1 / 4 := by
  rw [trueClassError, mass_at_reference_true_class, mass_at_reference_true_class]
  norm_num [referencePrior, fittedPrior, binaryDistribution]

theorem true_class_selector_coefficient_sum : biasSelectorCoefficientSum Subtype.val referenceTrueClass = 1 := by
  let others := @Finset.erase ↥(binaryBiases referenceChannel) (Classical.decEq _) Finset.univ referenceTrueClass
  have othersEq : others = {binaryBiasClass referenceChannel false} := by
    ext bias
    obtain ⟨state, rfl⟩ := binary_bias_class_surjective referenceChannel bias
    cases state <;> simp [others, referenceTrueClass, reference_class_injective.eq_iff]
  let factorProduct : Polynomial ℝ := ∏ bias ∈ others, (X - C bias.val)
  have productEq : factorProduct = X := by
    have zero : (binaryBiasClass referenceChannel false).val = 0 := rfl
    simp [factorProduct, othersEq, zero]
  have selector : biasSelectorPolynomial Subtype.val referenceTrueClass = X := by
    change C (factorProduct.eval referenceTrueClass.val)⁻¹ * factorProduct = _
    have one : referenceTrueClass.val = 1 := rfl
    rw [productEq]
    simp [one]
  rw [biasSelectorCoefficientSum, selector, Fintype.card_coe, reference_two_bias_classes]
  norm_num [Finset.sum_range_succ, coeff_X]

theorem specialized_misfit_bound :
    trueClassError ≤ (wordMisfit + weightedCalibration) * biasSelectorCoefficientSum Subtype.val referenceTrueClass :=
  abs_reference_binary_bias_prior_mass_sub_le_fit_add_calibration referencePrior fittedPrior referenceChannel
    fittedChannel referenceTrueClass 1 (by rw [reference_two_bias_classes])

theorem misfit_stability_bound_is_attained :
    trueClassError = (wordMisfit + weightedCalibration) * biasSelectorCoefficientSum Subtype.val referenceTrueClass := by
  rw [true_class_error_eq_quarter, fit_tv_eq_one_sixteenth, weighted_calibration_eq_three_sixteenths,
    true_class_selector_coefficient_sum]
  norm_num

end GCT.Examples.BinaryWordMisfitStability
