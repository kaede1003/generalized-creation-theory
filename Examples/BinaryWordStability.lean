import GCT.Causality.BinaryWordStability
import Examples.BinaryMomentStability

namespace GCT.Examples.BinaryWordStability

open GCT.Branching GCT.Causality GCT.Entropy Polynomial
open GCT.Examples.BinaryMomentStability (firstPrior first_moment_error halfBias secondPrior)
open scoped BigOperators

noncomputable def channel (state : Bool) : BinaryLaw :=
  binaryDistribution (halfBias state) (by cases state <;> norm_num [halfBias])
    (by cases state <;> norm_num [halfBias])

noncomputable def targetClass := binaryBiasClass channel true

noncomputable def wordTotalVariation :=
  totalVariation (mixture firstPrior (binaryWordChannel channel 1)) (mixture secondPrior (binaryWordChannel channel 1))

private theorem class_injective : Function.Injective (binaryBiasClass channel) := by
  intro first second same
  have values := congrArg Subtype.val same
  change halfBias first = halfBias second at values
  cases first <;> cases second <;> norm_num [halfBias] at values ⊢

theorem two_bias_classes : (binaryBiases channel).card = 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_bool]
  exact (Fintype.card_congr (Equiv.ofBijective _ ⟨class_injective, binary_bias_class_surjective channel⟩)).symm

theorem first_moment_bound_is_attained :
    |expectation firstPrior (fun state => (channel state).mass true) -
      expectation secondPrior (fun state => (channel state).mass true)| = wordTotalVariation :=
  (one_read_binary_total_variation_eq_abs_moment_sub firstPrior secondPrior channel).symm

theorem word_total_variation_eq_half : wordTotalVariation = 1 / 2 := by
  rw [← first_moment_bound_is_attained]
  exact first_moment_error

theorem class_selector_coefficient_sum : biasSelectorCoefficientSum Subtype.val targetClass = 2 := by
  let others := @Finset.erase ↥(binaryBiases channel) (Classical.decEq _) Finset.univ targetClass
  have others_eq : others = {binaryBiasClass channel false} := by
    ext bias
    obtain ⟨state, rfl⟩ := binary_bias_class_surjective channel bias
    cases state <;> simp [others, targetClass, class_injective.eq_iff]
  let factorProduct : Polynomial ℝ := ∏ bias ∈ others, (X - C bias.val)
  have product_eq : factorProduct = X := by
    have zero : (binaryBiasClass channel false).val = 0 := rfl
    simp [factorProduct, others_eq, zero]
  have selector : biasSelectorPolynomial Subtype.val targetClass = C 2 * X := by
    change C (factorProduct.eval targetClass.val)⁻¹ * factorProduct = _
    have half : targetClass.val = 1 / 2 := rfl
    rw [product_eq]
    norm_num [half]
  rw [biasSelectorCoefficientSum, selector, Fintype.card_coe, two_bias_classes]
  norm_num [Finset.sum_range_succ, coeff_C_mul, coeff_X]

theorem class_stability_bound :
    |(binaryBiasPrior channel firstPrior).mass targetClass - (binaryBiasPrior channel secondPrior).mass targetClass| ≤
      wordTotalVariation * biasSelectorCoefficientSum Subtype.val targetClass :=
  abs_binary_bias_prior_mass_sub_le_word_total_variation firstPrior secondPrior channel targetClass 1
    (by rw [two_bias_classes])

theorem class_error_bound_is_attained :
    |(binaryBiasPrior channel firstPrior).mass targetClass - (binaryBiasPrior channel secondPrior).mass targetClass| =
      wordTotalVariation * biasSelectorCoefficientSum Subtype.val targetClass := by
  have classMass (state : Bool) :
      (binaryBiasPrior channel (pointDistribution state)).mass targetClass = if state = true then 1 else 0 := by
    change readingProbability (pointDistribution state) (binaryBiasClass channel) targetClass = _
    simp [point_distribution_reading_probability, targetClass, class_injective.eq_iff]
  rw [word_total_variation_eq_half, class_selector_coefficient_sum]
  norm_num [firstPrior, secondPrior, classMass]

end GCT.Examples.BinaryWordStability
