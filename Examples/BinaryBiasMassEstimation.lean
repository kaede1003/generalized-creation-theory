import GCT.Causality.BinaryBiasMassEstimation
import Examples.BinaryPrefixMomentSampling

namespace GCT.Examples.BinaryBiasMassEstimation

open GCT.Causality GCT.Entropy Polynomial
open GCT.Examples.BinaryReturn (noisyChannel noisy_channel_separates)
open GCT.Examples.BinaryPrefixMomentSampling (equalPrior)
open scoped BigOperators

abbrev BiasClass := ↥(binaryBiases noisyChannel)

noncomputable def biasClass (state : Bool) : BiasClass := binaryBiasClass noisyChannel state

private theorem bias_class_injective : Function.Injective biasClass := by
  intro first second same
  have equal : (noisyChannel first).mass true = (noisyChannel second).mass true := congrArg Subtype.val same
  cases first <;> cases second
  · rfl
  · exact (noisy_channel_separates equal).elim
  · exact (noisy_channel_separates equal.symm).elim
  · rfl

theorem class_count : (binaryBiases noisyChannel).card = 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_bool]
  exact (Fintype.card_congr
    (Equiv.ofBijective biasClass ⟨bias_class_injective, binary_bias_class_surjective noisyChannel⟩)).symm

private theorem selector_eq (target : Bool) :
    biasSelectorPolynomial Subtype.val (biasClass target) =
      if target then C 2 * (X - C (1 / 4)) else C (-2) * (X - C (3 / 4)) := by
  let others := @Finset.erase BiasClass (Classical.decEq _) Finset.univ (biasClass target)
  have others_eq : others = {biasClass (!target)} := by
    ext bias
    obtain ⟨state, rfl⟩ := binary_bias_class_surjective noisyChannel bias
    change biasClass state ∈ others ↔ biasClass state ∈ {biasClass (!target)}
    cases state <;> cases target <;> simp [others, bias_class_injective.eq_iff]
  let product : Polynomial ℝ := ∏ bias ∈ others, (X - C bias.val)
  have product_eq : product = X - C (biasClass (!target)).val := by simp [product, others_eq]
  change C (product.eval (biasClass target).val)⁻¹ * product = _
  rw [product_eq]
  have low : (biasClass false).val = 1 / 4 := rfl
  have high : (biasClass true).val = 3 / 4 := rfl
  cases target <;> norm_num [eval_sub, low, high]

theorem selector_nonconstant_coefficient_sum (target : BiasClass) :
    biasSelectorNonconstantCoefficientSum Subtype.val target = 2 := by
  obtain ⟨state, rfl⟩ := binary_bias_class_surjective noisyChannel target
  change biasSelectorNonconstantCoefficientSum Subtype.val (biasClass state) = 2
  have onlyOne : (Finset.range 2).erase 0 = {1} := by decide
  rw [biasSelectorNonconstantCoefficientSum, Fintype.card_coe, class_count, onlyOne, Finset.sum_singleton, selector_eq]
  cases state <;> norm_num [coeff_C_mul, coeff_sub, coeff_X, coeff_C]

def allTrueBatch (reads count : ℕ) : Fin count → (Fin reads → Bool) := fun _ _ => true

theorem all_true_batch_mass (reads count : ℕ) :
    (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel reads)) count).mass
      (allTrueBatch reads count) = ((((1 / 4 : ℝ) ^ reads) + ((3 / 4 : ℝ) ^ reads)) / 2) ^ count := by
  let population := mixture equalPrior (binaryWordChannel noisyChannel reads)
  have wordMass : population.mass (fun _ => true) = (((1 / 4 : ℝ) ^ reads) + ((3 / 4 : ℝ) ^ reads)) / 2 := by
    change (mixture equalPrior (binaryWordChannel noisyChannel reads)).mass (fun _ => true) = _
    simp only [mixture, binary_word_channel_all_true, Fintype.sum_bool]
    change (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ reads + (1 - 1 / 2) * (1 / 4 : ℝ) ^ reads = _
    ring
  change (∏ _ : Fin count, population.mass (fun _ => true)) = _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, wordMass]

theorem all_true_batch_mass_positive (reads count : ℕ) :
    0 < (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel reads)) count).mass
      (allTrueBatch reads count) := by
  rw [all_true_batch_mass]
  positivity

private theorem all_true_frequency {reads k count : ℕ} (within : k ≤ reads) (positive : 0 < count) :
    binaryPrefixFrequency within (allTrueBatch reads count) = 1 := by
  have nonzero : (count : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  simp [binaryPrefixFrequency, sampleMean, binaryPrefixIndicator, allTrueBatch, nonzero]

private theorem estimate_on_all_true (reads count : ℕ) (anyRead : 1 ≤ reads) (positive : 0 < count)
    (target : BiasClass) :
    empiricalBinaryBiasMass noisyChannel (allTrueBatch reads count) target =
      (biasSelectorPolynomial Subtype.val target).eval 1 := by
  rw [empiricalBinaryBiasMass, momentMassEstimate,
    eval_eq_sum_range' (bias_selector_natDegree_lt_card (Subtype.val : BiasClass → ℝ) target)]
  apply Finset.sum_congr rfl
  intro degree inRange
  have below : degree < 2 := by simpa only [Finset.mem_range, Fintype.card_coe, class_count] using inRange
  have moment : empiricalBinaryPrefixMoment (allTrueBatch reads count) degree = 1 := by
    interval_cases degree
    · rfl
    · simpa only [empiricalBinaryPrefixMoment, dif_pos anyRead] using all_true_frequency anyRead positive
  rw [moment, one_pow]

theorem all_true_affine_class_estimates (reads count : ℕ) (anyRead : 1 ≤ reads) (positive : 0 < count) :
    empiricalBinaryBiasMass noisyChannel (allTrueBatch reads count) (biasClass false) = -1 / 2 ∧
      empiricalBinaryBiasMass noisyChannel (allTrueBatch reads count) (biasClass true) = 3 / 2 := by
  rw [estimate_on_all_true reads count anyRead positive, estimate_on_all_true reads count anyRead positive,
    selector_eq, selector_eq]
  norm_num [eval_mul, eval_sub]

theorem independent_estimates_within_quarter_probability_ge_three_quarters :
    (3 / 4 : ℝ) ≤ predicateProbability (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel 1)) 64)
      (fun sample => ∀ target,
        |empiricalBinaryBiasMass noisyChannel sample target - (binaryBiasPrior noisyChannel equalPrior).mass target| ≤ 1 / 4) := by
  have confidence := predicate_probability_all_binary_bias_masses_within_ge equalPrior noisyChannel
    (reads := 1) (by rw [class_count]) 64 (by decide) (1 / 8) (by norm_num)
  rw [class_count] at confidence
  have scalar : (1 : ℝ) - ((2 - 1 : ℕ) : ℝ) / (4 * ((64 : ℕ) : ℝ) * ((1 / 8 : ℝ) ^ 2)) = 3 / 4 := by norm_num
  have radius : (1 / 8 : ℝ) * 2 = 1 / 4 := by norm_num
  simpa only [scalar, selector_nonconstant_coefficient_sum, radius] using confidence

theorem zero_read_affine_class_estimates {count : ℕ} (sample : Fin count → (Fin 0 → Bool)) :
    empiricalBinaryBiasMass noisyChannel sample (biasClass false) = 3 / 2 ∧
      empiricalBinaryBiasMass noisyChannel sample (biasClass true) = -1 / 2 := by
  unfold empiricalBinaryBiasMass momentMassEstimate
  rw [Fintype.card_coe, class_count, selector_eq, selector_eq]
  norm_num [Finset.sum_range_succ, empiricalBinaryPrefixMoment, coeff_C_mul, coeff_sub, coeff_X, coeff_C]

theorem zero_read_quarter_radius_probability_zero (count : ℕ) :
    predicateProbability (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel 0)) count)
      (fun sample => ∀ target,
        |empiricalBinaryBiasMass noisyChannel sample target -
          (binaryBiasPrior noisyChannel equalPrior).mass target| ≤ 1 / 4) = 0 := by
  have actual : (binaryBiasPrior noisyChannel equalPrior).mass (biasClass true) = 1 / 2 := by
    have selected (state : Bool) : binaryBiasClass noisyChannel state = biasClass true ↔ state = true :=
      bias_class_injective.eq_iff
    rw [binary_bias_prior_mass]
    simp [selected, equalPrior, binaryDistribution]
  have fails (sample : Fin count → (Fin 0 → Bool)) : ¬ (∀ target,
      |empiricalBinaryBiasMass noisyChannel sample target - (binaryBiasPrior noisyChannel equalPrior).mass target| ≤
        1 / 4) := by
    intro good
    have atHigh := good (biasClass true)
    rw [(zero_read_affine_class_estimates sample).2, actual] at atHigh
    norm_num at atHigh
  rw [predicate_probability_eq_sum_ite]
  exact Finset.sum_eq_zero fun sample _ => if_neg (fails sample)

end GCT.Examples.BinaryBiasMassEstimation
