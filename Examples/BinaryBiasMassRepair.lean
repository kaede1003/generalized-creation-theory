import GCT.Causality.BinaryBiasMassRepair
import Examples.BinaryBiasMassEstimation

namespace GCT.Examples.BinaryBiasMassRepair

open GCT.Causality GCT.Entropy
open GCT.Examples.BinaryReturn (noisyChannel quarterLaw quarter_returns_three_eighths)
open GCT.Examples.BinaryBiasMassEstimation
  (BiasClass biasClass bias_class_injective class_count selector_nonconstant_coefficient_sum
    all_true_affine_class_estimates zero_read_affine_class_estimates)
open GCT.Examples.BinaryPrefixMomentSampling (equalPrior)
open scoped BigOperators

private noncomputable def biasEquiv : Bool ≃ BiasClass :=
  Equiv.ofBijective biasClass ⟨bias_class_injective, binary_bias_class_surjective noisyChannel⟩

private abbrev Batch := Fin 1 → Fin 1 → Bool

private def oneWord (bit : Bool) : Batch := fun _ _ => bit

private noncomputable def batchEquiv : Bool ≃ Batch where
  toFun := oneWord
  invFun sample := sample 0 0
  left_inv _ := rfl
  right_inv sample := by
    funext draw index
    change sample 0 0 = sample draw index
    rw [Subsingleton.elim draw 0, Subsingleton.elim index 0]

noncomputable def oneWordSamples : Distribution (Finset.univ : Finset (Fin 1 → Fin 1 → Bool)) :=
  independentSamples (mixture quarterLaw (binaryWordChannel noisyChannel 1)) 1

private theorem one_word_samples_mass (bit : Bool) :
    oneWordSamples.mass (oneWord bit) = (mixture quarterLaw noisyChannel).mass bit := by
  change (∏ _ : Fin 1, (mixture quarterLaw (binaryWordChannel noisyChannel 1)).mass (fun _ => bit)) = _
  rw [Fin.prod_univ_one]
  change (∑ state, quarterLaw.mass state * ∏ _ : Fin 1, (noisyChannel state).mass bit) = _
  simp only [Fin.prod_univ_one]
  rfl

private theorem expectation_one_word_samples (score : Batch → ℝ) :
    expectation oneWordSamples score = 3 / 8 * score (oneWord true) + 5 / 8 * score (oneWord false) := by
  change (∑ sample, oneWordSamples.mass sample * score sample) = _
  rw [← Fintype.sum_equiv batchEquiv
    (fun bit => oneWordSamples.mass (oneWord bit) * score (oneWord bit)) _ (fun _ => rfl), Fintype.sum_bool]
  rw [one_word_samples_mass, one_word_samples_mass, binary_law_false_mass, quarter_returns_three_eighths]
  ring

private theorem raw_estimates_one_word_false :
    empiricalBinaryBiasMass noisyChannel (oneWord false) (biasClass false) = 3 / 2 ∧
      empiricalBinaryBiasMass noisyChannel (oneWord false) (biasClass true) = -1 / 2 := by
  let emptyWord : Fin 1 → Fin 0 → Bool := fun _ i => Fin.elim0 i
  have sameMoments : empiricalBinaryPrefixMoment (oneWord false) = empiricalBinaryPrefixMoment emptyWord := by
    funext degree
    cases degree with
    | zero => rfl
    | succ degree =>
      cases degree with
      | zero => simp [empiricalBinaryPrefixMoment, binaryPrefixFrequency, sampleMean, binaryPrefixIndicator, oneWord]
      | succ degree =>
        have outside : ¬ (degree + 1 + 1 ≤ 1) := by omega
        have outsideZero : ¬ (degree + 1 + 1 ≤ 0) := by omega
        simp only [empiricalBinaryPrefixMoment, dif_neg outside, dif_neg outsideZero]
  unfold empiricalBinaryBiasMass
  rw [sameMoments]
  exact zero_read_affine_class_estimates emptyWord

private theorem raw_estimates_one_word_true :
    empiricalBinaryBiasMass noisyChannel (oneWord true) (biasClass false) = -1 / 2 ∧
      empiricalBinaryBiasMass noisyChannel (oneWord true) (biasClass true) = 3 / 2 :=
  all_true_affine_class_estimates 1 1 (by decide) (by decide)

private theorem noisy_class_mass (state : Bool) :
    (binaryBiasPrior noisyChannel quarterLaw).mass (biasClass state) = quarterLaw.mass state := by
  have selected (candidate : Bool) : binaryBiasClass noisyChannel candidate = biasClass state ↔ candidate = state :=
    bias_class_injective.eq_iff
  rw [binary_bias_prior_mass, Fintype.sum_bool]
  cases state <;> simp [selected]

/-- Both raw affine class estimates are unbiased in the one-word noisy model. -/
theorem raw_class_estimates_unbiased (target : BiasClass) :
    expectation oneWordSamples (fun sample => empiricalBinaryBiasMass noisyChannel sample target) =
      (binaryBiasPrior noisyChannel quarterLaw).mass target := by
  obtain ⟨state, rfl⟩ := binary_bias_class_surjective noisyChannel target
  change expectation oneWordSamples (fun sample => empiricalBinaryBiasMass noisyChannel sample (biasClass state)) =
    (binaryBiasPrior noisyChannel quarterLaw).mass (biasClass state)
  rw [expectation_one_word_samples, noisy_class_mass]
  cases state
  · rw [raw_estimates_one_word_true.1, raw_estimates_one_word_false.1]
    norm_num [quarterLaw, binaryDistribution]
  · rw [raw_estimates_one_word_true.2, raw_estimates_one_word_false.2]
    norm_num [quarterLaw, binaryDistribution]

private theorem sum_bias_classes (quantity : BiasClass → ℝ) :
    (∑ bias, quantity bias) = quantity (biasClass true) + quantity (biasClass false) := by
  rw [← Fintype.sum_equiv biasEquiv (fun state => quantity (biasClass state)) _ (fun _ => rfl), Fintype.sum_bool]

private theorem repaired_high_mass (bit : Bool) :
    (repairedBinaryBiasPrior noisyChannel (oneWord bit)).mass (biasClass true) = if bit then 1 else 0 := by
  change max (empiricalBinaryBiasMass noisyChannel (oneWord bit) (biasClass true)) 0 /
    clippedWeightTotal Finset.univ (empiricalBinaryBiasMass noisyChannel (oneWord bit)) = _
  rw [clippedWeightTotal, sum_bias_classes]
  cases bit
  · rw [raw_estimates_one_word_false.1, raw_estimates_one_word_false.2]
    norm_num [max_def]
  · rw [raw_estimates_one_word_true.1, raw_estimates_one_word_true.2]
    norm_num [max_def]

/-- Clipping and renormalizing shifts the high-class estimate upward by one eighth in expectation. -/
theorem repaired_high_class_estimate_bias :
    expectation oneWordSamples (fun sample => (repairedBinaryBiasPrior noisyChannel sample).mass (biasClass true)) =
      (binaryBiasPrior noisyChannel quarterLaw).mass (biasClass true) + 1 / 8 := by
  rw [expectation_one_word_samples, repaired_high_mass, repaired_high_mass, noisy_class_mass]
  norm_num [quarterLaw, binaryDistribution]

theorem repaired_total_variation_within_quarter_over_clipped_total :
    (3 / 4 : ℝ) ≤ predicateProbability (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel 1)) 64)
      (fun sample => totalVariation (repairedBinaryBiasPrior noisyChannel sample) (binaryBiasPrior noisyChannel equalPrior) ≤
        (1 / 4) / clippedWeightTotal Finset.univ (empiricalBinaryBiasMass noisyChannel sample)) := by
  have confidence := predicate_probability_binary_bias_repaired_total_variation_ge equalPrior noisyChannel
    (reads := 1) (by rw [class_count]) 64 (by decide) (1 / 8) (by norm_num)
  rw [class_count] at confidence
  have scalar : (1 : ℝ) - ((2 - 1 : ℕ) : ℝ) / (4 * ((64 : ℕ) : ℝ) * ((1 / 8 : ℝ) ^ 2)) = 3 / 4 := by norm_num
  have radius (clippedTotal : ℝ) : (1 / 8 : ℝ) * (2 + 2) / (2 * clippedTotal) = (1 / 4) / clippedTotal := by
    rw [← div_div]
    norm_num
  simpa only [scalar, sum_bias_classes, selector_nonconstant_coefficient_sum, radius] using confidence

end GCT.Examples.BinaryBiasMassRepair
