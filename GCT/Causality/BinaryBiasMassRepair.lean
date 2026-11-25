import GCT.Causality.BinaryBiasMassEstimation
import GCT.Entropy.ClipNormalize
import GCT.Entropy.TotalVariation

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

variable {High : Type u} [Fintype High] [Nonempty High]

/-- Clip negative empirical bias masses and normalize the remaining weights. -/
noncomputable def repairedBinaryBiasPrior (channel : High → BinaryLaw) {reads count : ℕ}
    (sample : Fin count → (Fin reads → Bool)) : Distribution (Finset.univ : Finset ↥(binaryBiases channel)) :=
  clipNormalize Finset.univ (empiricalBinaryBiasMass channel sample)
    (zero_lt_one.trans_le (one_le_clipped_weight_total Finset.univ _ (sum_empirical_binary_bias_mass channel sample)))

/-- The simultaneous prefix-moment event controls the repaired law in total variation. -/
theorem predicate_probability_binary_bias_repaired_total_variation_ge
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads : ℕ} (enough : (binaryBiases channel).card - 1 ≤ reads) (count : ℕ) (positive : 0 < count)
    (tolerance : ℝ) (tolerancePositive : 0 < tolerance) :
    1 - (((binaryBiases channel).card - 1 : ℕ) : ℝ) / (4 * (count : ℝ) * tolerance ^ 2) ≤
      predicateProbability (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
        (fun sample => totalVariation (repairedBinaryBiasPrior channel sample) (binaryBiasPrior channel prior) ≤
          tolerance * (∑ target : ↥(binaryBiases channel), biasSelectorNonconstantCoefficientSum Subtype.val target) /
            (2 * clippedWeightTotal Finset.univ (empiricalBinaryBiasMass channel sample))) := by
  refine (predicate_probability_all_binary_bias_masses_within_ge prior channel enough count positive tolerance
    tolerancePositive).trans (predicate_probability_mono _ _ _ ?_)
  intro sample good
  let weights := empiricalBinaryBiasMass channel sample
  let truth := binaryBiasPrior channel prior
  let clippedTotal := clippedWeightTotal Finset.univ weights
  have unitTotal : (∑ target, weights target) = 1 := sum_empirical_binary_bias_mass channel sample
  have positiveTotal : 0 < clippedTotal :=
    zero_lt_one.trans_le (one_le_clipped_weight_total Finset.univ weights unitTotal)
  have summed : (∑ target, |weights target - truth.mass target|) ≤
      tolerance * (∑ target : ↥(binaryBiases channel), biasSelectorNonconstantCoefficientSum Subtype.val target) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun target _ => good target)
  have repairedBound := (sum_abs_clip_normalize_sub_le_div weights positiveTotal unitTotal truth).trans
    (div_le_div_of_nonneg_right summed positiveTotal.le)
  change totalVariation (clipNormalize Finset.univ weights positiveTotal) truth ≤ _ / (2 * clippedTotal)
  rw [totalVariation, mul_comm (2 : ℝ) clippedTotal, ← div_div]
  exact div_le_div_of_nonneg_right repairedBound (by norm_num)

end GCT.Causality
