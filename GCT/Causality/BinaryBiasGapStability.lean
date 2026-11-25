import GCT.Causality.BiasSeparation
import GCT.Causality.BinaryWordStability

namespace GCT.Causality

open GCT.Entropy

/-- With a positive gap between biases, the return-law stability factor has an
explicit bound in terms of that gap and the number of attained bias classes. -/
theorem abs_binary_bias_prior_mass_sub_le_word_total_variation_of_gap {High : Type u} [Fintype High]
    (first second : Distribution (Finset.univ : Finset High))
    (channel : High → BinaryLaw) (target : ↥(binaryBiases channel)) (reads : ℕ)
    (enough : (binaryBiases channel).card ≤ reads + 1) (gap : ℝ) (positive : 0 < gap)
    (separated : ∀ firstBias secondBias : ↥(binaryBiases channel),
      firstBias ≠ secondBias → gap ≤ |firstBias.val - secondBias.val|) :
    |(binaryBiasPrior channel first).mass target - (binaryBiasPrior channel second).mass target| ≤
      totalVariation (mixture first (binaryWordChannel channel reads))
        (mixture second (binaryWordChannel channel reads)) * (2 / gap) ^ ((binaryBiases channel).card - 1) := by
  have bounded (bias : ↥(binaryBiases channel)) : |bias.val| ≤ 1 := by
    obtain ⟨nonnegative, atMostOne⟩ := binary_bias_bounds channel bias
    rwa [abs_of_nonneg nonnegative]
  have coefficientBound := bias_selector_coefficient_sum_le_gap Subtype.val target gap positive bounded
    (fun other different => separated target other different.symm)
  rw [Fintype.card_coe] at coefficientBound
  exact (abs_binary_bias_prior_mass_sub_le_word_total_variation first second channel target reads enough).trans
    (mul_le_mul_of_nonneg_left coefficientBound (total_variation_nonnegative _ _))

end GCT.Causality
