import Examples.ObservationChannelContraction

namespace GCT.Examples.FiniteReturnStability

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ObservationBayesRiskChannelBoundary (symmetricFlip)
open GCT.Examples.ObservationChannelContraction (symmetric_flip_contraction_coefficient)

theorem symmetric_flip_strict_contraction (epsilon : ℝ) (positive : 0 < epsilon)
    (belowHalf : epsilon < 1 / 2) :
    let coefficient := channelContractionCoefficient (symmetricFlip epsilon positive belowHalf.le)
      (Finset.univ_nonempty : (Finset.univ : Finset Bool).Nonempty)
    coefficient = 1 - 2 * epsilon ∧ 0 < coefficient ∧ coefficient < 1 := by
  dsimp only
  rw [symmetric_flip_contraction_coefficient]
  exact ⟨rfl, by linarith, by linarith⟩

/-- The symmetric flip multiplies all binary prior distances by its contraction coefficient. -/
theorem symmetric_flip_exact_return_distance (epsilon : ℝ) (positive : 0 < epsilon)
    (belowHalf : epsilon < 1 / 2) (first second : BinaryLaw) :
    let channel := symmetricFlip epsilon positive belowHalf.le
    totalVariation (mixture first channel) (mixture second channel) =
      (1 - 2 * epsilon) * totalVariation first second := by
  dsimp only
  rw [binary_law_total_variation_eq_abs_true_mass_sub, binary_law_total_variation_eq_abs_true_mass_sub,
    binary_return_distance]
  have biasGap : (symmetricFlip epsilon positive belowHalf.le true).mass true -
      (symmetricFlip epsilon positive belowHalf.le false).mass true = 1 - 2 * epsilon := by
    change (1 - epsilon) - epsilon = _
    ring
  rw [biasGap, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * epsilon)]

theorem symmetric_flip_inverse_stability_exact (epsilon : ℝ) (positive : 0 < epsilon)
    (belowHalf : epsilon < 1 / 2) (first second : BinaryLaw) :
    let channel := symmetricFlip epsilon positive belowHalf.le
    totalVariation first second =
      (1 / (1 - 2 * epsilon)) * totalVariation (mixture first channel) (mixture second channel) := by
  dsimp only
  rw [symmetric_flip_exact_return_distance epsilon positive belowHalf first second]
  have nonzero : 1 - 2 * epsilon ≠ 0 := by linarith
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]

theorem quarter_flip_coefficient_and_inverse_factor (first second : BinaryLaw) :
    let channel := symmetricFlip (1 / 4) (by norm_num) (by norm_num)
    channelContractionCoefficient channel (Finset.univ_nonempty : (Finset.univ : Finset Bool).Nonempty) = 1 / 2 ∧
      totalVariation first second = 2 * totalVariation (mixture first channel) (mixture second channel) := by
  dsimp only
  constructor
  · have coefficient := (symmetric_flip_strict_contraction (1 / 4) (by norm_num) (by norm_num)).1
    have scalar : (1 : ℝ) - 2 * (1 / 4) = 1 / 2 := by norm_num
    simpa only [scalar] using coefficient
  · have inverse := symmetric_flip_inverse_stability_exact (1 / 4) (by norm_num) (by norm_num) first second
    have scalar : 1 / ((1 : ℝ) - 2 * (1 / 4)) = 2 := by norm_num
    simpa only [scalar] using inverse

end GCT.Examples.FiniteReturnStability
