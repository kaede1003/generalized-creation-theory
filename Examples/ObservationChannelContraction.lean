import GCT.Branching.ObservationChannelContraction
import Examples.ObservationBayesRiskChannelBoundary
import GCT.Entropy.TotalVariationTriangle

namespace GCT.Examples.ObservationChannelContraction

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ObservationBayesRiskChannelBoundary (symmetricFlip)

theorem symmetric_flip_opposite_row_total_variation (epsilon : ℝ) (positive : 0 < epsilon)
    (atMostHalf : epsilon ≤ 1 / 2) :
    totalVariation (symmetricFlip epsilon positive atMostHalf false)
      (symmetricFlip epsilon positive atMostHalf true) = 1 - 2 * epsilon := by
  rw [binary_law_total_variation_eq_abs_true_mass_sub]
  change |epsilon - (1 - epsilon)| = _
  rw [abs_of_nonpos (by linarith : epsilon - (1 - epsilon) ≤ 0)]
  ring

private theorem symmetric_flip_row_distance_le (epsilon : ℝ) (positive : 0 < epsilon)
    (atMostHalf : epsilon ≤ 1 / 2) (first second : Bool) :
    totalVariation (symmetricFlip epsilon positive atMostHalf first)
      (symmetricFlip epsilon positive atMostHalf second) ≤ 1 - 2 * epsilon := by
  cases first <;> cases second
  · rw [total_variation_self]
    linarith
  · exact (symmetric_flip_opposite_row_total_variation epsilon positive atMostHalf).le
  · rw [total_variation_comm]
    exact (symmetric_flip_opposite_row_total_variation epsilon positive atMostHalf).le
  · rw [total_variation_self]
    linarith

private theorem mixture_at_point_bit (channel : Bool → BinaryLaw) (bit : Bool) :
    mixture (pointDistribution bit) channel = channel bit := by
  apply distribution_eq_of_mass
  funext output
  cases bit <;> simp [mixture, Fintype.sum_bool]

theorem opposite_point_input_total_variation :
    totalVariation (pointDistribution false) (pointDistribution true) = 1 := by
  rw [binary_law_total_variation_eq_abs_true_mass_sub]
  norm_num [point_distribution_mass_of_ne false true (by decide)]

theorem symmetric_flip_contraction_coefficient (epsilon : ℝ) (positive : 0 < epsilon)
    (atMostHalf : epsilon ≤ 1 / 2) :
    channelContractionCoefficient (symmetricFlip epsilon positive atMostHalf)
      (Finset.univ_nonempty : (Finset.univ : Finset Bool).Nonempty) = 1 - 2 * epsilon := by
  let channel := symmetricFlip epsilon positive atMostHalf
  have nonempty : (Finset.univ : Finset Bool).Nonempty := Finset.univ_nonempty
  change channelContractionCoefficient channel nonempty = _
  apply le_antisymm
  · apply (channel_contraction_coefficient_le_iff channel nonempty _).mpr
    intro first _ second _
    exact symmetric_flip_row_distance_le epsilon positive atMostHalf first second
  · rw [← symmetric_flip_opposite_row_total_variation epsilon positive atMostHalf]
    exact row_total_variation_le_channel_contraction_coefficient channel nonempty
      (Finset.mem_univ false) (Finset.mem_univ true)

/-- Opposite point inputs attain the coefficient, including the fully randomizing case. -/
theorem symmetric_flip_point_inputs_attain_coefficient (epsilon : ℝ) (positive : 0 < epsilon)
    (atMostHalf : epsilon ≤ 1 / 2) :
    let channel := symmetricFlip epsilon positive atMostHalf
    let first := pointDistribution false
    let second := pointDistribution true
    totalVariation (mixture first channel) (mixture second channel) =
      channelContractionCoefficient channel (Finset.univ_nonempty : (Finset.univ : Finset Bool).Nonempty) *
        totalVariation first second := by
  dsimp only
  rw [mixture_at_point_bit, mixture_at_point_bit, symmetric_flip_opposite_row_total_variation,
    symmetric_flip_contraction_coefficient, opposite_point_input_total_variation, mul_one]

end GCT.Examples.ObservationChannelContraction
