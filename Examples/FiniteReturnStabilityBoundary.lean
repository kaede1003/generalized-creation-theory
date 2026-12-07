import Examples.FiniteReturnBoundary
import VerifiedIdent.Entropy.TotalVariationOverlap

namespace VerifiedIdent.Examples.FiniteReturnStabilityBoundary

open VerifiedIdent.Causality VerifiedIdent.Entropy
open VerifiedIdent.Examples.FiniteReturnBoundary
  (channel channel_positive channel_injective middlePrior endpointPrior distinct_priors_same_return)

abbrev Prior := Distribution (Finset.univ : Finset (Fin 3))

theorem boundary_input_total_variation : totalVariation middlePrior endpointPrior = 1 := by
  rw [total_variation_eq_one_sub_sum_min_mass, Fin.sum_univ_three]
  norm_num [middlePrior, endpointPrior, pointDistribution, Fin.ext_iff, Fin.coe_ofNat_eq_mod, min_def]

theorem boundary_return_total_variation :
    totalVariation (mixture middlePrior channel) (mixture endpointPrior channel) = 0 := by
  rw [distinct_priors_same_return.2, total_variation_self]

theorem no_positive_total_variation_lower_bound :
    ¬ ∃ coefficient : ℝ, 0 < coefficient ∧ ∀ first second : Prior,
      coefficient * totalVariation first second ≤ totalVariation (mixture first channel) (mixture second channel) := by
  rintro ⟨coefficient, positive, bounds⟩
  have endpointBound := bounds middlePrior endpointPrior
  rw [boundary_input_total_variation, boundary_return_total_variation, mul_one] at endpointBound
  exact (not_le_of_gt positive) endpointBound

theorem no_finite_total_variation_inverse_bound :
    ¬ ∃ bound : ℝ, ∀ first second : Prior,
      totalVariation first second ≤ bound * totalVariation (mixture first channel) (mixture second channel) := by
  rintro ⟨bound, bounds⟩
  have endpointBound := bounds middlePrior endpointPrior
  rw [boundary_input_total_variation, boundary_return_total_variation, mul_zero] at endpointBound
  norm_num at endpointBound

theorem positive_distinct_rows_without_inverse_bound :
    (∀ state outcome, 0 < (channel state).mass outcome) ∧ Function.Injective channel ∧
      ¬ ∃ bound : ℝ, ∀ first second : Prior,
        totalVariation first second ≤ bound * totalVariation (mixture first channel) (mixture second channel) :=
  ⟨channel_positive, channel_injective, no_finite_total_variation_inverse_bound⟩

end VerifiedIdent.Examples.FiniteReturnStabilityBoundary
