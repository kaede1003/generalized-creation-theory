import VerifiedIdent.Causality.BinaryReturn
import VerifiedIdent.Causality.FiniteReturn
import VerifiedIdent.Causality.ProbabilisticFeedback

namespace VerifiedIdent.Examples.FiniteReturnBoundary

open VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

private theorem state_value_le_two (state : Fin 3) : (state.val : ℝ) ≤ 2 := by
  exact_mod_cast (show state.val ≤ 2 by omega)

noncomputable def channel (state : Fin 3) : BinaryLaw :=
  binaryDistribution ((state.val + 1 : ℝ) / 4) (by positivity) (by
    have bounded := state_value_le_two state
    linarith)

theorem channel_positive (state : Fin 3) (outcome : Bool) : 0 < (channel state).mass outcome := by
  have bounded := state_value_le_two state
  have nonnegative : 0 ≤ (state.val : ℝ) := by positivity
  cases outcome
  · change 0 < 1 - (state.val + 1 : ℝ) / 4
    linarith
  · change 0 < (state.val + 1 : ℝ) / 4
    linarith

theorem channel_injective : Function.Injective channel := by
  intro first second same
  have equal := (binary_law_eq_iff_true_mass _ _).mp same
  change (first.val + 1 : ℝ) / 4 = (second.val + 1 : ℝ) / 4 at equal
  have sameValue : (first.val : ℝ) = second.val := by linarith
  exact Fin.ext (by exact_mod_cast sameValue)

noncomputable def middlePrior : Distribution (Finset.univ : Finset (Fin 3)) := pointDistribution 1

noncomputable def endpointPrior : Distribution (Finset.univ : Finset (Fin 3)) where
  mass state := if state.val = 1 then 0 else 1 / 2
  nonnegative _ _ := by split <;> norm_num
  normalized := by norm_num [Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

theorem priors_differ : middlePrior ≠ endpointPrior := by
  intro same
  have middleMass : middlePrior.mass 1 = 1 := point_distribution_mass_self 1
  have endpointMass : endpointPrior.mass 1 = 0 := rfl
  rw [same, endpointMass] at middleMass
  norm_num at middleMass

theorem return_probabilities_are_half :
    (mixture middlePrior channel).mass true = 1 / 2 ∧
    (mixture endpointPrior channel).mass true = 1 / 2 := by
  norm_num [mixture, middlePrior, endpointPrior, channel, binaryDistribution, pointDistribution,
    Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

theorem distinct_priors_same_return :
    middlePrior ≠ endpointPrior ∧ mixture middlePrior channel = mixture endpointPrior channel := by
  refine ⟨priors_differ, ?_⟩
  rw [binary_law_eq_iff_true_mass]
  exact return_probabilities_are_half.1.trans return_probabilities_are_half.2.symm

noncomputable def signedVariation (state : Fin 3) : ℝ := if state.val = 1 then -2 else 1

theorem signed_variation_nonzero : signedVariation 0 = 1 := rfl

theorem signed_variation_sum_zero : (∑ state, signedVariation state) = 0 := by
  norm_num [signedVariation, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

theorem signed_variation_annihilated (outcome : Bool) :
    finiteChannelEffect channel signedVariation outcome = 0 := by
  cases outcome <;>
    norm_num [finiteChannelEffect, signedVariation, channel, binaryDistribution, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

end VerifiedIdent.Examples.FiniteReturnBoundary
