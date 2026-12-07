import Examples.BinaryWordIdentification
import VerifiedIdent.Causality.BinaryBiasClasses

namespace VerifiedIdent.Examples.BinaryBiasIdentificationBoundary

open VerifiedIdent.Causality VerifiedIdent.Entropy
open VerifiedIdent.Examples.BinaryWordReturn (Prior State agree_for_up_to_two_reads channel firstPrior secondPrior)
open VerifiedIdent.Examples.BinaryWordIdentification (channel_biases_injective)

private theorem mass_at_first_class (prior : Prior) :
    (binaryBiasPrior channel prior).mass (binaryBiasClass channel 0) = prior.mass 0 := by
  have select (state : State) : binaryBiasClass channel state = binaryBiasClass channel 0 ↔ state = 0 := by
    constructor
    · intro same
      exact channel_biases_injective (congrArg Subtype.val same)
    · rintro rfl
      rfl
  rw [binary_bias_prior_mass]
  simp [select]

theorem bias_priors_at_first_class :
    (binaryBiasPrior channel firstPrior).mass (binaryBiasClass channel 0) = 1 / 4 ∧
      (binaryBiasPrior channel secondPrior).mass (binaryBiasClass channel 0) = 0 := by
  rw [mass_at_first_class, mass_at_first_class]
  norm_num [firstPrior, secondPrior, Fin.coe_ofNat_eq_mod]

theorem two_reads_collide_on_distinct_bias_priors :
    mixture firstPrior (binaryWordChannel channel 2) = mixture secondPrior (binaryWordChannel channel 2) ∧
      binaryBiasPrior channel firstPrior ≠ binaryBiasPrior channel secondPrior := by
  refine ⟨agree_for_up_to_two_reads 2 (by decide), ?_⟩
  intro same
  have equalMass := congrArg (fun prior => prior.mass (binaryBiasClass channel 0)) same
  simp only [bias_priors_at_first_class.1, bias_priors_at_first_class.2] at equalMass
  norm_num at equalMass

end VerifiedIdent.Examples.BinaryBiasIdentificationBoundary
