import GCT.Causality.BinaryWordTotalVariation
import Examples.BinaryBiasIdentificationBoundary
import Examples.BinaryMomentStabilityBoundary

namespace GCT.Examples.BinaryWordStabilityBoundary

open GCT.Causality GCT.Entropy
open GCT.Examples.BinaryWordReturn (State channel firstPrior secondPrior)
open GCT.Examples.BinaryBiasIdentificationBoundary (bias_priors_at_first_class two_reads_collide_on_distinct_bias_priors)
open GCT.Examples.BinaryMomentStabilityBoundary (arbitrarily_close_all_moments_with_mass_gap)

theorem collision_bias_atom_value : (binaryBiasClass channel (0 : State)).val = 1 / 8 := by
  change (channel (0 : State)).mass true = 1 / 8
  norm_num [channel, binaryDistribution, Fin.coe_ofNat_eq_mod]

theorem two_read_collision_has_zero_tv_and_bias_error :
    totalVariation (mixture firstPrior (binaryWordChannel channel 2))
        (mixture secondPrior (binaryWordChannel channel 2)) = 0 ∧
      |(binaryBiasPrior channel firstPrior).mass (binaryBiasClass channel 0) -
        (binaryBiasPrior channel secondPrior).mass (binaryBiasClass channel 0)| = 1 / 4 := by
  constructor
  · rw [two_reads_collide_on_distinct_bias_priors.1, total_variation_self]
  · rw [bias_priors_at_first_class.1, bias_priors_at_first_class.2]
    norm_num

theorem arbitrarily_close_one_read_tv_with_bias_mass_gap (ε : ℝ) (positive : 0 < ε) :
    ∃ nearChannel : Bool → BinaryLaw,
      Function.Injective (fun state => (nearChannel state).mass true) ∧
      totalVariation (mixture (pointDistribution false) (binaryWordChannel nearChannel 1))
        (mixture (pointDistribution true) (binaryWordChannel nearChannel 1)) ≤ ε ∧
      |(binaryBiasPrior nearChannel (pointDistribution false)).mass (binaryBiasClass nearChannel false) -
        (binaryBiasPrior nearChannel (pointDistribution true)).mass (binaryBiasClass nearChannel false)| = 1 := by
  obtain ⟨nearChannel, separates, gap, close⟩ := arbitrarily_close_all_moments_with_mass_gap ε positive
  refine ⟨nearChannel, separates, ?_, ?_⟩
  · rw [one_read_binary_total_variation_eq_abs_moment_sub]
    simpa only [pow_one] using close 1
  · have selectFalse (state : Bool) : binaryBiasClass nearChannel state = binaryBiasClass nearChannel false ↔
        state = false :=
      ⟨fun same => separates (congrArg Subtype.val same), fun same => congrArg (binaryBiasClass nearChannel) same⟩
    have classMass (prior : BinaryLaw) :
        (binaryBiasPrior nearChannel prior).mass (binaryBiasClass nearChannel false) = prior.mass false := by
      rw [binary_bias_prior_mass]
      simp [selectFalse]
    rw [classMass, classMass, gap]

end GCT.Examples.BinaryWordStabilityBoundary
