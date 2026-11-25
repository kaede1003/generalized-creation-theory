import GCT.Causality.RepeatedBinaryReturn
import Examples.FiniteReturnBoundary

namespace GCT.Examples.RepeatedBinaryReturn

open GCT.Causality GCT.Entropy
open GCT.Examples.FiniteReturnBoundary
  (channel channel_injective distinct_priors_same_return endpointPrior middlePrior)

theorem paired_return_identifies_prior :
    Function.Injective (fun prior : Distribution (Finset.univ : Finset (Fin 3)) =>
      mixture prior (pairedBinaryChannel channel)) := by
  apply (paired_binary_return_injective_iff channel).mpr
  intro first second sameTrueMass
  exact channel_injective ((binary_law_eq_iff_true_mass (channel first) (channel second)).mpr sameTrueMass)

theorem equal_single_returns_have_different_paired_atoms :
    mixture middlePrior channel = mixture endpointPrior channel ∧
      (mixture middlePrior (pairedBinaryChannel channel)).mass (true, true) = 1 / 4 ∧
      (mixture endpointPrior (pairedBinaryChannel channel)).mass (true, true) = 5 / 16 := by
  refine ⟨distinct_priors_same_return.2, ?_, ?_⟩
  · rw [paired_binary_return_both_true]
    norm_num [expectation, middlePrior, channel, binaryDistribution, pointDistribution, Fin.sum_univ_three,
      Fin.coe_ofNat_eq_mod]
  · rw [paired_binary_return_both_true]
    norm_num [expectation, endpointPrior, channel, binaryDistribution, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

end GCT.Examples.RepeatedBinaryReturn
