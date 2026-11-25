import GCT.Causality.BinaryPrefixMomentSampling
import Examples.BinaryReturn

namespace GCT.Examples.BinaryPrefixMomentSampling

open GCT.Causality GCT.Entropy
open GCT.Examples.BinaryReturn (noisyChannel quarterLaw threeQuarterLaw)

noncomputable def equalPrior : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

theorem second_bias_moment_eq_five_sixteenths :
    expectation equalPrior (fun state => (noisyChannel state).mass true ^ 2) = 5 / 16 := by
  norm_num [expectation, Fintype.sum_bool, equalPrior, noisyChannel, quarterLaw, threeQuarterLaw, binaryDistribution]

private theorem whole_pair_within : (2 : ℕ) ≤ 2 := le_rfl

noncomputable def fourWordSamples := independentSamples (mixture equalPrior (binaryWordChannel noisyChannel 2)) 4

noncomputable def twoBitPrefixFrequency : (Fin 4 → (Fin 2 → Bool)) → ℝ := binaryPrefixFrequency whole_pair_within

theorem four_sample_prefix_frequency_mean : expectation fourWordSamples twoBitPrefixFrequency = 5 / 16 := by
  unfold fourWordSamples twoBitPrefixFrequency
  rw [expectation_binary_prefix_frequency_eq_moment equalPrior noisyChannel whole_pair_within 4 (by decide)]
  exact second_bias_moment_eq_five_sixteenths

theorem four_sample_prefix_frequency_centered_square :
    expectation fourWordSamples (fun sample => (twoBitPrefixFrequency sample - 5 / 16) ^ 2) = 55 / 1024 := by
  unfold fourWordSamples twoBitPrefixFrequency
  rw [← second_bias_moment_eq_five_sixteenths,
    expectation_binary_prefix_frequency_centered_square_eq equalPrior noisyChannel whole_pair_within 4 (by decide),
    second_bias_moment_eq_five_sixteenths]
  norm_num

end GCT.Examples.BinaryPrefixMomentSampling
