import GCT.Causality.BinaryPrefixMomentConfidence
import Examples.BinaryPrefixMomentSampling

namespace GCT.Examples.BinaryPrefixMomentConfidence

open GCT.Causality GCT.Entropy
open GCT.Examples.BinaryPrefixMomentSampling (equalPrior)
open GCT.Examples.BinaryReturn (noisyChannel)

theorem two_prefixes_within_quarter_probability_ge_seven_eighths :
    7 / 8 ≤ predicateProbability (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel 2)) 64)
      (allBinaryPrefixMomentsWithin equalPrior noisyChannel 2 (show (2 : ℕ) ≤ 2 by decide) (1 / 4)) := by
  have confidence := predicate_probability_all_binary_prefix_moments_within_ge equalPrior noisyChannel 2
    (show (2 : ℕ) ≤ 2 by decide) 64 (by decide) (1 / 4) (by norm_num)
  have arithmetic : (1 : ℝ) - ((2 : ℕ) : ℝ) / (4 * ((64 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ 2)) = 7 / 8 := by norm_num
  rwa [arithmetic] at confidence

theorem no_prefix_constraints_probability_one (count : ℕ) (tolerance : ℝ) :
    predicateProbability (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel 2)) count)
      (allBinaryPrefixMomentsWithin equalPrior noisyChannel 0 (show (0 : ℕ) ≤ 2 by decide) tolerance) = 1 := by
  have vacuous (sample : Fin count → (Fin 2 → Bool)) :
      allBinaryPrefixMomentsWithin equalPrior noisyChannel 0 (show (0 : ℕ) ≤ 2 by decide) tolerance sample := by
    intro index
    exact Fin.elim0 index
  simp [predicateProbability, vacuous,
    (independentSamples (mixture equalPrior (binaryWordChannel noisyChannel 2)) count).normalized]

end GCT.Examples.BinaryPrefixMomentConfidence
