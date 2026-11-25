import GCT.Entropy.TotalVariationOverlap
import Examples.BinaryBiasGapStabilityBoundary

namespace GCT.Examples.BinaryWordCalibrationBoundary

open GCT.Causality GCT.Entropy
open GCT.Examples.BinaryBiasGapStabilityBoundary (gapChannel)

noncomputable def channel := gapChannel 1 (by norm_num) (by norm_num)

noncomputable def firstPrior := pointDistribution false

noncomputable def secondPrior := pointDistribution true

theorem bias_errors_zero (state : Bool) : |(channel state).mass true - (channel state).mass true| = 0 := by
  simp

theorem priors_distinct : firstPrior ≠ secondPrior := by
  intro same
  have equalMass := congrArg (fun prior : BinaryLaw => prior.mass true) same
  norm_num [firstPrior, secondPrior] at equalMass

theorem word_total_variation_eq_one (reads : ℕ) (positive : 0 < reads) :
    totalVariation (mixture firstPrior (binaryWordChannel channel reads))
      (mixture secondPrior (binaryWordChannel channel reads)) = 1 := by
  let first := mixture firstPrior (binaryWordChannel channel reads)
  let second := mixture secondPrior (binaryWordChannel channel reads)
  change totalVariation first second = 1
  apply le_antisymm
  · rw [total_variation_eq_one_sub_sum_min_mass]
    exact sub_le_self _ (Finset.sum_nonneg fun word included =>
      le_min (first.nonnegative word included) (second.nonnegative word included))
  · have firstBit := abs_binary_word_moment_sub_le_total_variation firstPrior secondPrior channel
      (reads := reads) (k := 1) (Nat.succ_le_of_lt positive)
    simpa [firstPrior, secondPrior, channel, gapChannel, expectation, Fintype.sum_bool, binaryDistribution] using firstBit

end GCT.Examples.BinaryWordCalibrationBoundary
