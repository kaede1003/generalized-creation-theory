import Examples.ReturnExpectation
import GCT.Causality.BinaryWordReturn
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.BinaryWordIdentificationBoundary

open GCT.Causality GCT.Entropy
open GCT.Examples.ReturnExpectation (Prior mergedChannel merged_channel_first_rows_equal)

theorem merged_channel_third_bias_distinct : (mergedChannel 0).mass true ≠ (mergedChannel 2).mass true := by
  change (1 / 4 : ℝ) ≠ 3 / 4
  norm_num

theorem merged_point_priors_distinct : pointDistribution (0 : Fin 3) ≠ pointDistribution (1 : Fin 3) := by
  intro same
  have atZero := congrArg (fun prior : Prior => prior.mass 0) same
  have firstDiffers : (0 : Fin 3) ≠ 1 := by decide
  simp [firstDiffers] at atZero

theorem merged_point_priors_same_word_returns (reads : ℕ) :
    mixture (pointDistribution (0 : Fin 3)) (binaryWordChannel mergedChannel reads) =
      mixture (pointDistribution (1 : Fin 3)) (binaryWordChannel mergedChannel reads) := by
  apply (binary_word_return_eq_iff_moments _ _ mergedChannel reads).mpr
  intro degree _
  simp [expectation, pointDistribution, ite_mul, merged_channel_first_rows_equal]

theorem merged_word_return_not_injective (reads : ℕ) :
    ¬ Function.Injective (fun prior : Prior => mixture prior (binaryWordChannel mergedChannel reads)) := by
  intro identifies
  exact merged_point_priors_distinct (identifies (merged_point_priors_same_word_returns reads))

end GCT.Examples.BinaryWordIdentificationBoundary
