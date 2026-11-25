import GCT.Causality.BinaryBiasClasses
import GCT.Causality.BinaryWordTotalVariation
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.BinaryBiasGapStabilityBoundary

open GCT.Branching GCT.Causality GCT.Entropy

noncomputable def gapChannel (gap : ℝ) (positive : 0 < gap) (atMostOne : gap ≤ 1) : Bool → BinaryLaw
  | false => binaryDistribution 0 le_rfl (by norm_num)
  | true => binaryDistribution gap positive.le atMostOne

theorem gap_channel_bias_values (gap : ℝ) (positive : 0 < gap) (atMostOne : gap ≤ 1) :
    (gapChannel gap positive atMostOne false).mass true = 0 ∧
      (gapChannel gap positive atMostOne true).mass true = gap :=
  ⟨rfl, rfl⟩

private theorem expectation_at_point (state : Bool) (quantity : Bool → ℝ) :
    expectation (pointDistribution state) quantity = quantity state := by
  unfold expectation
  rw [Finset.sum_eq_single_of_mem state (Finset.mem_univ state)]
  · simp
  · intro other _ different
    simp [point_distribution_mass_of_ne state other different]

theorem one_read_tv_eq_gap (gap : ℝ) (positive : 0 < gap) (atMostOne : gap ≤ 1) :
    let channel := gapChannel gap positive atMostOne
    totalVariation (mixture (pointDistribution false) (binaryWordChannel channel 1))
      (mixture (pointDistribution true) (binaryWordChannel channel 1)) = gap := by
  dsimp only
  rw [one_read_binary_total_variation_eq_abs_moment_sub, expectation_at_point, expectation_at_point]
  change |0 - gap| = gap
  rw [zero_sub, abs_neg, abs_of_pos positive]

theorem gap_bias_class_mass_gap (gap : ℝ) (positive : 0 < gap) (atMostOne : gap ≤ 1) :
    let channel := gapChannel gap positive atMostOne
    |(binaryBiasPrior channel (pointDistribution false)).mass (binaryBiasClass channel false) -
      (binaryBiasPrior channel (pointDistribution true)).mass (binaryBiasClass channel false)| = 1 := by
  classical
  let channel := gapChannel gap positive atMostOne
  have distinct : binaryBiasClass channel true ≠ binaryBiasClass channel false := by
    intro same
    have equal := congrArg Subtype.val same
    change gap = 0 at equal
    exact (ne_of_gt positive) equal
  change |readingProbability (pointDistribution false) (binaryBiasClass channel) (binaryBiasClass channel false) -
    readingProbability (pointDistribution true) (binaryBiasClass channel) (binaryBiasClass channel false)| = 1
  rw [point_distribution_reading_probability, point_distribution_reading_probability]
  norm_num [distinct]

theorem reciprocal_gap_is_necessary (gap constant : ℝ) (positive : 0 < gap) (atMostOne : gap ≤ 1) :
    let channel := gapChannel gap positive atMostOne
    |(binaryBiasPrior channel (pointDistribution false)).mass (binaryBiasClass channel false) -
      (binaryBiasPrior channel (pointDistribution true)).mass (binaryBiasClass channel false)| ≤
        constant * totalVariation (mixture (pointDistribution false) (binaryWordChannel channel 1))
          (mixture (pointDistribution true) (binaryWordChannel channel 1)) →
      1 / gap ≤ constant := by
  dsimp only
  intro estimate
  rw [gap_bias_class_mass_gap gap positive atMostOne, one_read_tv_eq_gap gap positive atMostOne] at estimate
  exact (div_le_iff₀ positive).mpr estimate

end GCT.Examples.BinaryBiasGapStabilityBoundary
