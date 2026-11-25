import GCT.Causality.ProbabilisticFeedback
import GCT.Entropy.ClipNormalize

namespace GCT.Examples.ClipNormalize

open GCT.Causality GCT.Entropy
open scoped BigOperators

noncomputable def sharpWeights (delta : ℝ) (outcome : Bool) : ℝ :=
  if outcome then -delta else 1 + delta

theorem sharp_weights_sum (delta : ℝ) : (∑ outcome, sharpWeights delta outcome) = 1 := by
  simp only [Fintype.sum_bool, sharpWeights, Bool.false_eq_true, if_true, if_false]
  ring

theorem sharp_clipped_total (delta : ℝ) (positive : 0 < delta) :
    clippedWeightTotal Finset.univ (sharpWeights delta) = 1 + delta := by
  have positiveWeight : 0 ≤ 1 + delta := by linarith
  simp [clippedWeightTotal, Fintype.sum_bool, sharpWeights, neg_nonpos.mpr positive.le, positiveWeight]

theorem sharp_total_positive (delta : ℝ) (positive : 0 < delta) :
    0 < clippedWeightTotal Finset.univ (sharpWeights delta) := by
  rw [sharp_clipped_total delta positive]
  linarith

private theorem sharp_raw_error (delta : ℝ) (positive : 0 < delta) :
    (∑ outcome, |sharpWeights delta outcome - (pointDistribution true).mass outcome|) = 2 + 2 * delta := by
  rw [Fintype.sum_bool, point_distribution_mass_self, point_distribution_mass_of_ne true false (by decide)]
  change |-delta - 1| + |1 + delta - 0| = 2 + 2 * delta
  rw [abs_of_nonpos (by linarith : -delta - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 1 + delta - 0)]
  ring

private theorem sharp_repaired_error (delta : ℝ) (positive : 0 < delta) :
    (∑ outcome, |(clipNormalize Finset.univ (sharpWeights delta) (sharp_total_positive delta positive)).mass outcome -
      (pointDistribution true).mass outcome|) = 2 := by
  rw [Fintype.sum_bool, point_distribution_mass_self, point_distribution_mass_of_ne true false (by decide)]
  change |max (-delta) 0 / clippedWeightTotal Finset.univ (sharpWeights delta) - 1| +
    |max (1 + delta) 0 / clippedWeightTotal Finset.univ (sharpWeights delta) - 0| = 2
  rw [sharp_clipped_total delta positive, max_eq_right (neg_nonpos.mpr positive.le),
    max_eq_left (by linarith : 0 ≤ 1 + delta), zero_div, div_self (by linarith : 1 + delta ≠ 0)]
  norm_num

theorem sharp_factor_attained (delta : ℝ) (positive : 0 < delta) :
    (∑ outcome, |(clipNormalize Finset.univ (sharpWeights delta) (sharp_total_positive delta positive)).mass outcome -
      (pointDistribution true).mass outcome|) =
      (∑ outcome, |sharpWeights delta outcome - (pointDistribution true).mass outcome|) /
        clippedWeightTotal Finset.univ (sharpWeights delta) := by
  rw [sharp_repaired_error delta positive, sharp_raw_error delta positive, sharp_clipped_total delta positive]
  exact (eq_div_iff (by linarith : 1 + delta ≠ 0)).mpr (by ring)

noncomputable def nonunitWeights (outcome : Bool) : ℝ := if outcome then 1 else 1 / 2

theorem nonunit_clipped_total : clippedWeightTotal Finset.univ nonunitWeights = 3 / 2 := by
  norm_num [clippedWeightTotal, Fintype.sum_bool, nonunitWeights, max_eq_left, max_eq_right]

theorem nonunit_total_positive : 0 < clippedWeightTotal Finset.univ nonunitWeights := by
  rw [nonunit_clipped_total]
  norm_num

theorem unnormalized_weights_can_increase_error :
    (∑ outcome, nonunitWeights outcome) = 3 / 2 ∧
      (∑ outcome, |nonunitWeights outcome - (pointDistribution true).mass outcome|) = 1 / 2 ∧
      (∑ outcome, |(clipNormalize Finset.univ nonunitWeights nonunit_total_positive).mass outcome -
        (pointDistribution true).mass outcome|) = 2 / 3 := by
  constructor
  · norm_num [Fintype.sum_bool, nonunitWeights]
  constructor
  · rw [Fintype.sum_bool, point_distribution_mass_self, point_distribution_mass_of_ne true false (by decide)]
    change |(1 : ℝ) - 1| + |(1 / 2 : ℝ) - 0| = 1 / 2
    norm_num [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · rw [Fintype.sum_bool, point_distribution_mass_self, point_distribution_mass_of_ne true false (by decide)]
    change |max 1 0 / clippedWeightTotal Finset.univ nonunitWeights - 1| +
      |max (1 / 2) 0 / clippedWeightTotal Finset.univ nonunitWeights - 0| = 2 / 3
    rw [nonunit_clipped_total, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonpos (by norm_num : (1 : ℝ) / (3 / 2) - 1 ≤ 0),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2) / (3 / 2) - 0)]
    norm_num

theorem unnormalized_weights_can_break_scaled_bound :
    (∑ outcome, |nonunitWeights outcome - (pointDistribution true).mass outcome|) /
      clippedWeightTotal Finset.univ nonunitWeights <
    ∑ outcome, |(clipNormalize Finset.univ nonunitWeights nonunit_total_positive).mass outcome -
      (pointDistribution true).mass outcome| := by
  rw [unnormalized_weights_can_increase_error.2.1, unnormalized_weights_can_increase_error.2.2, nonunit_clipped_total]
  norm_num

private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

noncomputable def coordinateWeights (outcome : Fin 3) : ℝ :=
  if outcome.val = 0 then -1 / 2 else if outcome.val = 1 then 1 / 2 else 1

noncomputable def coordinateTruth : Distribution (Finset.univ : Finset (Fin 3)) where
  mass outcome := if outcome.val = 0 then 0 else 1 / 2
  nonnegative _ _ := by split <;> norm_num
  normalized := by norm_num [Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, two_ne_zero]

private theorem coordinate_clipped_total : clippedWeightTotal Finset.univ coordinateWeights = 3 / 2 := by
  norm_num [clippedWeightTotal, coordinateWeights, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, two_ne_zero,
    max_eq_left, max_eq_right]

theorem coordinate_total_positive : 0 < clippedWeightTotal Finset.univ coordinateWeights := by
  rw [coordinate_clipped_total]
  norm_num

theorem unit_sum_component_error_can_increase :
    (∑ outcome, coordinateWeights outcome) = 1 ∧
      |coordinateWeights 1 - coordinateTruth.mass 1| = 0 ∧
      |(clipNormalize Finset.univ coordinateWeights coordinate_total_positive).mass 1 - coordinateTruth.mass 1| =
        1 / 6 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [coordinateWeights, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, two_ne_zero]
  · change |(1 / 2 : ℝ) - 1 / 2| = 0
    norm_num
  · change |max (1 / 2 : ℝ) 0 / clippedWeightTotal Finset.univ coordinateWeights - 1 / 2| = 1 / 6
    rw [coordinate_clipped_total, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonpos (by norm_num : ((1 / 2 : ℝ) / (3 / 2)) - 1 / 2 ≤ 0)]
    norm_num

end GCT.Examples.ClipNormalize
