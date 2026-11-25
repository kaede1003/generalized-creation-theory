import GCT.Entropy.Categorical

namespace GCT.Entropy

open scoped BigOperators

variable {Outcome : Type u} {outcomes : Finset Outcome}

/-- The total remaining after truncating the negative coordinates to zero. -/
noncomputable def clippedWeightTotal (outcomes : Finset Outcome) (weights : Outcome → ℝ) : ℝ :=
  ∑ outcome ∈ outcomes, max (weights outcome) 0

theorem clipped_weight_total_eq_add_negative_mass (outcomes : Finset Outcome) (weights : Outcome → ℝ) :
    clippedWeightTotal outcomes weights =
      (∑ outcome ∈ outcomes, weights outcome) + ∑ outcome ∈ outcomes, max (-weights outcome) 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro outcome _
  rcases le_total 0 (weights outcome) with nonnegative | nonpositive
  · simp [max_eq_left nonnegative, max_eq_right (neg_nonpos.mpr nonnegative)]
  · simp [max_eq_right nonpositive, max_eq_left (neg_nonneg.mpr nonpositive)]

theorem one_le_clipped_weight_total (outcomes : Finset Outcome) (weights : Outcome → ℝ)
    (unitTotal : ∑ outcome ∈ outcomes, weights outcome = 1) :
    1 ≤ clippedWeightTotal outcomes weights := by
  rw [← unitTotal]
  exact Finset.sum_le_sum fun outcome _ => le_max_left (weights outcome) (0 : ℝ)

/-- Truncate negative weights and divide by the remaining positive total. -/
noncomputable def clipNormalize (outcomes : Finset Outcome) (weights : Outcome → ℝ)
    (positive : 0 < clippedWeightTotal outcomes weights) : Distribution outcomes where
  mass outcome := max (weights outcome) 0 / clippedWeightTotal outcomes weights
  nonnegative outcome _ := div_nonneg (le_max_right _ _) positive.le
  normalized := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ positive.ne'

private theorem sum_abs_eq_two_sum_max_of_sum_zero (difference : Outcome → ℝ)
    (zero : ∑ outcome ∈ outcomes, difference outcome = 0) :
    (∑ outcome ∈ outcomes, |difference outcome|) = 2 * ∑ outcome ∈ outcomes, max (difference outcome) 0 := by
  calc
    _ = ∑ outcome ∈ outcomes, (2 * max (difference outcome) 0 - difference outcome) := by
      apply Finset.sum_congr rfl
      intro outcome _
      rcases le_total 0 (difference outcome) with nonnegative | nonpositive
      · rw [abs_of_nonneg nonnegative, max_eq_left nonnegative]
        ring
      · rw [abs_of_nonpos nonpositive, max_eq_right nonpositive, mul_zero, zero_sub]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, zero, sub_zero]

/-- Against any distribution on the same carrier, the repaired absolute error is at most the
original error divided by the retained positive total. -/
theorem sum_abs_clip_normalize_sub_le_div (weights : Outcome → ℝ)
    (positive : 0 < clippedWeightTotal outcomes weights) (unitTotal : ∑ outcome ∈ outcomes, weights outcome = 1)
    (truth : Distribution outcomes) :
    (∑ outcome ∈ outcomes, |(clipNormalize outcomes weights positive).mass outcome - truth.mass outcome|) ≤
      (∑ outcome ∈ outcomes, |weights outcome - truth.mass outcome|) / clippedWeightTotal outcomes weights := by
  let scale := clippedWeightTotal outcomes weights
  let repaired := clipNormalize outcomes weights positive
  let rawDifference (outcome : Outcome) := weights outcome - truth.mass outcome
  let repairedDifference (outcome : Outcome) := repaired.mass outcome - truth.mass outcome
  have scaleGeOne : 1 ≤ scale := one_le_clipped_weight_total outcomes weights unitTotal
  have rawZero : ∑ outcome ∈ outcomes, rawDifference outcome = 0 := by
    simp only [rawDifference, Finset.sum_sub_distrib, unitTotal, truth.normalized, sub_self]
  have repairedZero : ∑ outcome ∈ outcomes, repairedDifference outcome = 0 := by
    simp only [repairedDifference, Finset.sum_sub_distrib, repaired.normalized, truth.normalized, sub_self]
  have pointwise (outcome : Outcome) (included : outcome ∈ outcomes) :
      scale * max (repairedDifference outcome) 0 ≤ max (rawDifference outcome) 0 := by
    have truthNonnegative := truth.nonnegative outcome included
    have scaleTruth : truth.mass outcome ≤ scale * truth.mass outcome := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right scaleGeOne truthNonnegative
    calc
      _ = max (max (weights outcome) 0 - scale * truth.mass outcome) 0 := by
        rw [mul_max_of_nonneg _ _ positive.le, mul_zero]
        congr 1
        change scale * (max (weights outcome) 0 / scale - truth.mass outcome) = _
        rw [mul_sub, mul_comm scale (max (weights outcome) 0 / scale), div_mul_cancel₀ _ positive.ne']
      _ = max (weights outcome - scale * truth.mass outcome) 0 := by
        rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.mpr (mul_nonneg positive.le truthNonnegative))]
      _ ≤ _ := max_le_max_right 0 (sub_le_sub_left scaleTruth (weights outcome))
  change (∑ outcome ∈ outcomes, |repairedDifference outcome|) ≤
    (∑ outcome ∈ outcomes, |rawDifference outcome|) / scale
  rw [le_div_iff₀ positive, mul_comm _ scale]
  rw [sum_abs_eq_two_sum_max_of_sum_zero repairedDifference repairedZero,
    sum_abs_eq_two_sum_max_of_sum_zero rawDifference rawZero]
  rw [← mul_assoc, mul_comm scale 2, mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum pointwise) (by norm_num)

end GCT.Entropy
