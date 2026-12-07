import VerifiedIdent.Entropy.Expectation
import VerifiedIdent.Entropy.PredicateProbability

namespace VerifiedIdent.Entropy

open scoped BigOperators

/-- A squared deviation bound including deviations equal to the threshold. -/
theorem predicate_probability_abs_ge_le_centered_square_div {Outcome : Type u} {outcomes : Finset Outcome}
    (law : Distribution outcomes) (score : Outcome → ℝ) (center tolerance : ℝ)
    (positive : 0 < tolerance) :
    predicateProbability law (fun outcome => tolerance ≤ |score outcome - center|) ≤
      expectation law (fun outcome => (score outcome - center) ^ 2) / tolerance ^ 2 := by
  classical
  rw [predicate_probability_eq_sum_ite, expectation]
  apply (le_div_iff₀ (pow_pos positive 2)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro outcome included
  by_cases outside : tolerance ≤ |score outcome - center|
  · rw [if_pos outside]
    apply mul_le_mul_of_nonneg_left _ (law.nonnegative outcome included)
    simpa only [sq_abs] using pow_le_pow_left₀ positive.le outside 2
  · rw [if_neg outside, zero_mul]
    exact mul_nonneg (law.nonnegative outcome included) (sq_nonneg _)

/-- A squared deviation bound for the two-sided strict tail about any center. -/
theorem predicate_probability_abs_gt_le_centered_square_div {Outcome : Type u} {outcomes : Finset Outcome}
    (law : Distribution outcomes) (score : Outcome → ℝ) (center tolerance : ℝ)
    (positive : 0 < tolerance) :
    predicateProbability law (fun outcome => tolerance < |score outcome - center|) ≤
      expectation law (fun outcome => (score outcome - center) ^ 2) / tolerance ^ 2 :=
  (predicate_probability_mono law _ _ fun _ outside => outside.le).trans
    (predicate_probability_abs_ge_le_centered_square_div law score center tolerance positive)

end VerifiedIdent.Entropy
