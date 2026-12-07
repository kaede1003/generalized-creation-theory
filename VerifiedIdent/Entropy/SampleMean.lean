import VerifiedIdent.Entropy.IndependentSamples

namespace VerifiedIdent.Entropy

open scoped BigOperators

noncomputable def sampleMean {Outcome : Type u} {count : ℕ}
    (score : Outcome → ℝ) (sample : Fin count → Outcome) : ℝ :=
  (∑ i, score (sample i)) / (count : ℝ)

private theorem expectation_sum {Outcome : Type u} {outcomes : Finset Outcome}
    {Index : Type v} [Fintype Index] (law : Distribution outcomes) (quantity : Index → Outcome → ℝ) :
    expectation law (fun sample => ∑ i, quantity i sample) =
      ∑ i, expectation law (quantity i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

private theorem expectation_div {Outcome : Type u} {outcomes : Finset Outcome}
    (law : Distribution outcomes) (quantity : Outcome → ℝ) (denominator : ℝ) :
    expectation law (fun sample => quantity sample / denominator) =
      expectation law quantity / denominator := by
  simp only [expectation, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- The sample mean of a positive number of independent draws is unbiased. -/
theorem expectation_independent_sample_mean {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (count : ℕ)
    (positive : 0 < count) (score : Outcome → ℝ) :
    expectation (independentSamples population count) (sampleMean score) = expectation population score := by
  have countNonzero : (count : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  unfold sampleMean
  rw [expectation_div, expectation_sum]
  simp_rw [expectation_independent_sample_coordinate population count score]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ countNonzero

/-- The mean squared error of the sample mean is the score variance divided by the number of draws. -/
theorem expectation_independent_sample_mean_centered_square {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (count : ℕ)
    (positive : 0 < count) (score : Outcome → ℝ) :
    expectation (independentSamples population count)
        (fun sample => (sampleMean score sample - expectation population score) ^ 2) =
      expectation population (fun value => (score value - expectation population score) ^ 2) / (count : ℝ) := by
  let center := expectation population score
  let centered (value : Outcome) := score value - center
  have countNonzero : (count : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have centeredZero : expectation population centered = 0 := by
    simp only [centered, expectation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, population.normalized,
      one_mul, center, sub_self]
  have centeredMean (sample : Fin count → Outcome) :
      sampleMean score sample - center = (∑ i, centered (sample i)) / (count : ℝ) := by
    rw [sampleMean, div_sub' countNonzero]
    simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have expansion (sample : Fin count → Outcome) :
      (sampleMean score sample - center) ^ 2 =
        (∑ i, ∑ j, centered (sample i) * centered (sample j)) / (count : ℝ) ^ 2 := by
    rw [centeredMean, div_pow, pow_two (∑ i, centered (sample i)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have diagonal (i : Fin count) :
      (∑ j, expectation (independentSamples population count)
        (fun sample => centered (sample i) * centered (sample j))) =
        expectation population (fun value => centered value ^ 2) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [pow_two]
      exact expectation_independent_sample_coordinate population count (fun value => centered value * centered value) i
    · intro j _ different
      rw [expectation_independent_sample_distinct_coordinates_mul population count centered centered i j
        (Ne.symm different), centeredZero, zero_mul]
  change expectation (independentSamples population count) (fun sample => (sampleMean score sample - center) ^ 2) =
    expectation population (fun value => centered value ^ 2) / (count : ℝ)
  simp_rw [expansion, expectation_div, expectation_sum, diagonal]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [pow_two (count : ℝ), mul_div_mul_left _ _ countNonzero]

end VerifiedIdent.Entropy
