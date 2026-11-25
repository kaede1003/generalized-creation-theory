import GCT.Causality.BinaryWordCalibrationRow
import Mathlib.Algebra.Order.Ring.Pow

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

variable {High : Type u} [Fintype High]

/-- Averaging over a shared prior bounds the effect of changing the conditional
Bernoulli rows by the average of their individual word-law bounds. -/
theorem binary_word_calibration_total_variation_le_expectation
    (prior : Distribution (Finset.univ : Finset High)) (first second : High → BinaryLaw) (reads : ℕ) :
    totalVariation (mixture prior (binaryWordChannel first reads)) (mixture prior (binaryWordChannel second reads)) ≤
      expectation prior (fun state => 1 - (1 - |(first state).mass true - (second state).mass true|) ^ reads) := by
  calc
    _ ≤ expectation prior (fun state => totalVariation (binaryWordChannel first reads state)
        (binaryWordChannel second reads state)) := total_variation_mixture_le_expectation prior _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro state present
      exact mul_le_mul_of_nonneg_left (binary_word_row_total_variation_le (first state) (second state) reads)
        (prior.nonnegative state present)

/-- With a common prior, a uniform bias calibration error bounds the full word-law
distance through the preservation of one-read overlap. -/
theorem binary_word_calibration_total_variation_le_of_bias_error
    (prior : Distribution (Finset.univ : Finset High)) (first second : High → BinaryLaw) (reads : ℕ)
    (error : ℝ) (atMostOne : error ≤ 1)
    (biasError : ∀ state, |(first state).mass true - (second state).mass true| ≤ error) :
    totalVariation (mixture prior (binaryWordChannel first reads)) (mixture prior (binaryWordChannel second reads)) ≤
      1 - (1 - error) ^ reads := by
  calc
    _ ≤ expectation prior (fun state => 1 - (1 - |(first state).mass true - (second state).mass true|) ^ reads) :=
      binary_word_calibration_total_variation_le_expectation prior first second reads
    _ ≤ ∑ state, prior.mass state * (1 - (1 - error) ^ reads) := by
      apply Finset.sum_le_sum
      intro state present
      have overlapPower := pow_le_pow_left₀ (sub_nonneg.mpr atMostOne) (sub_le_sub_left (biasError state) 1) reads
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left overlapPower 1) (prior.nonnegative state present)
    _ = _ := by rw [← Finset.sum_mul, prior.normalized, one_mul]

theorem binary_word_calibration_total_variation_le_mul_bias_error
    (prior : Distribution (Finset.univ : Finset High)) (first second : High → BinaryLaw) (reads : ℕ)
    (error : ℝ) (atMostOne : error ≤ 1)
    (biasError : ∀ state, |(first state).mass true - (second state).mass true| ≤ error) :
    totalVariation (mixture prior (binaryWordChannel first reads)) (mixture prior (binaryWordChannel second reads)) ≤
      (reads : ℝ) * error := by
  apply (binary_word_calibration_total_variation_le_of_bias_error prior first second reads error atMostOne biasError).trans
  have bernoulli := one_add_mul_le_pow (a := -error) (by linarith) reads
  rw [← sub_eq_add_neg] at bernoulli
  linarith

end GCT.Causality
