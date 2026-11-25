import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic

namespace GCT.Causality

open Polynomial
open scoped BigOperators

private theorem product_degree_le_card {State : Type u} [DecidableEq State]
    (indices : Finset State) (bias : State → ℝ) :
    (∏ state ∈ indices, (X - C (bias state))).natDegree ≤ indices.card := by
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert state indices fresh smaller =>
    rw [Finset.prod_insert fresh, Finset.card_insert_of_not_mem fresh]
    exact natDegree_mul_le.trans (by
      simpa only [Nat.add_comm 1] using Nat.add_le_add (natDegree_X_sub_C_le (bias state)) smaller)

private theorem abs_coeff_sum_mul_X_sub_C_le (p : Polynomial ℝ) (bias : ℝ) {degree : ℕ}
    (bounded : p.natDegree ≤ degree) :
    (∑ k ∈ Finset.range (degree + 2), |(p * (X - C bias)).coeff k|) ≤
      (1 + |bias|) * (∑ k ∈ Finset.range (degree + 1), |p.coeff k|) := by
  have shifted :
      (∑ k ∈ Finset.range (degree + 2), |(p * X).coeff k|) =
        ∑ k ∈ Finset.range (degree + 1), |p.coeff k| := by
    rw [Finset.sum_range_succ']
    simp only [coeff_mul_X, coeff_mul_X_zero, abs_zero, add_zero, zero_add]
  have scaled :
      (∑ k ∈ Finset.range (degree + 2), |(p * C bias).coeff k|) =
        (∑ k ∈ Finset.range (degree + 1), |p.coeff k|) * |bias| := by
    have lastZero : p.coeff (degree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le bounded)
    simp only [coeff_mul_C, abs_mul]
    rw [← Finset.sum_mul, Finset.sum_range_succ _ (degree + 1), lastZero, abs_zero, add_zero]
  calc
    _ ≤ ∑ k ∈ Finset.range (degree + 2), (|(p * X).coeff k| + |(p * C bias).coeff k|) := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_sub, coeff_sub]
      simpa only [sub_eq_add_neg, abs_neg] using abs_add ((p * X).coeff k) (-((p * C bias).coeff k))
    _ = _ := by rw [Finset.sum_add_distrib, shifted, scaled, add_mul, one_mul, mul_comm |bias|]

/-- The product of factors with biases in absolute value at most one has bounded coefficient sum. -/
theorem bias_product_abs_coeff_sum_le_two_pow {State : Type u} [DecidableEq State]
    (indices : Finset State) (bias : State → ℝ) (bounded : ∀ state ∈ indices, |bias state| ≤ 1) :
    (∑ k ∈ Finset.range (indices.card + 1), |(∏ state ∈ indices, (X - C (bias state))).coeff k|) ≤
      (2 : ℝ) ^ indices.card := by
  revert bounded
  induction indices using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert state indices fresh earlier =>
    intro bounded
    let polynomial : Polynomial ℝ := ∏ other ∈ indices, (X - C (bias other))
    have coefficientBound := earlier (fun other included => bounded other (Finset.mem_insert_of_mem included))
    have factorBound : 1 + |bias state| ≤ (2 : ℝ) := by
      rw [← one_add_one_eq_two]
      exact add_le_add_left (bounded state (Finset.mem_insert_self state indices)) 1
    rw [Finset.prod_insert fresh, Finset.card_insert_of_not_mem fresh, mul_comm (X - C (bias state))]
    change (∑ k ∈ Finset.range (indices.card + 2), |(polynomial * (X - C (bias state))).coeff k|) ≤
      (2 : ℝ) ^ (indices.card + 1)
    calc
      _ ≤ (1 + |bias state|) * (∑ k ∈ Finset.range (indices.card + 1), |polynomial.coeff k|) :=
        abs_coeff_sum_mul_X_sub_C_le polynomial (bias state) (product_degree_le_card indices bias)
      _ ≤ (2 : ℝ) * (∑ k ∈ Finset.range (indices.card + 1), |polynomial.coeff k|) :=
        mul_le_mul_of_nonneg_right factorBound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ (2 : ℝ) * (2 : ℝ) ^ indices.card := mul_le_mul_of_nonneg_left coefficientBound zero_le_two
      _ = _ := by rw [pow_succ, mul_comm]

end GCT.Causality
