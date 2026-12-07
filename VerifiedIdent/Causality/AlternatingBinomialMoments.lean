import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Real.Basic

namespace VerifiedIdent.Causality

open scoped BigOperators

private theorem forward_difference_power (k : ℕ) :
    fwdDiff (1 : ℝ) (fun x : ℝ => x ^ k) =
      ∑ j ∈ Finset.range k, (k.choose j : ℝ) • (fun x : ℝ => x ^ j) := by
  funext x
  simp only [fwdDiff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem iterated_forward_difference_power_eq_zero (n k : ℕ) (within : k < n) :
    (fwdDiff (1 : ℝ))^[n] (fun x : ℝ => x ^ k) = 0 := by
  induction n generalizing k with
  | zero => exact (Nat.not_lt_zero k within).elim
  | succ n earlier =>
    rw [Function.iterate_succ_apply, forward_difference_power, fwdDiff_iter_finset_sum]
    apply Finset.sum_eq_zero
    intro j inRange
    rw [fwdDiff_iter_const_smul, earlier j ((Finset.mem_range.mp inRange).trans_le (Nat.le_of_lt_succ within)),
      smul_zero]

private theorem sign_exponent_complement (n i : ℕ) (within : i ≤ n) :
    (-1 : ℝ) ^ i = (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - i) := by
  have squareSign : (-1 : ℝ) ^ (n - i) * (-1 : ℝ) ^ (n - i) = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm (n - i) 2, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℝ) ^ i = (-1 : ℝ) ^ i * ((-1 : ℝ) ^ (n - i) * (-1 : ℝ) ^ (n - i)) := by
      rw [squareSign, mul_one]
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le within]

/-- A signed row of binomial coefficients cancels all lower power moments. -/
theorem alternating_choose_power_sum_eq_zero (n k : ℕ) (within : k < n) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * (i : ℝ) ^ k) = 0 := by
  have differenceZero : (fwdDiff (1 : ℝ))^[n] (fun x : ℝ => x ^ k) (0 : ℝ) = 0 :=
    congrFun (iterated_forward_difference_power_eq_zero n k within) 0
  rw [fwdDiff_iter_eq_sum_shift] at differenceZero
  have shiftedZero :
      (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * (i : ℝ) ^ k) = 0 := by
    simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      zero_add, nsmul_one] using differenceZero
  calc
    _ = (-1 : ℝ) ^ n *
        ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * (i : ℝ) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i inRange
      rw [sign_exponent_complement n i (Nat.lt_succ_iff.mp (Finset.mem_range.mp inRange))]
      ac_rfl
    _ = 0 := by rw [shiftedZero, mul_zero]

end VerifiedIdent.Causality
