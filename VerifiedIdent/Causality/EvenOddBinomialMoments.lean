import VerifiedIdent.Causality.AlternatingBinomialMoments
import Mathlib.Algebra.BigOperators.Fin

namespace VerifiedIdent.Causality

open scoped BigOperators

private theorem sum_range_pairs (f : ℕ → ℝ) (pairs : ℕ) :
    (∑ i ∈ Finset.range (2 * pairs), f i) = ∑ j : Fin pairs, (f (2 * j.val) + f (2 * j.val + 1)) := by
  induction pairs with
  | zero => simp
  | succ pairs ih =>
    rw [show 2 * (pairs + 1) = 2 * pairs + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, add_assoc]

theorem even_odd_choose_power_sums_eq (r k : ℕ) (within : k < 2 * r + 1) :
    (∑ i : Fin (r + 1), ((2 * r + 1).choose (2 * i.val) : ℝ) * ((2 * i.val : ℕ) : ℝ) ^ k) =
      ∑ i : Fin (r + 1), ((2 * r + 1).choose (2 * i.val + 1) : ℝ) * ((2 * i.val + 1 : ℕ) : ℝ) ^ k := by
  let unsigned (i : ℕ) : ℝ := ((2 * r + 1).choose i : ℝ) * (i : ℝ) ^ k
  let signed (i : ℕ) : ℝ := (-1 : ℝ) ^ i * unsigned i
  have zero : (∑ i ∈ Finset.range (2 * (r + 1)), signed i) = 0 := by
    simpa only [signed, unsigned, mul_assoc, show 2 * (r + 1) = (2 * r + 1) + 1 by omega] using
      alternating_choose_power_sum_eq_zero (2 * r + 1) k within
  have pair (i : Fin (r + 1)) :
      signed (2 * i.val) + signed (2 * i.val + 1) = unsigned (2 * i.val) - unsigned (2 * i.val + 1) := by
    have even : (-1 : ℝ) ^ (2 * i.val) = 1 := by simp [pow_mul]
    have odd : (-1 : ℝ) ^ (2 * i.val + 1) = -1 := by rw [pow_succ, even, one_mul]
    simp [signed, even, odd, sub_eq_add_neg]
  rw [sum_range_pairs] at zero
  simp_rw [pair] at zero
  rw [Finset.sum_sub_distrib] at zero
  exact sub_eq_zero.mp zero

end VerifiedIdent.Causality
