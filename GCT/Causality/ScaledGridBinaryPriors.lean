import GCT.Causality.AlternatingBinomialMoments
import GCT.Entropy.Expectation

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

private noncomputable def signedGridWeight (n : ℕ) (i : Fin (n + 1)) : ℝ := (-1) ^ i.val * (n.choose i.val : ℝ)

private theorem abs_signed_grid_weight (n : ℕ) (i : Fin (n + 1)) :
    |signedGridWeight n i| = (n.choose i.val : ℝ) := by
  have chooseNonnegative : 0 ≤ (n.choose i.val : ℝ) := by positivity
  simp [signedGridWeight, abs_mul, abs_pow, abs_of_nonneg chooseNonnegative]

private theorem signed_grid_weight_sum_abs (n : ℕ) :
    (∑ i : Fin (n + 1), |signedGridWeight n i|) = (2 : ℝ) ^ n := by
  simp only [abs_signed_grid_weight]
  rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose i : ℝ))]
  exact_mod_cast Nat.sum_range_choose n

private theorem signed_grid_weight_moment_zero (n k : ℕ) (below : k < n) :
    (∑ i : Fin (n + 1), signedGridWeight n i * (i.val : ℝ) ^ k) = 0 := by
  change (∑ i : Fin (n + 1), (-1 : ℝ) ^ i.val * (n.choose i.val : ℝ) * (i.val : ℝ) ^ k) = 0
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i * (n.choose i : ℝ) * (i : ℝ) ^ k)]
  exact alternating_choose_power_sum_eq_zero n k below

private theorem signed_grid_weight_sum_zero (n : ℕ) (nonzero : 0 < n) :
    (∑ i : Fin (n + 1), signedGridWeight n i) = 0 := by
  simpa only [pow_zero, mul_one] using signed_grid_weight_moment_zero n 0 nonzero

noncomputable def scaledGridFirstPrior (n : ℕ) (nonzero : 0 < n) :
    Distribution (Finset.univ : Finset (Fin (n + 1))) where
  mass i := (|signedGridWeight n i| + signedGridWeight n i) / (2 : ℝ) ^ n
  nonnegative i _ := div_nonneg (by linarith [neg_abs_le (signedGridWeight n i)]) (by positivity)
  normalized := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      signed_grid_weight_sum_abs, signed_grid_weight_sum_zero n nonzero, add_zero]
    exact mul_inv_cancel₀ (by positivity)

noncomputable def scaledGridSecondPrior (n : ℕ) (nonzero : 0 < n) :
    Distribution (Finset.univ : Finset (Fin (n + 1))) where
  mass i := (|signedGridWeight n i| - signedGridWeight n i) / (2 : ℝ) ^ n
  nonnegative i _ := div_nonneg (sub_nonneg.mpr (le_abs_self (signedGridWeight n i))) (by positivity)
  normalized := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      signed_grid_weight_sum_abs, signed_grid_weight_sum_zero n nonzero, sub_zero]
    exact mul_inv_cancel₀ (by positivity)

theorem scaled_grid_priors_mass_gap (n : ℕ) (nonzero : 0 < n) :
    |(scaledGridFirstPrior n nonzero).mass 0 - (scaledGridSecondPrior n nonzero).mass 0| = 2 / (2 : ℝ) ^ n := by
  have weightZero : signedGridWeight n (0 : Fin (n + 1)) = 1 := by simp [signedGridWeight]
  norm_num [scaledGridFirstPrior, scaledGridSecondPrior, weightZero,
    abs_of_nonneg (show 0 ≤ 2 / (2 : ℝ) ^ n by positivity)]

theorem scaled_grid_priors_same_lower_moments (n : ℕ) (nonzero : 0 < n) (gap : ℝ) (k : ℕ) (below : k < n) :
    expectation (scaledGridFirstPrior n nonzero) (fun i => ((i.val : ℝ) * gap) ^ k) =
      expectation (scaledGridSecondPrior n nonzero) (fun i => ((i.val : ℝ) * gap) ^ k) := by
  have scaledMomentZero : (∑ i : Fin (n + 1), signedGridWeight n i * ((i.val : ℝ) * gap) ^ k) = 0 := by
    simp only [mul_pow, ← mul_assoc, ← Finset.sum_mul, signed_grid_weight_moment_zero n k below, zero_mul]
  have massDifference (i : Fin (n + 1)) :
      (scaledGridFirstPrior n nonzero).mass i - (scaledGridSecondPrior n nonzero).mass i =
        (2 / (2 : ℝ) ^ n) * signedGridWeight n i := by
    change (|signedGridWeight n i| + signedGridWeight n i) / (2 : ℝ) ^ n -
      (|signedGridWeight n i| - signedGridWeight n i) / (2 : ℝ) ^ n = (2 / (2 : ℝ) ^ n) * signedGridWeight n i
    ring
  apply sub_eq_zero.mp
  rw [← sum_weighted_mass_difference]
  simp only [massDifference, mul_assoc, ← Finset.mul_sum, scaledMomentZero, mul_zero]

end GCT.Causality
