import VerifiedIdent.Causality.BinaryBiasClasses
import VerifiedIdent.Causality.EvenOddBinomialMoments

namespace VerifiedIdent.Causality

open VerifiedIdent.Entropy
open scoped BigOperators

private theorem even_node_le (r : ℕ) (i : Fin (r + 1)) : 2 * i.val ≤ 2 * r + 1 := by omega

private theorem odd_node_le (r : ℕ) (i : Fin (r + 1)) : 2 * i.val + 1 ≤ 2 * r + 1 := by omega

private theorem grid_size_positive (r : ℕ) : 0 < ((2 * r + 1 : ℕ) : ℝ) := by positivity

noncomputable def evenBinaryChannel (r : ℕ) (i : Fin (r + 1)) : BinaryLaw :=
  binaryDistribution (((2 * i.val : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) (by positivity) (by
    rw [div_le_iff₀ (grid_size_positive r), one_mul]
    exact_mod_cast even_node_le r i)

noncomputable def oddBinaryChannel (r : ℕ) (i : Fin (r + 1)) : BinaryLaw :=
  binaryDistribution (((2 * i.val + 1 : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) (by positivity) (by
    rw [div_le_iff₀ (grid_size_positive r), one_mul]
    exact_mod_cast odd_node_le r i)

private theorem even_choose_positive (r : ℕ) (i : Fin (r + 1)) :
    0 < ((2 * r + 1).choose (2 * i.val) : ℝ) := by
  exact_mod_cast Nat.choose_pos (even_node_le r i)

private theorem odd_choose_positive (r : ℕ) (i : Fin (r + 1)) :
    0 < ((2 * r + 1).choose (2 * i.val + 1) : ℝ) := by
  exact_mod_cast Nat.choose_pos (odd_node_le r i)

/-- Common total of the binomial weights on either parity of the grid. -/
noncomputable def interleavedBinaryNormalizer (r : ℕ) : ℝ :=
  ∑ i : Fin (r + 1), ((2 * r + 1).choose (2 * i.val) : ℝ)

private theorem interleaved_normalizer_positive (r : ℕ) : 0 < interleavedBinaryNormalizer r :=
  Finset.sum_pos (fun i _ => even_choose_positive r i) ⟨0, Finset.mem_univ _⟩

private theorem odd_choose_sum_eq_normalizer (r : ℕ) :
    (∑ i : Fin (r + 1), ((2 * r + 1).choose (2 * i.val + 1) : ℝ)) = interleavedBinaryNormalizer r := by
  simpa only [interleavedBinaryNormalizer, pow_zero, mul_one] using
    (even_odd_choose_power_sums_eq r 0 (by omega)).symm

noncomputable def evenBinaryPrior (r : ℕ) : Distribution (Finset.univ : Finset (Fin (r + 1))) where
  mass i := ((2 * r + 1).choose (2 * i.val) : ℝ) / interleavedBinaryNormalizer r
  nonnegative i _ := div_nonneg (even_choose_positive r i).le (interleaved_normalizer_positive r).le
  normalized := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt (interleaved_normalizer_positive r))

noncomputable def oddBinaryPrior (r : ℕ) : Distribution (Finset.univ : Finset (Fin (r + 1))) where
  mass i := ((2 * r + 1).choose (2 * i.val + 1) : ℝ) / interleavedBinaryNormalizer r
  nonnegative i _ := div_nonneg (odd_choose_positive r i).le (interleaved_normalizer_positive r).le
  normalized := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, odd_choose_sum_eq_normalizer]
    exact mul_inv_cancel₀ (ne_of_gt (interleaved_normalizer_positive r))

theorem even_binary_prior_mass_positive (r : ℕ) (i : Fin (r + 1)) : 0 < (evenBinaryPrior r).mass i :=
  div_pos (even_choose_positive r i) (interleaved_normalizer_positive r)

theorem odd_binary_prior_mass_positive (r : ℕ) (i : Fin (r + 1)) : 0 < (oddBinaryPrior r).mass i :=
  div_pos (odd_choose_positive r i) (interleaved_normalizer_positive r)

theorem interleaved_binary_moments_agree (r k : ℕ) (within : k < 2 * r + 1) :
    expectation (evenBinaryPrior r) (fun i => (evenBinaryChannel r i).mass true ^ k) =
      expectation (oddBinaryPrior r) (fun i => (oddBinaryChannel r i).mass true ^ k) := by
  change (∑ i : Fin (r + 1), ((2 * r + 1).choose (2 * i.val) : ℝ) / interleavedBinaryNormalizer r *
      (((2 * i.val : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) ^ k) =
    ∑ i : Fin (r + 1), ((2 * r + 1).choose (2 * i.val + 1) : ℝ) / interleavedBinaryNormalizer r *
      (((2 * i.val + 1 : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) ^ k
  simp only [div_pow, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [even_odd_choose_power_sums_eq r k within]

private theorem equal_grid_biases_iff (r first second : ℕ) :
    (first : ℝ) / ((2 * r + 1 : ℕ) : ℝ) = (second : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ↔ first = second := by
  rw [div_left_inj' (ne_of_gt (grid_size_positive r)), Nat.cast_inj]

theorem even_binary_bias_injective (r : ℕ) : Function.Injective (fun i => (evenBinaryChannel r i).mass true) := by
  intro first second equal
  have same := (equal_grid_biases_iff r (2 * first.val) (2 * second.val)).mp equal
  apply Fin.ext
  omega

theorem odd_binary_bias_injective (r : ℕ) : Function.Injective (fun i => (oddBinaryChannel r i).mass true) := by
  intro first second equal
  have same := (equal_grid_biases_iff r (2 * first.val + 1) (2 * second.val + 1)).mp equal
  apply Fin.ext
  omega

theorem interleaved_binary_biases_disjoint (r : ℕ) :
    Disjoint (binaryBiases (evenBinaryChannel r)) (binaryBiases (oddBinaryChannel r)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro bias inEven inOdd
  obtain ⟨evenIndex, _, evenBias⟩ := Finset.mem_image.mp inEven
  obtain ⟨oddIndex, _, oddBias⟩ := Finset.mem_image.mp inOdd
  have same := (equal_grid_biases_iff r (2 * evenIndex.val) (2 * oddIndex.val + 1)).mp (evenBias.trans oddBias.symm)
  omega

end VerifiedIdent.Causality
