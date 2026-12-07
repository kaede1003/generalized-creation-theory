import VerifiedIdent.Causality.BinaryReturn
import VerifiedIdent.Causality.ProbabilisticFeedback
import VerifiedIdent.Entropy.Expectation

namespace VerifiedIdent.Examples.BinaryMomentStabilityBoundary

open VerifiedIdent.Causality VerifiedIdent.Entropy

private theorem expectation_at_point (state : Bool) (quantity : Bool → ℝ) :
    expectation (pointDistribution state) quantity = quantity state := by
  unfold expectation
  rw [Finset.sum_eq_single_of_mem state (Finset.mem_univ state)]
  · simp
  · intro other _ different
    simp [point_distribution_mass_of_ne state other different]

theorem arbitrarily_close_all_moments_with_mass_gap (ε : ℝ) (positive : 0 < ε) :
    ∃ channel : Bool → BinaryLaw,
      Function.Injective (fun state => (channel state).mass true) ∧
      |(pointDistribution false).mass false - (pointDistribution true).mass false| = 1 ∧
      ∀ k : ℕ, |expectation (pointDistribution false) (fun state => (channel state).mass true ^ k) -
        expectation (pointDistribution true) (fun state => (channel state).mass true ^ k)| ≤ ε := by
  let bias : ℝ := min ε 1
  have biasPositive : 0 < bias := lt_min positive zero_lt_one
  have biasAtMostOne : bias ≤ 1 := min_le_right ε 1
  have biasLeError : bias ≤ ε := min_le_left ε 1
  let channel : Bool → BinaryLaw := fun state => if state then
    binaryDistribution bias biasPositive.le biasAtMostOne else binaryDistribution 0 le_rfl (by norm_num)
  have falseBias : (channel false).mass true = 0 := rfl
  have trueBias : (channel true).mass true = bias := rfl
  have separates : (channel false).mass true ≠ (channel true).mass true := by
    rw [falseBias, trueBias]
    exact ne_of_lt biasPositive
  refine ⟨channel, ?_, ?_, ?_⟩
  · intro first second equal
    cases first <;> cases second
    · rfl
    · exact (separates equal).elim
    · exact (separates equal.symm).elim
    · rfl
  · rw [point_distribution_mass_self, point_distribution_mass_of_ne true false (by decide)]
    norm_num
  · intro k
    rw [expectation_at_point, expectation_at_point, falseBias, trueBias]
    cases k with
    | zero => simpa using positive.le
    | succ k =>
      rw [zero_pow (Nat.succ_ne_zero k), zero_sub, abs_neg, abs_of_nonneg (pow_nonneg biasPositive.le _), pow_succ]
      calc
        bias ^ k * bias ≤ 1 * bias := mul_le_mul_of_nonneg_right (pow_le_one₀ biasPositive.le biasAtMostOne) biasPositive.le
        _ = bias := one_mul bias
        _ ≤ ε := biasLeError

theorem no_channel_independent_moment_inverse_constant :
    ¬ ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ channel : Bool → BinaryLaw, Function.Injective (fun state => (channel state).mass true) →
      ∀ (first second : BinaryLaw) (ε : ℝ), 0 ≤ ε →
        (∀ k : ℕ, |expectation first (fun state => (channel state).mass true ^ k) -
          expectation second (fun state => (channel state).mass true ^ k)| ≤ ε) →
        |first.mass false - second.mass false| ≤ constant * ε := by
  rintro ⟨constant, nonnegative, estimate⟩
  let ε : ℝ := 1 / (constant + 1)
  have denominatorPositive : 0 < constant + 1 := by linarith
  have positive : 0 < ε := div_pos zero_lt_one denominatorPositive
  obtain ⟨channel, separates, gap, close⟩ := arbitrarily_close_all_moments_with_mass_gap ε positive
  have claimed := estimate channel separates (pointDistribution false) (pointDistribution true) ε positive.le close
  rw [gap] at claimed
  have smaller : constant * ε < 1 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ denominatorPositive, one_mul]
    linarith
  exact (not_le_of_gt smaller) claimed

end VerifiedIdent.Examples.BinaryMomentStabilityBoundary
