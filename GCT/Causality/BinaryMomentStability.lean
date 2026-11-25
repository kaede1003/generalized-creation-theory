import GCT.Causality.BinaryMomentReconstruction
import GCT.Causality.BinaryBiasClasses

namespace GCT.Causality

open GCT.Branching GCT.Entropy
open scoped BigOperators

/-- The sum of the absolute coefficients of the selector for one bias. -/
noncomputable def biasSelectorCoefficientSum {State : Type u} [Fintype State]
    (bias : State → ℝ) (target : State) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card State), |(biasSelectorPolynomial bias target).coeff k|

/-- Bound one prior mass error from uniform errors in the initial bias moments. -/
theorem abs_binary_prior_mass_sub_le_moment_error {State : Type u} [Fintype State]
    (bias : State → ℝ) (distinct : Function.Injective bias)
    (first second : Distribution (Finset.univ : Finset State)) (target : State) (tolerance : ℝ)
    (errors : ∀ k : ℕ, k < Fintype.card State →
      |expectation first (fun state => bias state ^ k) - expectation second (fun state => bias state ^ k)| ≤ tolerance) :
    |first.mass target - second.mass target| ≤ tolerance * biasSelectorCoefficientSum bias target := by
  rw [binary_prior_mass_sub_eq_sum_moment_differences bias distinct first second target]
  let coefficient := (biasSelectorPolynomial bias target).coeff
  let difference (k : ℕ) := expectation first (fun state => bias state ^ k) -
    expectation second (fun state => bias state ^ k)
  change |∑ k ∈ Finset.range (Fintype.card State), coefficient k * difference k| ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.range (Fintype.card State), |coefficient k * difference k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (Fintype.card State), |coefficient k| * tolerance := by
      apply Finset.sum_le_sum
      intro k included
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (errors k (Finset.mem_range.mp included)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, biasSelectorCoefficientSum, mul_comm]

/-- The stability bound applies to the total prior mass in each attained bias class,
including channels with repeated biases. -/
theorem abs_binary_bias_prior_mass_sub_le_moment_error {High : Type u} [Fintype High]
    (channel : High → BinaryLaw) (first second : Distribution (Finset.univ : Finset High))
    (target : ↥(binaryBiases channel)) (tolerance : ℝ)
    (errors : ∀ k : ℕ, k < (binaryBiases channel).card →
      |expectation first (fun state => (channel state).mass true ^ k) -
        expectation second (fun state => (channel state).mass true ^ k)| ≤ tolerance) :
    |(binaryBiasPrior channel first).mass target - (binaryBiasPrior channel second).mass target| ≤
      tolerance * biasSelectorCoefficientSum Subtype.val target := by
  classical
  have grouped (prior : Distribution (Finset.univ : Finset High)) (k : ℕ) :
      expectation (binaryBiasPrior channel prior) (fun bias => bias.val ^ k) =
        expectation prior (fun state => (channel state).mass true ^ k) :=
    (sum_weighted_by_reading prior (binaryBiasClass channel) (fun bias => bias.val ^ k) Finset.univ
      (fun _ _ => Finset.mem_univ _)).symm
  apply abs_binary_prior_mass_sub_le_moment_error Subtype.val Subtype.val_injective
  intro k included
  rw [grouped first, grouped second]
  exact errors k (Fintype.card_coe (binaryBiases channel) ▸ included)

end GCT.Causality
