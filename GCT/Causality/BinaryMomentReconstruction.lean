import GCT.Causality.BiasSelectorPolynomial
import GCT.Entropy.Expectation

namespace GCT.Causality

open GCT.Entropy Polynomial
open scoped BigOperators

/-- A coordinate difference of two priors is a linear combination of their moment differences. -/
theorem binary_prior_mass_sub_eq_sum_moment_differences {State : Type u} [Fintype State]
    (bias : State → ℝ) (distinct : Function.Injective bias)
    (first second : Distribution (Finset.univ : Finset State)) (target : State) :
    first.mass target - second.mass target =
      ∑ k ∈ Finset.range (Fintype.card State), (biasSelectorPolynomial bias target).coeff k *
        (expectation first (fun state => bias state ^ k) -
          expectation second (fun state => bias state ^ k)) := by
  classical
  calc
    first.mass target - second.mass target =
        ∑ state, (first.mass state - second.mass state) *
          (biasSelectorPolynomial bias target).eval (bias state) := by
      rw [Finset.sum_eq_single_of_mem target (Finset.mem_univ target),
        bias_selector_eval_self bias distinct, mul_one]
      intro state _ different
      rw [bias_selector_eval_of_ne bias target state different, mul_zero]
    _ = ∑ k ∈ Finset.range (Fintype.card State), (biasSelectorPolynomial bias target).coeff k *
        (expectation first (fun state => bias state ^ k) -
          expectation second (fun state => bias state ^ k)) := by
      simp only [← sum_weighted_mass_difference,
        eval_eq_sum_range' (bias_selector_natDegree_lt_card bias target), Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro state _
      ac_rfl

end GCT.Causality
