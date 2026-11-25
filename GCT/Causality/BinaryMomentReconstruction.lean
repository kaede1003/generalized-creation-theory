import GCT.Causality.BiasSelectorPolynomial
import GCT.Entropy.Expectation

namespace GCT.Causality

open GCT.Entropy Polynomial
open scoped BigOperators

/-- Apply one bias selector to a vector of moments, which may be estimated from data. -/
noncomputable def momentMassEstimate {State : Type u} [Fintype State]
    (bias : State → ℝ) (moments : ℕ → ℝ) (target : State) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card State), (biasSelectorPolynomial bias target).coeff k * moments k

theorem mass_eq_moment_mass_estimate {State : Type u} [Fintype State]
    (bias : State → ℝ) (distinct : Function.Injective bias)
    (prior : Distribution (Finset.univ : Finset State)) (target : State) :
    prior.mass target = momentMassEstimate bias (fun k => expectation prior (fun state => bias state ^ k)) target := by
  classical
  calc
    prior.mass target = ∑ state, prior.mass state * (biasSelectorPolynomial bias target).eval (bias state) := by
      rw [Finset.sum_eq_single_of_mem target (Finset.mem_univ target),
        bias_selector_eval_self bias distinct, mul_one]
      intro state _ different
      rw [bias_selector_eval_of_ne bias target state different, mul_zero]
    _ = _ := by
      simp only [momentMassEstimate, expectation,
        eval_eq_sum_range' (bias_selector_natDegree_lt_card bias target), Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro state _
      ac_rfl

/-- A coordinate difference of two priors is a linear combination of their moment differences. -/
theorem binary_prior_mass_sub_eq_sum_moment_differences {State : Type u} [Fintype State]
    (bias : State → ℝ) (distinct : Function.Injective bias)
    (first second : Distribution (Finset.univ : Finset State)) (target : State) :
    first.mass target - second.mass target =
      ∑ k ∈ Finset.range (Fintype.card State), (biasSelectorPolynomial bias target).coeff k *
        (expectation first (fun state => bias state ^ k) -
          expectation second (fun state => bias state ^ k)) := by
  rw [mass_eq_moment_mass_estimate bias distinct first target, mass_eq_moment_mass_estimate bias distinct second target]
  simp only [momentMassEstimate, mul_sub, Finset.sum_sub_distrib]

end GCT.Causality
