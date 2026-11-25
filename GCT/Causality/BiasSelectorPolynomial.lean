import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

namespace GCT.Causality

open Polynomial
open scoped BigOperators

variable {State : Type u} [Fintype State]

private noncomputable def biasProduct (bias : State → ℝ) (target : State) : Polynomial ℝ := by
  classical
  exact ∏ state ∈ Finset.univ.erase target, (X - C (bias state))

/-- The Lagrange selector at a target state, normalized at its bias. -/
noncomputable def biasSelectorPolynomial (bias : State → ℝ) (target : State) : Polynomial ℝ :=
  C (((biasProduct bias target).eval (bias target))⁻¹) * biasProduct bias target

theorem bias_selector_natDegree_lt_card (bias : State → ℝ) (target : State) :
    (biasSelectorPolynomial bias target).natDegree < Fintype.card State := by
  classical
  have productDegree (states : Finset State) :
      (∏ state ∈ states, (X - C (bias state))).natDegree ≤ states.card := by
    induction states using Finset.induction_on with
    | empty => simp
    | @insert state states fresh smaller =>
      rw [Finset.prod_insert fresh, Finset.card_insert_of_not_mem fresh]
      exact natDegree_mul_le.trans (by
        simpa only [Nat.add_comm 1] using Nat.add_le_add (natDegree_X_sub_C_le (bias state)) smaller)
  have bounded : (biasProduct bias target).natDegree < Fintype.card State :=
    (productDegree (Finset.univ.erase target)).trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_univ target))
  exact (natDegree_C_mul_le _ _).trans_lt bounded

theorem bias_selector_eval_self (bias : State → ℝ) (distinct : Function.Injective bias) (target : State) :
    (biasSelectorPolynomial bias target).eval (bias target) = 1 := by
  classical
  have nonzero : (biasProduct bias target).eval (bias target) ≠ 0 := by
    simp only [biasProduct, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro state included
    exact sub_ne_zero.mpr (fun same => (Finset.mem_erase.mp included).1 (distinct same).symm)
  rw [biasSelectorPolynomial, eval_mul, eval_C, inv_mul_cancel₀ nonzero]

theorem bias_selector_eval_of_ne (bias : State → ℝ) (target state : State) (different : state ≠ target) :
    (biasSelectorPolynomial bias target).eval (bias state) = 0 := by
  classical
  have zero : (biasProduct bias target).eval (bias state) = 0 := by
    simp only [biasProduct, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨different, Finset.mem_univ state⟩) (sub_self _)
  rw [biasSelectorPolynomial, eval_mul, eval_C, zero, mul_zero]

theorem sum_bias_selector_polynomial_eq_one (bias : State → ℝ) (distinct : Function.Injective bias)
    [Nonempty State] : (∑ target, biasSelectorPolynomial bias target) = 1 := by
  classical
  have sumDegree : (∑ target, biasSelectorPolynomial bias target).natDegree ≤ Fintype.card State - 1 :=
    natDegree_sum_le_of_forall_le _ _ (fun target _ =>
      Nat.le_pred_of_lt (bias_selector_natDegree_lt_card bias target))
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ distinct
  · intro state
    rw [eval_sub, eval_one, eval_finset_sum, Finset.sum_eq_single_of_mem state (Finset.mem_univ state),
      bias_selector_eval_self bias distinct, sub_self]
    intro target _ different
    exact bias_selector_eval_of_ne bias target state different.symm
  · refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact sumDegree.trans_lt (Nat.sub_lt Fintype.card_pos (by decide))
    · rw [natDegree_one]
      exact Fintype.card_pos

end GCT.Causality
