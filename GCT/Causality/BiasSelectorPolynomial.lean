import Mathlib.Algebra.Polynomial.Degree.Lemmas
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

end GCT.Causality
