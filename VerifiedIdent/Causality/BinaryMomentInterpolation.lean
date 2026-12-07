import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

namespace VerifiedIdent.Causality

open Polynomial
open scoped BigOperators

/-- At distinct biases, moments below the number of states determine all signed weights. -/
theorem binary_bias_moments_determine_variation {High : Type u} [Fintype High]
    (bias variation : High → ℝ) (distinct : Function.Injective bias)
    (vanishes : ∀ k : ℕ, k < Fintype.card High → (∑ state, variation state * bias state ^ k) = 0) :
    ∀ state, variation state = 0 := by
  classical
  intro target
  let others := (Finset.univ : Finset High).erase target
  let polynomial : Polynomial ℝ := ∏ state ∈ others, (X - C (bias state))
  have productDegree (states : Finset High) :
      (∏ state ∈ states, (X - C (bias state))).natDegree ≤ states.card := by
    induction states using Finset.induction_on with
    | empty => simp
    | @insert state states fresh smaller =>
      rw [Finset.prod_insert fresh, Finset.card_insert_of_not_mem fresh]
      exact natDegree_mul_le.trans (by
        simpa only [Nat.add_comm 1] using Nat.add_le_add (natDegree_X_sub_C_le (bias state)) smaller)
  have degreeBound : polynomial.natDegree < Fintype.card High :=
    (productDegree others).trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_univ target))
  have evaluate (value : ℝ) :
      polynomial.eval value = ∏ state ∈ others, (value - bias state) := by
    simp [polynomial, eval_prod]
  have atTarget : polynomial.eval (bias target) ≠ 0 := by
    rw [evaluate]
    apply Finset.prod_ne_zero_iff.mpr
    intro state included
    exact sub_ne_zero.mpr (fun same => (Finset.mem_erase.mp included).1 (distinct same).symm)
  have atOther (state : High) (different : state ≠ target) : polynomial.eval (bias state) = 0 := by
    rw [evaluate]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨different, Finset.mem_univ state⟩) (sub_self _)
  have weightedZero : (∑ state, variation state * polynomial.eval (bias state)) = 0 := by
    calc
      _ = ∑ k ∈ Finset.range (Fintype.card High), polynomial.coeff k * (∑ state, variation state * bias state ^ k) := by
        simp only [eval_eq_sum_range' degreeBound, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro state _
        ac_rfl
      _ = 0 := Finset.sum_eq_zero fun k included => by
        rw [vanishes k (Finset.mem_range.mp included), mul_zero]
  rw [Finset.sum_eq_single_of_mem target (Finset.mem_univ target)] at weightedZero
  · exact (mul_eq_zero.mp weightedZero).resolve_right atTarget
  · intro state _ different
    rw [atOther state different, mul_zero]

end VerifiedIdent.Causality
