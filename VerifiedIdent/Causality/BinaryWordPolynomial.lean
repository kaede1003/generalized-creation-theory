import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

namespace VerifiedIdent.Causality

open Polynomial
open scoped BigOperators

/-- The probability product of a binary word uses powers of the bias only up to its length. -/
theorem binary_word_mass_eq_sum_powers {reads : ℕ} (word : Fin reads → Bool) :
    ∃ coefficient : ℕ → ℝ, ∀ bias : ℝ,
      (∏ index, if word index then bias else 1 - bias) =
        ∑ degree ∈ Finset.range (reads + 1), coefficient degree * bias ^ degree := by
  let factor (index : Fin reads) : Polynomial ℝ := if word index then X else 1 - X
  let polynomial := ∏ index, factor index
  have factorDegree (index : Fin reads) : (factor index).natDegree ≤ 1 := by
    unfold factor
    split
    · simp
    · exact (natDegree_sub_le (1 : Polynomial ℝ) X).trans (by simp)
  have productDegree (indices : Finset (Fin reads)) :
      (∏ index ∈ indices, factor index).natDegree ≤ indices.card := by
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert index indices fresh smaller =>
      rw [Finset.prod_insert fresh, Finset.card_insert_of_not_mem fresh]
      exact natDegree_mul_le.trans (by
        simpa only [Nat.add_comm 1] using Nat.add_le_add (factorDegree index) smaller)
  have bounded : polynomial.natDegree ≤ reads := by
    simpa only [polynomial, Finset.card_univ, Fintype.card_fin] using
      productDegree (Finset.univ : Finset (Fin reads))
  refine ⟨polynomial.coeff, ?_⟩
  intro bias
  calc
    (∏ index, if word index then bias else 1 - bias) = polynomial.eval bias := by
      simp only [polynomial, eval_prod]
      apply Finset.prod_congr rfl
      intro index _
      by_cases bit : word index = true <;> simp [factor, bit]
    _ = _ := eval_eq_sum_range' (Nat.lt_succ_of_le bounded) bias

end VerifiedIdent.Causality
