import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

namespace GCT.Causality

open Polynomial
open scoped BigOperators

/-- The top coefficient of the probability polynomial of a binary word has absolute value one. -/
theorem binary_word_mass_eq_sum_powers_with_top_abs_one {reads : ℕ} (word : Fin reads → Bool) :
    ∃ coefficient : ℕ → ℝ,
      (∀ bias : ℝ, (∏ index, if word index then bias else 1 - bias) =
        ∑ degree ∈ Finset.range (reads + 1), coefficient degree * bias ^ degree) ∧
      |coefficient reads| = 1 := by
  let factor (index : Fin reads) : Polynomial ℝ := if word index then X else 1 - X
  let polynomial := ∏ index, factor index
  have factorDegreeAndLeading (index : Fin reads) :
      (factor index).natDegree = 1 ∧ |(factor index).leadingCoeff| = 1 := by
    unfold factor
    split
    · simp
    · have form : (1 - X : Polynomial ℝ) = -(X - C 1) := by simp
      rw [form, natDegree_neg, natDegree_X_sub_C, leadingCoeff_neg, leadingCoeff_X_sub_C,
        abs_neg, abs_one]
      exact ⟨rfl, rfl⟩
  have nonzero (value : ℝ) (magnitude : |value| = 1) : value ≠ 0 := by
    intro zero
    rw [zero, abs_zero] at magnitude
    exact zero_ne_one magnitude
  have productDegreeAndLeading (indices : Finset (Fin reads)) :
      (∏ index ∈ indices, factor index).natDegree = indices.card ∧
        |(∏ index ∈ indices, factor index).leadingCoeff| = 1 := by
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert index indices fresh smaller =>
      rw [Finset.prod_insert fresh, Finset.card_insert_of_not_mem fresh]
      have head := factorDegreeAndLeading index
      have productNonzero := mul_ne_zero (nonzero _ head.2) (nonzero _ smaller.2)
      constructor
      · rw [natDegree_mul' productNonzero, head.1, smaller.1, Nat.add_comm 1]
      · rw [leadingCoeff_mul' productNonzero, abs_mul, head.2, smaller.2, one_mul]
  have degreeAndLeading : polynomial.natDegree = reads ∧ |polynomial.leadingCoeff| = 1 := by
    simpa only [polynomial, Finset.card_univ, Fintype.card_fin] using
      productDegreeAndLeading (Finset.univ : Finset (Fin reads))
  refine ⟨polynomial.coeff, ?_, ?_⟩
  · intro bias
    calc
      (∏ index, if word index then bias else 1 - bias) = polynomial.eval bias := by
        simp only [polynomial, eval_prod]
        apply Finset.prod_congr rfl
        intro index _
        by_cases bit : word index = true <;> simp [factor, bit]
      _ = _ := eval_eq_sum_range' (Nat.lt_succ_of_le degreeAndLeading.1.le) bias
  · rw [← degreeAndLeading.1, coeff_natDegree]
    exact degreeAndLeading.2

end GCT.Causality
