import GCT.Causality.BiasProductCoefficientBound
import GCT.Causality.BinaryMomentStability

namespace GCT.Causality

open Polynomial
open scoped BigOperators

/-- The selector coefficient sum is controlled by the separation from its target bias. -/
theorem bias_selector_coefficient_sum_le_gap {State : Type u} [Fintype State]
    (bias : State → ℝ) (target : State) (gap : ℝ) (positive : 0 < gap)
    (bounded : ∀ state, |bias state| ≤ 1)
    (separated : ∀ state, state ≠ target → gap ≤ |bias target - bias state|) :
    biasSelectorCoefficientSum bias target ≤ (2 / gap) ^ (Fintype.card State - 1) := by
  classical
  let others := (Finset.univ : Finset State).erase target
  let numerator : Polynomial ℝ := ∏ state ∈ others, (X - C (bias state))
  have othersCard : others.card = Fintype.card State - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ target)
  have othersCardSucc : others.card + 1 = Fintype.card State :=
    Finset.card_erase_add_one (Finset.mem_univ target)
  have evaluated : numerator.eval (bias target) = ∏ state ∈ others, (bias target - bias state) := by
    simp only [numerator, eval_prod, eval_sub, eval_X, eval_C]
  have denominatorBound : gap ^ others.card ≤ |numerator.eval (bias target)| := by
    rw [evaluated, Finset.abs_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => positive.le)
      (fun state present => separated state (Finset.mem_erase.mp present).1)
  have numeratorBound : (∑ k ∈ Finset.range (others.card + 1), |numerator.coeff k|) ≤ 2 ^ others.card :=
    bias_product_abs_coeff_sum_le_two_pow others bias (fun state _ => bounded state)
  calc
    biasSelectorCoefficientSum bias target =
        (∑ k ∈ Finset.range (others.card + 1), |numerator.coeff k|) / |numerator.eval (bias target)| := by
      change (∑ k ∈ Finset.range (Fintype.card State),
        |(C ((numerator.eval (bias target))⁻¹) * numerator).coeff k|) = _
      rw [← othersCardSucc]
      simp only [coeff_C_mul, abs_mul, abs_inv, ← Finset.mul_sum, div_eq_mul_inv]
      exact mul_comm _ _
    _ ≤ 2 ^ others.card / gap ^ others.card :=
      div_le_div₀ (pow_nonneg (by norm_num) _) numeratorBound (pow_pos positive _) denominatorBound
    _ = _ := by rw [div_pow, othersCard]

end GCT.Causality
