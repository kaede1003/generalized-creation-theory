import GCT.Causality.BinaryMomentStability
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.BinaryMomentStability

open GCT.Causality GCT.Entropy Polynomial
open scoped BigOperators

noncomputable def halfBias (state : Bool) : ℝ := if state then 1 / 2 else 0

noncomputable def firstPrior := pointDistribution true

noncomputable def secondPrior := pointDistribution false

private theorem biases_distinct : Function.Injective halfBias := by
  intro first second same
  cases first <;> cases second <;> norm_num [halfBias] at same ⊢

theorem first_moment_error : |expectation firstPrior halfBias - expectation secondPrior halfBias| = 1 / 2 := by
  norm_num [expectation, firstPrior, secondPrior, pointDistribution, halfBias, Fintype.sum_bool]

theorem moment_errors (degree : ℕ) (within : degree < Fintype.card Bool) :
    |expectation firstPrior (fun state => halfBias state ^ degree) -
      expectation secondPrior (fun state => halfBias state ^ degree)| ≤ 1 / 2 := by
  rw [Fintype.card_bool] at within
  interval_cases degree
  · norm_num [expectation, firstPrior, secondPrior, pointDistribution, Fintype.sum_bool]
  · simp only [pow_one, first_moment_error, le_refl]

theorem selector_coefficient_sum : biasSelectorCoefficientSum halfBias true = 2 := by
  let others := @Finset.erase Bool (Classical.decEq Bool) Finset.univ true
  have others_eq : others = {false} := by
    ext state
    cases state <;> simp [others]
  let factorProduct : Polynomial ℝ := ∏ state ∈ others, (X - C (halfBias state))
  have product_eq : factorProduct = X := by simp [factorProduct, others_eq, halfBias]
  have selector : biasSelectorPolynomial halfBias true = C 2 * X := by
    change C (factorProduct.eval (halfBias true))⁻¹ * factorProduct = _
    rw [product_eq]
    norm_num [halfBias]
  rw [biasSelectorCoefficientSum, selector, Fintype.card_bool]
  norm_num [Finset.sum_range_succ, coeff_C_mul, coeff_X]

theorem stability_bound :
    |firstPrior.mass true - secondPrior.mass true| ≤ (1 / 2) * biasSelectorCoefficientSum halfBias true :=
  abs_binary_prior_mass_sub_le_moment_error halfBias biases_distinct firstPrior secondPrior true (1 / 2) moment_errors

theorem error_bound_is_attained :
    |firstPrior.mass true - secondPrior.mass true| = (1 / 2) * biasSelectorCoefficientSum halfBias true := by
  rw [selector_coefficient_sum]
  norm_num [firstPrior, secondPrior]

end GCT.Examples.BinaryMomentStability
