import GCT.Energy.ExpectedInvariant

namespace GCT.Examples.ExpectedInvariant

open GCT.Energy GCT.Entropy
open scoped BigOperators

abbrev Stock := Fin 3

noncomputable def quantity (stock : Stock) : ℝ := stock.val

private noncomputable def stockWeight (down : ℝ) (start finish : Stock) : ℝ :=
  if start.val = 1 then
    if finish.val = 0 then down else if finish.val = 2 then 1 - down else 0
  else if finish = start then 1 else 0

private noncomputable def stockKernel (down : ℝ) (nonnegative : 0 ≤ down) (atMostOne : down ≤ 1)
    (_ : Unit) (start : Stock) : Distribution (Finset.univ : Finset Stock) where
  mass := stockWeight down start
  nonnegative := by
    intro finish _
    unfold stockWeight
    split_ifs <;> norm_num [nonnegative, sub_nonneg.mpr atMostOne]
  normalized := by
    by_cases middle : start.val = 1
    · rw [Fin.sum_univ_three]
      simp [stockWeight, middle, Fin.coe_ofNat_eq_mod]
    · simp [stockWeight, middle]

noncomputable def fairTransition : Unit → Stock → Distribution (Finset.univ : Finset Stock) :=
  stockKernel (1 / 2) (by norm_num) (by norm_num)

noncomputable def biasedTransition : Unit → Stock → Distribution (Finset.univ : Finset Stock) :=
  stockKernel (1 / 4) (by norm_num) (by norm_num)

theorem fair_step_preserves_expectation (action : Unit) (start : Stock) :
    (∑ finish : Stock, (fairTransition action start).mass finish * quantity finish) = quantity start := by
  by_cases middle : start.val = 1
  · rw [Fin.sum_univ_three]
    norm_num [fairTransition, stockKernel, stockWeight, middle, quantity, Fin.coe_ofNat_eq_mod]
  · simp [fairTransition, stockKernel, stockWeight, middle, ite_mul]

theorem fair_schedules_preserve_expectation (actions : List Unit) (start : Stock) :
    expectedAfter fairTransition quantity actions start = quantity start :=
  (expected_after_preserves_iff fairTransition quantity).mpr fair_step_preserves_expectation actions start

theorem fair_positive_exits_change_stock :
    0 < (fairTransition () (1 : Stock)).mass 0 ∧ quantity 0 ≠ quantity 1 ∧
      0 < (fairTransition () (1 : Stock)).mass 2 ∧ quantity 2 ≠ quantity 1 := by
  norm_num [fairTransition, stockKernel, stockWeight, quantity, Fin.coe_ofNat_eq_mod]

theorem fair_and_biased_have_same_positive_support (action : Unit) (start finish : Stock) :
    0 < (fairTransition action start).mass finish ↔ 0 < (biasedTransition action start).mass finish := by
  change 0 < stockWeight (1 / 2) start finish ↔ 0 < stockWeight (1 / 4) start finish
  unfold stockWeight
  split_ifs <;> norm_num

theorem biased_one_step_expected_stock : expectedAfter biasedTransition quantity [()] 1 = 3 / 2 := by
  rw [expected_after_singleton, Fin.sum_univ_three]
  norm_num [biasedTransition, stockKernel, stockWeight, quantity, Fin.coe_ofNat_eq_mod]

theorem biased_one_step_changes_expectation : expectedAfter biasedTransition quantity [()] 1 ≠ quantity 1 := by
  rw [biased_one_step_expected_stock]
  norm_num [quantity, Fin.coe_ofNat_eq_mod]

theorem fair_one_step_expected_square_at_center :
    expectedAfter fairTransition (fun stock => quantity stock ^ 2) [()] 1 = 2 := by
  rw [expected_after_singleton, Fin.sum_univ_three]
  norm_num [fairTransition, stockKernel, stockWeight, quantity, Fin.coe_ofNat_eq_mod]

noncomputable def secondMomentOnlyTransition : Unit → Stock → Distribution (Finset.univ : Finset Stock) :=
  stockKernel (3 / 4) (by norm_num) (by norm_num)

theorem second_moment_only_schedules_preserve_square (actions : List Unit) (start : Stock) :
    expectedAfter secondMomentOnlyTransition (fun stock => quantity stock ^ 2) actions start =
      quantity start ^ 2 := by
  refine (expected_after_preserves_iff secondMomentOnlyTransition (fun stock => quantity stock ^ 2)).mpr
    ?_ actions start
  intro action state
  by_cases middle : state.val = 1
  · rw [Fin.sum_univ_three]
    norm_num [secondMomentOnlyTransition, stockKernel, stockWeight, middle, quantity, Fin.coe_ofNat_eq_mod]
  · simp [secondMomentOnlyTransition, stockKernel, stockWeight, middle, ite_mul]

theorem second_moment_only_one_step_expected_stock :
    expectedAfter secondMomentOnlyTransition quantity [()] 1 = 1 / 2 := by
  rw [expected_after_singleton, Fin.sum_univ_three]
  norm_num [secondMomentOnlyTransition, stockKernel, stockWeight, quantity, Fin.coe_ofNat_eq_mod]

theorem second_moment_only_positive_exit_changes_stock :
    0 < (secondMomentOnlyTransition () (1 : Stock)).mass 0 ∧ quantity 0 ≠ quantity 1 := by
  norm_num [secondMomentOnlyTransition, stockKernel, stockWeight, quantity, Fin.coe_ofNat_eq_mod]

end GCT.Examples.ExpectedInvariant
