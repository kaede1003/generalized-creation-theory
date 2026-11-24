import GCT.Energy.BoundedResidual
import Examples.BoundedFlux

namespace GCT.Examples.BoundedResidual

open GCT.Energy GCT.Entropy
open GCT.Causality (pointDistribution point_distribution_mass_self point_distribution_mass_of_ne)
open GCT.Examples.BoundedStopping (History fixedAction stopAfterZero)
open GCT.Examples.BoundedFlux (signedBoundaryFlux biased_positive_transitions_balance)
open GCT.Examples.ExpectedInvariant (Stock quantity fairTransition fair_step_preserves_expectation biasedTransition)
open scoped BigOperators

noncomputable def fairEveryStep (action : Unit) (_ : Stock) : Distribution (Finset.univ : Finset Stock) :=
  fairTransition action 1

noncomputable def fairResidual : Unit → Stock → Stock → ℝ :=
  ledgerResidual (fun _ => 0) (fun _ _ finish => 1 - quantity finish)

theorem fair_residual_has_zero_mean (action : Unit) (start : Stock) :
    (∑ finish, (fairEveryStep action start).mass finish * fairResidual action start finish) = 0 := by
  have center : quantity 1 = 1 := by norm_num [quantity, Fin.coe_ofNat_eq_mod]
  simp only [fairEveryStep, fairResidual, ledgerResidual, sub_self, zero_sub, neg_sub, mul_sub, mul_one,
    Finset.sum_sub_distrib]
  rw [fair_step_preserves_expectation, center, (fairTransition action 1).normalized, sub_self]

theorem fair_two_draws_stopped_at_zero :
    expectedSquaredResidualAtBoundedStop fairEveryStep fairResidual fixedAction stopAfterZero 2 [] 1 0 = 3 / 2 ∧
      expectedBoundaryFluxAtBoundedStop fairEveryStep
        (fun action start finish => fairResidual action start finish ^ 2) fixedAction stopAfterZero 2 [] 1 = 3 / 2 := by
  have down : (fairTransition () 1).mass 0 = 1 / 2 := rfl
  have middle : (fairTransition () 1).mass 1 = 0 := rfl
  have up : (fairTransition () 1).mass 2 = 1 / 2 := by
    change 1 - (1 / 2 : ℝ) = 1 / 2
    norm_num
  have startContinues : stopAfterZero [] 1 = false := rfl
  have downStops : stopAfterZero [((), 0)] 0 = true := rfl
  have upContinues : stopAfterZero [((), 2)] 2 = false := rfl
  have squares : expectedBoundaryFluxAtBoundedStop fairEveryStep
      (fun action start finish => fairResidual action start finish ^ 2) fixedAction stopAfterZero 2 [] 1 = 3 / 2 := by
    norm_num [expectedBoundaryFluxAtBoundedStop, fixedAction, fairEveryStep, fairResidual, ledgerResidual,
      Fintype.sum_unique, Fin.sum_univ_three, startContinues, downStops, upContinues,
      down, middle, up, quantity, Fin.coe_ofNat_eq_mod]
  refine ⟨?_, squares⟩
  rw [expected_squared_residual_at_bounded_stop_eq fairEveryStep fairResidual fair_residual_has_zero_mean, squares]
  norm_num

theorem biased_balanced_ledger_has_zero_squared_residual
    (policy : History → Stock → Distribution (Finset.univ : Finset Unit))
    (stop : History → Stock → Bool) (cap : Nat) (history : History) (start : Stock) :
    expectedSquaredResidualAtBoundedStop biasedTransition (ledgerResidual quantity signedBoundaryFlux)
      policy stop cap history start 0 = 0 := by
  apply (expected_squared_residual_at_bounded_stop_zero_iff biasedTransition
    (ledgerResidual quantity signedBoundaryFlux)).mpr ?_ policy stop cap history start
  intro action before after positive
  exact (ledger_residual_eq_zero_iff quantity signedBoundaryFlux action before after).mpr
    (biased_positive_transitions_balance action before after positive)

private noncomputable def rise (_ : Unit) (start : Stock) : Distribution (Finset.univ : Finset Stock) :=
  pointDistribution (if start.val = 0 then 1 else 2)

private theorem point_stock_sum (chosen : Stock) (value : Stock → ℝ) :
    (∑ finish, (pointDistribution chosen).mass finish * value finish) = value chosen := by
  rw [Finset.sum_eq_single_of_mem chosen (Finset.mem_univ chosen)]
  · simp only [point_distribution_mass_self, one_mul]
  · intro other _ different
    simp only [point_distribution_mass_of_ne chosen other different, zero_mul]

private noncomputable def peak (state : Stock) : ℝ :=
  if state.val = 1 then 1 else 0

theorem two_step_residuals_without_mean_balance :
    let sameSign := ledgerResidual (Action := Unit) quantity (fun _ _ _ => 0)
    let oppositeSigns := ledgerResidual (Action := Unit) peak (fun _ _ _ => 0)
    let neverStop := fun (_ : List (Unit × Stock)) (_ : Stock) => false
    (expectedSquaredResidualAtBoundedStop rise sameSign fixedAction neverStop 2 [] 0 0 = 4 ∧
      expectedBoundaryFluxAtBoundedStop rise (fun a s t => sameSign a s t ^ 2) fixedAction neverStop 2 [] 0 = 2) ∧
    (expectedSquaredResidualAtBoundedStop rise oppositeSigns fixedAction neverStop 2 [] 0 0 = 0 ∧
      expectedBoundaryFluxAtBoundedStop rise
        (fun a s t => oppositeSigns a s t ^ 2) fixedAction neverStop 2 [] 0 = 2) := by
  simp only [expectedSquaredResidualAtBoundedStop, expectedBoundaryFluxAtBoundedStop, Bool.false_eq_true,
    if_false, Fintype.sum_unique, fixedAction, point_distribution_mass_self, one_mul, rise, point_stock_sum]
  norm_num [ledgerResidual, quantity, peak, Fin.coe_ofNat_eq_mod]

end GCT.Examples.BoundedResidual
