import GCT.Energy.BoundedFlux
import Examples.BoundedStopping

namespace GCT.Examples.BoundedFlux

open GCT.Energy GCT.Entropy GCT.Time
open GCT.Causality (point_distribution_mass_self)
open GCT.Examples.BoundedStopping (History fixedAction stopAfterZero)
open GCT.Examples.ExpectedInvariant (Stock quantity fairTransition biasedTransition
  fair_step_preserves_expectation fair_positive_exits_change_stock biased_one_step_changes_expectation)
open scoped BigOperators

noncomputable def signedBoundaryFlux (_ : Unit) (start finish : Stock) : ℝ :=
  if start.val = 1 then if finish.val = 0 then -1 else if finish.val = 2 then 1 else 0 else 0

private theorem biased_positive_transitions_balance (action : Unit) (start finish : Stock)
    (positive : 0 < (biasedTransition action start).mass finish) :
    quantity finish = quantity start + signedBoundaryFlux action start finish := by
  fin_cases start <;> fin_cases finish
  all_goals first
    | change 0 < (0 : ℝ) at positive
      exact (lt_irrefl _ positive).elim
    | norm_num [signedBoundaryFlux, quantity, Fin.coe_ofNat_eq_mod]

theorem biased_stopping_ledger :
    expectedBoundaryFluxAtBoundedStop biasedTransition signedBoundaryFlux fixedAction stopAfterZero 2 [] 1 =
      1 / 2 ∧ expectedAtBoundedStop biasedTransition quantity fixedAction stopAfterZero 2 [] 1 = 3 / 2 := by
  have down : (biasedTransition () 1).mass 0 = 1 / 4 := rfl
  have middle : (biasedTransition () 1).mass 1 = 0 := rfl
  have up : (biasedTransition () 1).mass 2 = 3 / 4 := by
    change 1 - (1 / 4 : ℝ) = 3 / 4
    norm_num
  have startContinues : stopAfterZero [] 1 = false := rfl
  have downStops : stopAfterZero [((), 0)] 0 = true := rfl
  have upContinues : stopAfterZero [((), 2)] 2 = false := rfl
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  have flux : expectedBoundaryFluxAtBoundedStop biasedTransition signedBoundaryFlux fixedAction stopAfterZero 2 [] 1 =
      1 / 2 := by
    norm_num [expectedBoundaryFluxAtBoundedStop, fixedAction, Fintype.sum_unique, Fin.sum_univ_three,
      startContinues, downStops, upContinues, down, middle, up, signedBoundaryFlux, Fin.coe_ofNat_eq_mod,
      twoNonzero]
  refine ⟨flux, ?_⟩
  rw [expected_bounded_stop_balance_of_positive_support biasedTransition quantity signedBoundaryFlux
    biased_positive_transitions_balance fixedAction stopAfterZero 2 [] 1, flux]
  norm_num [quantity, Fin.coe_ofNat_eq_mod]

theorem fair_stopping_ledger_with_zero_flux
    (policy : History → Stock → Distribution (Finset.univ : Finset Unit))
    (stop : History → Stock → Bool) (cap : Nat) (history : History) (start : Stock) :
    expectedAtBoundedStop fairTransition quantity policy stop cap history start =
      quantity start +
        expectedBoundaryFluxAtBoundedStop fairTransition (fun _ _ _ => 0) policy stop cap history start := by
  apply (expected_bounded_stop_balance_iff fairTransition quantity (fun _ _ _ => 0)).mpr ?_
    policy stop cap history start
  simpa using fair_step_preserves_expectation

theorem fair_zero_flux_misses_both_positive_exits :
    0 < (fairTransition () (1 : Stock)).mass 0 ∧ quantity 0 - quantity 1 = -1 ∧
      0 < (fairTransition () (1 : Stock)).mass 2 ∧ quantity 2 - quantity 1 = 1 := by
  obtain ⟨down, _, up, _⟩ := fair_positive_exits_change_stock
  refine ⟨down, ?_, up, ?_⟩ <;> norm_num [quantity, Fin.coe_ofNat_eq_mod]

theorem biased_stopping_ledger_fails_with_zero_flux :
    expectedAtBoundedStop biasedTransition quantity fixedAction (fun _ _ => false) 1 [] 1 ≠
      quantity 1 +
        expectedBoundaryFluxAtBoundedStop biasedTransition (fun _ _ _ => 0) fixedAction
          (fun _ _ => false) 1 [] 1 := by
  rw [expected_boundary_flux_at_bounded_stop_zero, add_zero]
  simpa [expectedAtBoundedStop, fixedAction, Fintype.sum_unique, expected_after_singleton] using
    biased_one_step_changes_expectation

end GCT.Examples.BoundedFlux
