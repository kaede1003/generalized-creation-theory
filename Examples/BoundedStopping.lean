import GCT.Time.BoundedStopping
import Examples.ExpectedInvariant

namespace GCT.Examples.BoundedStopping

open GCT.Time GCT.Causality GCT.Entropy
open GCT.Examples.ExpectedInvariant (Stock quantity fairTransition fair_step_preserves_expectation
  fair_positive_exits_change_stock)
open scoped BigOperators

abbrev History := List (Unit × Stock)

noncomputable def fixedAction (_ : History) (_ : Stock) : Distribution (Finset.univ : Finset Unit) :=
  pointDistribution ()

noncomputable def stopAfterZero (history : History) (_ : Stock) : Bool :=
  history.any fun entry => entry.2.val == 0

theorem stop_at_zero_checks_branches_at_different_steps :
    stopAfterZero [] 1 = false ∧
      0 < (fairTransition () 1).mass 0 ∧ stopAfterZero [((), 0)] 0 = true ∧
      0 < (fairTransition () 1).mass 2 ∧ stopAfterZero [((), 2)] 2 = false ∧
      (fairTransition () 2).mass 2 = 1 := by
  obtain ⟨down, _, up, _⟩ := fair_positive_exits_change_stock
  exact ⟨rfl, down, rfl, up, rfl, rfl⟩

theorem stop_at_zero_with_cap_two_preserves_expectation :
    expectedAtBoundedStop fairTransition quantity fixedAction stopAfterZero 2 [] 1 = 1 := by
  rw [(expected_at_bounded_stop_preserves_iff fairTransition quantity).mpr
    fair_step_preserves_expectation fixedAction stopAfterZero 2 [] 1]
  norm_num [quantity, Fin.coe_ofNat_eq_mod]

noncomputable def retrospectiveReading (next : Stock) : ℝ :=
  if next.val = 0 then quantity 1 else quantity next

theorem retrospective_selection_expected_reading :
    (∑ next : Stock, (fairTransition () 1).mass next * retrospectiveReading next) = 3 / 2 := by
  have down : (fairTransition () 1).mass 0 = 1 / 2 := rfl
  have middle : (fairTransition () 1).mass 1 = 0 := rfl
  have up : (fairTransition () 1).mass 2 = 1 / 2 := by
    change 1 - (1 / 2 : ℝ) = 1 / 2
    norm_num
  rw [Fin.sum_univ_three, down, middle, up]
  norm_num [retrospectiveReading, quantity, Fin.coe_ofNat_eq_mod]

theorem no_bounded_stop_attains_retrospective_expectation
    (policy : History → Stock → Distribution (Finset.univ : Finset Unit))
    (stop : History → Stock → Bool) (cap : Nat) (history : History) :
    expectedAtBoundedStop fairTransition quantity policy stop cap history 1 ≠
      ∑ next : Stock, (fairTransition () 1).mass next * retrospectiveReading next := by
  rw [(expected_at_bounded_stop_preserves_iff fairTransition quantity).mpr
    fair_step_preserves_expectation policy stop cap history 1, retrospective_selection_expected_reading]
  norm_num [quantity, Fin.coe_ofNat_eq_mod]

end GCT.Examples.BoundedStopping
