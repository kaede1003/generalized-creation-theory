import GCT.Time.BoundedStopping

namespace GCT.Energy

open GCT.Entropy
open GCT.Time (expectedAtBoundedStop)
open GCT.Causality (pointDistribution point_distribution_mass_self point_distribution_mass_of_ne)
open scoped BigOperators

variable {State : Type u} {Action : Type v} [Fintype State] [Fintype Action]

/-- Expected signed flux accumulated after the supplied history and before stopping. -/
noncomputable def expectedBoundaryFluxAtBoundedStop
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → ℝ)
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) : Nat → List (Action × State) → State → ℝ
  | 0, _, _ => 0
  | cap + 1, history, start =>
    if stop history start then 0
    else
      ∑ action, (policy history start).mass action *
        (∑ finish, (transition action start).mass finish *
          (flux action start finish +
            expectedBoundaryFluxAtBoundedStop transition flux policy stop cap
              (history ++ [(action, finish)]) finish))

theorem expected_boundary_flux_at_bounded_stop_zero
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) (cap : Nat)
    (history : List (Action × State)) (start : State) :
    expectedBoundaryFluxAtBoundedStop transition (fun _ _ _ => 0) policy stop cap history start = 0 := by
  induction cap generalizing history start with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop history start = true
    · simp [expectedBoundaryFluxAtBoundedStop, stopped]
    · simp [expectedBoundaryFluxAtBoundedStop, stopped, ih]

theorem expected_bounded_stop_balance_iff
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (stock : State → ℝ) (flux : Action → State → State → ℝ) :
    (∀ policy stop cap history start,
      expectedAtBoundedStop transition stock policy stop cap history start =
        stock start + expectedBoundaryFluxAtBoundedStop transition flux policy stop cap history start) ↔
    ∀ action start,
      (∑ finish, (transition action start).mass finish * stock finish) =
        stock start + ∑ finish, (transition action start).mass finish * flux action start finish := by
  constructor
  · intro balances action start
    have pointSum (value : Action → ℝ) :
        (∑ chosen, (pointDistribution action).mass chosen * value chosen) = value action := by
      rw [Finset.sum_eq_single_of_mem action (Finset.mem_univ action)]
      · simp only [point_distribution_mass_self, one_mul]
      · intro other _ different
        simp only [point_distribution_mass_of_ne action other different, zero_mul]
    simpa [expectedAtBoundedStop, expectedBoundaryFluxAtBoundedStop, pointSum] using
      balances (fun _ _ => pointDistribution action) (fun _ _ => false) 1 [] start
  · intro balances policy stop cap history start
    induction cap generalizing history start with
    | zero => simp [expectedAtBoundedStop, expectedBoundaryFluxAtBoundedStop]
    | succ cap ih =>
      by_cases stopped : stop history start = true
      · simp [expectedAtBoundedStop, expectedBoundaryFluxAtBoundedStop, stopped]
      · simp only [expectedAtBoundedStop, expectedBoundaryFluxAtBoundedStop, if_neg stopped]
        calc
          _ = ∑ action, (policy history start).mass action *
              (stock start + ∑ finish, (transition action start).mass finish *
                (flux action start finish + expectedBoundaryFluxAtBoundedStop transition flux policy stop cap
                  (history ++ [(action, finish)]) finish)) := by
            apply Finset.sum_congr rfl
            intro action _
            congr 1
            simp only [ih, mul_add, Finset.sum_add_distrib, balances, add_assoc]
          _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib]
            rw [← Finset.sum_mul, (policy history start).normalized, one_mul]

theorem expected_bounded_stop_balance_of_positive_support
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (stock : State → ℝ) (flux : Action → State → State → ℝ)
    (balances : ∀ action start finish, 0 < (transition action start).mass finish →
      stock finish = stock start + flux action start finish) :
    ∀ policy stop cap history start,
      expectedAtBoundedStop transition stock policy stop cap history start =
        stock start + expectedBoundaryFluxAtBoundedStop transition flux policy stop cap history start := by
  apply (expected_bounded_stop_balance_iff transition stock flux).mpr
  intro action start
  let weights := transition action start
  calc
    (∑ finish, weights.mass finish * stock finish) =
        ∑ finish, weights.mass finish * (stock start + flux action start finish) := by
      apply Finset.sum_congr rfl
      intro finish listed
      by_cases positive : 0 < weights.mass finish
      · rw [balances action start finish positive]
      · have zero : weights.mass finish = 0 :=
          le_antisymm (le_of_not_gt positive) (weights.nonnegative finish listed)
        simp [zero]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun finish _ => mul_add (weights.mass finish) _ _),
        Finset.sum_add_distrib, ← Finset.sum_mul, weights.normalized, one_mul]

end GCT.Energy
