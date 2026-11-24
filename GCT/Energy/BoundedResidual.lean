import GCT.Energy.BoundedFlux
import GCT.Energy.SecondMomentInvariant

namespace GCT.Energy

open GCT.Entropy
open GCT.Time (expected_at_bounded_stop_preserves_of_one_step)
open GCT.Causality (pointDistribution point_distribution_mass_self point_distribution_mass_of_ne)
open scoped BigOperators

variable {State : Type u} {Action : Type v}

def ledgerResidual (stock : State → ℝ) (flux : Action → State → State → ℝ)
    (action : Action) (start finish : State) : ℝ :=
  stock finish - stock start - flux action start finish

theorem ledger_residual_eq_zero_iff (stock : State → ℝ) (flux : Action → State → State → ℝ)
    (action : Action) (start finish : State) :
    ledgerResidual stock flux action start finish = 0 ↔ stock finish = stock start + flux action start finish := by
  rw [ledgerResidual, sub_sub, sub_eq_zero]

variable [Fintype State]

theorem zero_mean_ledger_residual_iff (transition : Action → State → Distribution (Finset.univ : Finset State))
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (action : Action) (start : State) :
    (∑ finish, (transition action start).mass finish * ledgerResidual stock flux action start finish) = 0 ↔
      (∑ finish, (transition action start).mass finish * stock finish) =
        stock start + ∑ finish, (transition action start).mass finish * flux action start finish := by
  simp only [ledgerResidual, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (transition action start).normalized, one_mul]
  rw [sub_sub, sub_eq_zero]

private theorem weighted_sum_zero_of_support (weights : Distribution (Finset.univ : Finset State))
    (value : State → ℝ) (zero : ∀ finish, 0 < weights.mass finish → value finish = 0) :
    (∑ finish, weights.mass finish * value finish) = 0 := by
  apply Finset.sum_eq_zero
  intro finish listed
  by_cases positive : 0 < weights.mass finish
  · simp [zero finish positive]
  · have zeroMass := le_antisymm (le_of_not_gt positive) (weights.nonnegative finish listed)
    simp [zeroMass]

variable [Fintype Action]

/-- Expected square of the carried residual plus all residuals before the bounded stop. -/
noncomputable def expectedSquaredResidualAtBoundedStop
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (residual : Action → State → State → ℝ)
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) : Nat → List (Action × State) → State → ℝ → ℝ
  | 0, _, _, carried => carried ^ 2
  | cap + 1, history, start, carried =>
    if stop history start then carried ^ 2
    else
      ∑ action, (policy history start).mass action *
        (∑ finish, (transition action start).mass finish *
          expectedSquaredResidualAtBoundedStop transition residual policy stop cap
            (history ++ [(action, finish)]) finish (carried + residual action start finish))

theorem expected_squared_residual_at_bounded_stop_congr_on_support
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (first second : Action → State → State → ℝ)
    (agrees : ∀ action start finish, 0 < (transition action start).mass finish →
      first action start finish = second action start finish)
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) (cap : Nat) (history : List (Action × State))
    (start : State) (carried : ℝ) :
    expectedSquaredResidualAtBoundedStop transition first policy stop cap history start carried =
      expectedSquaredResidualAtBoundedStop transition second policy stop cap history start carried := by
  induction cap generalizing history start carried with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop history start = true
    · simp only [expectedSquaredResidualAtBoundedStop, if_pos stopped]
    · simp only [expectedSquaredResidualAtBoundedStop, if_neg stopped]
      apply Finset.sum_congr rfl
      intro action _
      congr 1
      apply Finset.sum_congr rfl
      intro finish listed
      by_cases positive : 0 < (transition action start).mass finish
      · rw [agrees action start finish positive, ih]
      · have zeroMass := le_antisymm (le_of_not_gt positive) ((transition action start).nonnegative finish listed)
        simp only [zeroMass, zero_mul]

theorem expected_squared_residual_at_bounded_stop_eq
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (residual : Action → State → State → ℝ)
    (mean : ∀ action start, (∑ finish, (transition action start).mass finish * residual action start finish) = 0)
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) (cap : Nat) (history : List (Action × State))
    (start : State) (carried : ℝ) :
    expectedSquaredResidualAtBoundedStop transition residual policy stop cap history start carried =
      carried ^ 2 + expectedBoundaryFluxAtBoundedStop transition
        (fun action before after => residual action before after ^ 2) policy stop cap history start := by
  have squaredRow (action : Action) (start : State) (carried : ℝ) :
      (∑ finish, (transition action start).mass finish * (carried + residual action start finish) ^ 2) =
        carried ^ 2 + ∑ finish, (transition action start).mass finish * residual action start finish ^ 2 := by
    have shiftedMean :
        (∑ finish, (transition action start).mass finish * (carried + residual action start finish)) = carried := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, (transition action start).normalized, one_mul, mean, add_zero]
    have variance := second_moment_difference_eq_weighted_square_deviation (transition action start)
      (fun finish => carried + residual action start finish) carried shiftedMean
    simpa only [add_sub_cancel_left] using sub_eq_iff_eq_add'.mp variance
  induction cap generalizing history start carried with
  | zero => simp [expectedSquaredResidualAtBoundedStop, expectedBoundaryFluxAtBoundedStop]
  | succ cap ih =>
    by_cases stopped : stop history start = true
    · simp [expectedSquaredResidualAtBoundedStop, expectedBoundaryFluxAtBoundedStop, stopped]
    · simp only [expectedSquaredResidualAtBoundedStop, expectedBoundaryFluxAtBoundedStop, if_neg stopped]
      calc
        _ = ∑ action, (policy history start).mass action *
            (carried ^ 2 + ∑ finish, (transition action start).mass finish *
              (residual action start finish ^ 2 +
                expectedBoundaryFluxAtBoundedStop transition
                  (fun next before after => residual next before after ^ 2) policy stop cap
                  (history ++ [(action, finish)]) finish)) := by
          apply Finset.sum_congr rfl
          intro action _
          congr 1
          simp only [ih, mul_add, Finset.sum_add_distrib, squaredRow, add_assoc]
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, (policy history start).normalized, one_mul]

theorem expected_squared_residual_at_bounded_stop_zero_iff
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (residual : Action → State → State → ℝ) :
    (∀ policy stop cap history start,
      expectedSquaredResidualAtBoundedStop transition residual policy stop cap history start 0 = 0) ↔
    ∀ action start finish, 0 < (transition action start).mass finish → residual action start finish = 0 := by
  constructor
  · intro vanishes action start finish positive
    have oneDraw : (∑ chosen, (pointDistribution action).mass chosen *
        (∑ next, (transition chosen start).mass next * residual chosen start next ^ 2)) = 0 := by
      simpa [expectedSquaredResidualAtBoundedStop] using
        vanishes (fun _ _ => pointDistribution action) (fun _ _ => false) 1 [] start
    rw [Finset.sum_eq_single_of_mem action (Finset.mem_univ action)] at oneDraw
    · simp only [point_distribution_mass_self, one_mul] at oneDraw
      have nonnegative (next : State) (listed : next ∈ (Finset.univ : Finset State)) :
          0 ≤ (transition action start).mass next * residual action start next ^ 2 :=
        mul_nonneg ((transition action start).nonnegative next listed) (sq_nonneg _)
      have termZero := (Finset.sum_eq_zero_iff_of_nonneg nonnegative).mp oneDraw finish (Finset.mem_univ finish)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp termZero).resolve_left (ne_of_gt positive))
    · intro other _ different
      simp only [point_distribution_mass_of_ne action other different, zero_mul]
  · intro vanishes policy stop cap history start
    have mean action start := weighted_sum_zero_of_support (transition action start) (residual action start)
      (vanishes action start)
    have squareMean action start := weighted_sum_zero_of_support (transition action start)
      (fun finish => residual action start finish ^ 2) (fun finish positive => by simp [vanishes action start finish positive])
    have fluxZero : expectedBoundaryFluxAtBoundedStop transition
        (fun action before after => residual action before after ^ 2) policy stop cap history start = 0 := by
      have balance := (expected_bounded_stop_balance_iff transition (fun _ => 0)
        (fun action before after => residual action before after ^ 2)).mpr (by simp [squareMean])
        policy stop cap history start
      rw [expected_at_bounded_stop_preserves_of_one_step transition (fun _ => 0) (by simp), zero_add] at balance
      exact balance.symm
    simp [expected_squared_residual_at_bounded_stop_eq transition residual mean, fluxZero]

end GCT.Energy
