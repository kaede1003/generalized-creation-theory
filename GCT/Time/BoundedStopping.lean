import GCT.Energy.ExpectedInvariant
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Time

open GCT.Entropy
open GCT.Energy (expectedAfter expected_after_preserves_iff)
open GCT.Causality (pointDistribution point_distribution_mass_self point_distribution_mass_of_ne)
open scoped BigOperators

variable {State : Type u} {Action : Type v} [Fintype State] [Fintype Action]

noncomputable def expectedAtBoundedStop (transition : Action → State → Distribution (Finset.univ : Finset State))
    (quantity : State → ℝ)
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) : Nat → List (Action × State) → State → ℝ
  | 0, _, start => quantity start
  | cap + 1, history, start =>
    if stop history start then quantity start
    else
      ∑ action, (policy history start).mass action *
        (∑ finish, (transition action start).mass finish *
          expectedAtBoundedStop transition quantity policy stop cap (history ++ [(action, finish)]) finish)

theorem expected_at_bounded_stop_preserves_of_one_step
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (quantity : State → ℝ)
    (preserves : ∀ action start, ∑ finish, (transition action start).mass finish * quantity finish = quantity start)
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) (cap : Nat) (history : List (Action × State)) (start : State) :
    expectedAtBoundedStop transition quantity policy stop cap history start = quantity start := by
  induction cap generalizing history start with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop history start = true
    · simp [expectedAtBoundedStop, stopped]
    · simp only [expectedAtBoundedStop, if_neg stopped, ih, preserves]
      rw [← Finset.sum_mul, (policy history start).normalized, one_mul]

theorem expected_at_bounded_stop_preserves_iff
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (quantity : State → ℝ) :
    (∀ policy stop cap history start,
      expectedAtBoundedStop transition quantity policy stop cap history start = quantity start) ↔
      ∀ action start, ∑ finish, (transition action start).mass finish * quantity finish = quantity start := by
  constructor
  · intro preserves action start
    have oneDraw : (∑ chosen, (pointDistribution action).mass chosen *
        (∑ finish, (transition chosen start).mass finish * quantity finish)) = quantity start := by
      simpa [expectedAtBoundedStop] using
        preserves (fun _ _ => pointDistribution action) (fun _ _ => false) 1 [] start
    rw [Finset.sum_eq_single_of_mem action (Finset.mem_univ action)] at oneDraw
    · simpa only [point_distribution_mass_self, one_mul] using oneDraw
    · intro other _ different
      simp only [point_distribution_mass_of_ne action other different, zero_mul]
  · intro preserves
    exact expected_at_bounded_stop_preserves_of_one_step transition quantity preserves

theorem expected_at_bounded_stop_preserves_iff_expected_after
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (quantity : State → ℝ) :
    (∀ policy stop cap history start,
      expectedAtBoundedStop transition quantity policy stop cap history start = quantity start) ↔
      ∀ actions start, expectedAfter transition quantity actions start = quantity start :=
  (expected_at_bounded_stop_preserves_iff transition quantity).trans
    (expected_after_preserves_iff transition quantity).symm

end GCT.Time
