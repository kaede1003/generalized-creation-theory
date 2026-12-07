import VerifiedIdent.Causality.JointExclusionBounds
import Mathlib.Tactic.Linarith

namespace VerifiedIdent.Causality.ThreeArmExclusion

open VerifiedIdent.Entropy VerifiedIdent.Causality.JointExclusionBounds
open scoped BigOperators

variable {Trial : Type u} {trials : Finset Trial}

/-- Some pair of requests has different outlets at the same actual mediator. -/
def threeArmViolation (first second third : Trial → Bool × Bool) (trial : Trial) : Prop :=
  exclusionViolation first second trial ∨ exclusionViolation first third trial ∨
    exclusionViolation second third trial

private theorem violation_of_three_events (first second third : Trial → Bool × Bool)
    (trial : Trial) (agree : (first trial).1 = (first trial).2)
    (falseOutlet : (second trial).2 = false) (thirdCell : third trial = (false, true)) :
    threeArmViolation first second third trial := by
  rcases firstPair : first trial with ⟨firstM, firstY⟩
  rcases secondPair : second trial with ⟨secondM, secondY⟩
  simp only [firstPair] at agree
  simp only [secondPair] at falseOutlet
  subst firstY
  subst secondY
  cases firstM <;> cases secondM <;>
    simp [threeArmViolation, exclusionViolation, firstPair, secondPair, thirdCell]

/-- A three-arm instrumental inequality with an allowance for departures from exclusion. -/
theorem three_arm_event_sum_le_two_add_violation
    (law : Distribution trials) (first second third : Trial → Bool × Bool) :
    predicateProbability law (fun t => (first t).1 = (first t).2) +
        predicateProbability law (fun t => (second t).2 = false) +
        predicateProbability law (fun t => third t = (false, true)) ≤
      2 + predicateProbability law (threeArmViolation first second third) := by
  classical
  simp only [predicate_probability_eq_sum_ite, show (2 : ℝ) = 1 + 1 by norm_num,
    ← law.normalized, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun trial included => ?_
  have hmass := law.nonnegative trial included
  by_cases h' : threeArmViolation first second third trial
  · by_cases h0 : (first trial).1 = (first trial).2 <;>
      by_cases h1 : (second trial).2 = false <;>
      by_cases h2 : third trial = (false, true) <;> simp [h', h0, h1, h2] <;> linarith
  · by_cases h0 : (first trial).1 = (first trial).2 <;>
      by_cases h1 : (second trial).2 = false <;>
      by_cases h2 : third trial = (false, true)
    · exact (h' (violation_of_three_events first second third trial h0 h1 h2)).elim
    all_goals simp [h', h0, h1, h2] <;> linarith

end VerifiedIdent.Causality.ThreeArmExclusion
