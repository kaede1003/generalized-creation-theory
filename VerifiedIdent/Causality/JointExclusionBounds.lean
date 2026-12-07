import VerifiedIdent.Entropy.PredicateProbability

namespace VerifiedIdent.Causality.JointExclusionBounds

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Trial : Type u} {trials : Finset Trial}

/-- A trial with the same actual mediator and different outlet outcomes across the two arms.
The first component of each arm record is the actual mediator and the second is the outlet. -/
def exclusionViolation (arm0 arm1 : Trial → Bool × Bool) (trial : Trial) : Prop :=
  (arm0 trial).1 = (arm1 trial).1 ∧ (arm0 trial).2 ≠ (arm1 trial).2

/-- Under a common finite trial law, any pair of opposite outlet cells at the same mediator
has total marginal probability at most one plus the mass of exclusion violations. -/
theorem joint_arm_cells_le_one_add_exclusion_violation
    (law : Distribution trials) (arm0 arm1 : Trial → Bool × Bool) (m y : Bool) :
    predicateProbability law (fun trial => arm0 trial = (m, y)) +
        predicateProbability law (fun trial => arm1 trial = (m, !y)) ≤
      1 + predicateProbability law (exclusionViolation arm0 arm1) := by
  classical
  simp only [predicate_probability_eq_sum_ite, ← law.normalized, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun trial included => ?_
  have massNonnegative := law.nonnegative trial included
  have violationMassNonnegative :
      0 ≤ (if exclusionViolation arm0 arm1 trial then law.mass trial else 0) := by
    split
    · exact massNonnegative
    · exact le_rfl
  by_cases first : arm0 trial = (m, y) <;> by_cases second : arm1 trial = (m, !y)
  · have violation : exclusionViolation arm0 arm1 trial := by
      unfold exclusionViolation
      rw [first, second]
      change m = m ∧ y ≠ (!y)
      exact ⟨rfl, by cases y <;> decide⟩
    simp [if_pos first, if_pos second, if_pos violation]
  · simpa only [if_pos first, if_neg second, add_zero] using
      le_add_of_nonneg_right violationMassNonnegative
  · simpa only [if_neg first, if_pos second, zero_add] using
      le_add_of_nonneg_right violationMassNonnegative
  · simpa only [if_neg first, if_neg second, add_zero] using
      add_nonneg massNonnegative violationMassNonnegative

/-- Under a common finite trial law, agreement of the two outlets on every clean trial
bounds the absolute marginal outlet-rate gap by the mass of the exceptional event. -/
theorem abs_outlet_gap_le_exceptional
    (law : Distribution trials) (arm0 arm1 : Trial → Bool × Bool)
    (exceptional : Trial → Prop)
    (agrees : ∀ trial ∈ trials, ¬ exceptional trial → (arm0 trial).2 = (arm1 trial).2) :
    |predicateProbability law (fun trial => (arm1 trial).2 = true) -
      predicateProbability law (fun trial => (arm0 trial).2 = true)| ≤
        predicateProbability law exceptional := by
  classical
  simp only [predicate_probability_eq_sum_ite, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun trial included => ?_)
  have massNonnegative := law.nonnegative trial included
  by_cases contaminated : exceptional trial
  · rw [if_pos contaminated]
    split <;> split <;> simp [abs_of_nonneg massNonnegative, abs_neg, massNonnegative]
  · rw [if_neg contaminated, agrees trial included contaminated, sub_self, abs_zero]

end VerifiedIdent.Causality.JointExclusionBounds
