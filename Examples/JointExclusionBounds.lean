import VerifiedIdent.Causality.JointExclusionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace VerifiedIdent.Examples.JointExclusionBounds

open VerifiedIdent.Entropy VerifiedIdent.Causality.JointExclusionBounds
open scoped BigOperators

abbrev Trial := Bool × Bool

noncomputable def quarters : Distribution (Finset.univ : Finset Trial) where
  mass _ := 1/4
  nonnegative _ _ := by norm_num
  normalized := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

noncomputable def base (trial : Trial) : Bool × Bool :=
  let bit := trial.1 && trial.2
  (bit, bit)

noncomputable def compatibleArm (trial : Trial) : Bool × Bool := (trial.1, trial.1)

noncomputable def incompatibleArm (trial : Trial) : Bool × Bool :=
  if trial.1 = trial.2 then (false, true) else (true, false)

private noncomputable def mediatorRate (read : Trial → Bool × Bool) : ℝ :=
  predicateProbability quarters (fun t => (read t).1 = true)

private noncomputable def outletRate (read : Trial → Bool × Bool) : ℝ :=
  predicateProbability quarters (fun t => (read t).2 = true)

theorem equal_marginal_rates :
    mediatorRate base = 1/4 ∧ outletRate base = 1/4 ∧
    mediatorRate compatibleArm = 1/2 ∧ outletRate compatibleArm = 1/2 ∧
    mediatorRate incompatibleArm = 1/2 ∧ outletRate incompatibleArm = 1/2 := by
  classical
  norm_num [mediatorRate, outletRate, predicate_probability_eq_sum_ite,
    Fintype.sum_prod_type, Fintype.sum_bool, quarters, base, compatibleArm, incompatibleArm]

theorem different_joint_exclusion_mass :
    predicateProbability quarters (exclusionViolation base compatibleArm) = 0 ∧
    predicateProbability quarters (exclusionViolation base incompatibleArm) = 1/4 := by
  classical
  norm_num [predicate_probability_eq_sum_ite, Fintype.sum_prod_type, Fintype.sum_bool,
    quarters, exclusionViolation, base, compatibleArm, incompatibleArm]

theorem quarter_necessary {T : Type*} {trials : Finset T}
    (law : Distribution trials) (first second : T → Bool × Bool)
    (cell₀ : predicateProbability law (fun t => first t = (false, false)) = 3/4)
    (cell₁ : predicateProbability law (fun t => second t = (false, true)) = 1/2) :
    1/4 ≤ predicateProbability law (exclusionViolation first second) := by
  have bound := joint_arm_cells_le_one_add_exclusion_violation law first second false false
  change predicateProbability law (fun t => first t = (false, false)) +
    predicateProbability law (fun t => second t = (false, true)) ≤
      1 + predicateProbability law (exclusionViolation first second) at bound
  rw [cell₀, cell₁] at bound
  linarith

end VerifiedIdent.Examples.JointExclusionBounds
