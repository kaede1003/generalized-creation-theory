import VerifiedIdent.Branching.ObservationBayesRisk
import VerifiedIdent.Branching.ObservationDiscrimination

namespace VerifiedIdent.Examples.ObservationBayesRiskBoundary

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

noncomputable def lowerLaw : Distribution (Finset.univ : Finset (Fin 3)) where
  mass outcome := if outcome.val < 2 then 1 / 2 else 0
  nonnegative _ _ := by split <;> norm_num
  normalized := by
    rw [Fin.sum_univ_three]
    change (1 / 2 : ℝ) + 1 / 2 + 0 = 1
    norm_num

noncomputable def higherLaw : Distribution (Finset.univ : Finset (Fin 3)) where
  mass outcome := if outcome.val = 0 then 0 else if outcome.val = 1 then 1 / 4 else 3 / 4
  nonnegative _ _ := by split_ifs <;> norm_num
  normalized := by
    rw [Fin.sum_univ_three]
    change (0 : ℝ) + 1 / 4 + 3 / 4 = 1
    norm_num

def positiveEvent (outcome : Fin 3) : Prop := outcome.val ≠ 0

private theorem excludes_zero : ¬ positiveEvent 0 := fun notZero => notZero rfl
private theorem includes_one : positiveEvent 1 := by change (1 : ℕ) ≠ 0; decide
private theorem includes_two : positiveEvent 2 := by change (2 : ℕ) ≠ 0; decide

theorem midpoint_event_rates :
    predicateProbability lowerLaw positiveEvent = 1 / 2 ∧
      predicateProbability higherLaw positiveEvent = 1 := by
  constructor
  · rw [predicate_probability_eq_sum_ite, Fin.sum_univ_three, if_neg excludes_zero, if_pos includes_one, if_pos includes_two]
    change 0 + (1 / 2 : ℝ) + 0 = 1 / 2
    norm_num
  · rw [predicate_probability_eq_sum_ite, Fin.sum_univ_three, if_neg excludes_zero, if_pos includes_one, if_pos includes_two]
    change (0 : ℝ) + 1 / 4 + 3 / 4 = 1
    norm_num

noncomputable def midpointDecision (outcome : Fin 3) : Distribution (Finset.univ : Finset Bool) := by
  classical
  exact pointDistribution
    (if ChoosesHigherAtMidpoint positiveEvent (1 / 2) 1 (fun _ : Fin 1 => outcome) then true else false)

private theorem one_observation_midpoint_iff (outcome : Fin 3) :
    ChoosesHigherAtMidpoint positiveEvent (1 / 2) 1 (fun _ : Fin 1 => outcome) ↔ positiveEvent outcome := by
  classical
  unfold ChoosesHigherAtMidpoint eventFrequency sampleMean
  rw [Fin.sum_univ_one, Nat.cast_one, div_one]
  by_cases occurs : positiveEvent outcome <;> norm_num [eventIndicator, occurs]

theorem midpoint_average_error :
    averageDecisionError lowerLaw higherLaw midpointDecision = 1 / 4 := by
  have atZero : midpointDecision 0 = pointDistribution false := by
    simp only [midpointDecision, one_observation_midpoint_iff, excludes_zero, if_false]
  have atOne : midpointDecision 1 = pointDistribution true := by
    simp only [midpointDecision, one_observation_midpoint_iff, includes_one, if_true]
  have atTwo : midpointDecision 2 = pointDistribution true := by
    simp only [midpointDecision, one_observation_midpoint_iff, includes_two, if_true]
  simp only [averageDecisionError, mixture, Fin.sum_univ_three, atZero, atOne, atTwo,
    point_distribution_mass_self, point_distribution_mass_of_ne false true (by decide),
    point_distribution_mass_of_ne true false (by decide)]
  change (((1 / 2 : ℝ) * 0 + (1 / 2) * 1 + 0 * 1) + (0 * 1 + (1 / 4) * 0 + (3 / 4) * 0)) / 2 = 1 / 4
  norm_num

theorem midpoint_rule_can_be_suboptimal :
    averageDecisionError lowerLaw higherLaw (likelihoodDecision lowerLaw higherLaw) = 1 / 8 ∧
      averageDecisionError lowerLaw higherLaw midpointDecision = 1 / 4 := by
  refine ⟨?_, midpoint_average_error⟩
  rw [optimal_likelihood_decision_error_eq, total_variation_eq_one_sub_sum_min_mass, Fin.sum_univ_three]
  change (1 - (1 - (min (1 / 2 : ℝ) 0 + min (1 / 2) (1 / 4) + min 0 (3 / 4)))) / 2 = 1 / 8
  norm_num [min_eq_left, min_eq_right]

theorem disjoint_point_likelihood_error_zero :
    averageDecisionError (pointDistribution false) (pointDistribution true)
      (likelihoodDecision (pointDistribution false) (pointDistribution true)) = 0 := by
  rw [optimal_likelihood_decision_error_eq, total_variation_eq_one_sub_sum_min_mass, Fintype.sum_bool,
    point_distribution_mass_self, point_distribution_mass_self,
    point_distribution_mass_of_ne false true (by decide), point_distribution_mass_of_ne true false (by decide)]
  norm_num

theorem identical_point_laws_force_half_error (decision : Bool → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError (pointDistribution false) (pointDistribution false) decision = 1 / 2 := by
  unfold averageDecisionError
  rw [← Fintype.sum_bool, Distribution.normalized]

end VerifiedIdent.Examples.ObservationBayesRiskBoundary
