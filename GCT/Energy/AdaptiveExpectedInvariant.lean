import GCT.Energy.ExpectedInvariant
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Energy

open GCT.Entropy
open GCT.Causality (pointDistribution point_distribution_mass_self point_distribution_mass_of_ne)
open scoped BigOperators

variable {State : Type u} {Action : Type v} [Fintype State] [Fintype Action]

noncomputable def mixedTransition (transition : Action → State → Distribution (Finset.univ : Finset State))
    (rule : State → Distribution (Finset.univ : Finset Action)) (start : State) :
    Distribution (Finset.univ : Finset State) :=
  mixture (rule start) (fun action => transition action start)

noncomputable def expectedAfterStageRules (transition : Action → State → Distribution (Finset.univ : Finset State))
    (quantity : State → ℝ) (rules : List (State → Distribution (Finset.univ : Finset Action))) (start : State) : ℝ :=
  expectedAfter (mixedTransition transition) quantity rules start

theorem mixed_transition_expectation (transition : Action → State → Distribution (Finset.univ : Finset State))
    (quantity : State → ℝ) (rule : State → Distribution (Finset.univ : Finset Action)) (start : State) :
    (∑ finish, (mixedTransition transition rule start).mass finish * quantity finish) =
      ∑ action, (rule start).mass action * (∑ finish, (transition action start).mass finish * quantity finish) := by
  simp only [mixedTransition, mixture, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mixed_transition_point_rule_mass (transition : Action → State → Distribution (Finset.univ : Finset State))
    (action : Action) (start finish : State) :
    (mixedTransition transition (fun _ => pointDistribution action) start).mass finish =
      (transition action start).mass finish := by
  simp only [mixedTransition, mixture]
  rw [Finset.sum_eq_single_of_mem action (Finset.mem_univ action)]
  · simp only [point_distribution_mass_self, one_mul]
  · intro other _ different
    simp only [point_distribution_mass_of_ne action other different, zero_mul]

theorem expected_after_stage_rules_preserves_iff
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (quantity : State → ℝ) :
    (∀ rules state, expectedAfterStageRules transition quantity rules state = quantity state) ↔
      ∀ action state, ∑ finish, (transition action state).mass finish * quantity finish = quantity state := by
  constructor
  · intro preserves action start
    have conserved : expectedAfter (mixedTransition transition) quantity [fun _ => pointDistribution action] start =
        quantity start := preserves [fun _ => pointDistribution action] start
    simpa only [expected_after_singleton, mixed_transition_point_rule_mass] using conserved
  · intro preserves
    apply (expected_after_preserves_iff (mixedTransition transition) quantity).mpr
    intro rule start
    rw [mixed_transition_expectation]
    simp_rw [preserves _ start]
    rw [← Finset.sum_mul, (rule start).normalized, one_mul]

end GCT.Energy
