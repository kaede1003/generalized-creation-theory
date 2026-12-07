import VerifiedIdent.Causality.MatchedFeedback

namespace VerifiedIdent.Examples.MatchedFeedback

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Causality.MatchedFeedback VerifiedIdent.Entropy
open MeasureTheory
open scoped BigOperators

noncomputable def fairFirst : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

noncomputable def copyChannel (input : Bool) : BinaryLaw := pointDistribution input

/-- With a fair first bit and a copy channel, the matched arms agree at each time,
    and the probability of two true readings is `1/2` under self-feedback and `1/4` under replay. -/
theorem fair_copy_comparison :
    (∀ first, (∑ next : Bool, (selfJointLaw fairFirst copyChannel).mass (first, next)) = 1 / 2 ∧
      (∑ next : Bool, (matchedJointLaw fairFirst copyChannel).mass (first, next)) = 1 / 2) ∧
    (∀ next, (∑ first : Bool, (selfJointLaw fairFirst copyChannel).mass (first, next)) = 1 / 2 ∧
      (∑ first : Bool, (matchedJointLaw fairFirst copyChannel).mass (first, next)) = 1 / 2) ∧
    (selfJointLaw fairFirst copyChannel).mass (true, true) = 1 / 2 ∧
    (matchedJointLaw fairFirst copyChannel).mass (true, true) = 1 / 4 := by
  have marginals := matched_marginals fairFirst copyChannel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro first
    obtain ⟨feedback, matched⟩ := marginals.1 first
    rw [feedback, matched]
    cases first <;> norm_num [fairFirst, binaryDistribution]
  · intro next
    obtain ⟨feedback, matched⟩ := marginals.2 next
    rw [feedback, matched]
    cases next <;> norm_num [mixture, Fintype.sum_bool, fairFirst, binaryDistribution, copyChannel,
      point_distribution_mass_of_ne]
  · norm_num [selfJointLaw, fairFirst, binaryDistribution, copyChannel]
  · norm_num [matchedJointLaw, prerecordedJointLaw, independentBinaryPair, mixture, Fintype.sum_bool,
      fairFirst, binaryDistribution, copyChannel, point_distribution_mass_of_ne]

/-- The fair hidden-cause model reproduces the full passive joint law, including its extra mass over
    independent replay. Forcing the recorded first bit leaves its second outcome rate unchanged. -/
theorem fair_common_cause_comparison :
    commonCauseJointLaw fairFirst copyChannel = selfJointLaw fairFirst copyChannel ∧
    (commonCauseJointLaw fairFirst copyChannel).mass (true, true) = 1 / 2 ∧
    (forcedFeedbackLaw copyChannel true).mass (true, true) -
      (forcedFeedbackLaw copyChannel false).mass (false, true) = 1 ∧
    (overwrittenCommonCauseLaw fairFirst copyChannel true).mass (true, true) -
      (overwrittenCommonCauseLaw fairFirst copyChannel false).mass (false, true) = 0 := by
  have passive := common_cause_joint_eq_self fairFirst copyChannel
  have forced := forced_feedback_vs_common_cause fairFirst copyChannel
  exact ⟨passive, passive ▸ fair_copy_comparison.2.2.1, by
    rw [forced.1]
    norm_num [copyChannel, point_distribution_mass_of_ne], forced.2⟩

/-- Both runs can start from the same fixed pretrial reading. -/
theorem fair_copy_common_start :
    (fixedStartTrajectoryLaw false (selfJointLaw fairFirst copyChannel)).map (fun path => path 0) =
        Measure.dirac false ∧
    (fixedStartTrajectoryLaw false (matchedJointLaw fairFirst copyChannel)).map (fun path => path 0) =
        Measure.dirac false :=
  ⟨fixed_start_trajectory_zero _ _, fixed_start_trajectory_zero _ _⟩

/-- The prespecified event, read from the normalized complete prefixes. -/
theorem fair_copy_prefix_event :
    ((pathPrefixLaw (fixedStartTrajectoryLaw false (selfJointLaw fairFirst copyChannel)) 2).map
      roundReadouts) {(true, true)} = ENNReal.ofReal (1 / 2) ∧
    ((pathPrefixLaw (fixedStartTrajectoryLaw false (matchedJointLaw fairFirst copyChannel)) 2).map
      roundReadouts) {(true, true)} = ENNReal.ofReal (1 / 4) := by
  rw [fixed_start_prefix_event, fixed_start_prefix_event, fair_copy_comparison.2.2.1,
    fair_copy_comparison.2.2.2]
  exact ⟨rfl, rfl⟩

/-- Using a coordinate of one local state implements both command plans. -/
theorem fair_same_layer_comparison :
    sameLayerJointLaw fairFirst pointDistribution copyChannel = selfJointLaw fairFirst copyChannel ∧
    sameLayerJointLaw fairFirst (fun _ => fairFirst) copyChannel = matchedJointLaw fairFirst copyChannel := by
  constructor
  · rw [same_layer_joint_eq_controlled]
    congr 1
    funext first
    apply distribution_eq_of_mass
    funext outcome
    cases first <;> simp [mixture, Fintype.sum_bool, point_distribution_mass_of_ne]
  · rw [same_layer_joint_eq_controlled]
    rfl

end VerifiedIdent.Examples.MatchedFeedback
