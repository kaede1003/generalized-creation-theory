import Examples.IntegratedGeneration
import GCT.Energy.ExpectedInvariant

namespace GCT.Examples.IntegratedGenerationBoundary

open GCT.Branching GCT.Causality GCT.Energy GCT.Entropy
open GCT.Examples.Integrated (model)
open GCT.Examples.IntegratedGeneration

abbrev View := Bool × Bool

noncomputable def initial : model.State := ⟨(false, false, true), True.intro⟩

private abbrev leftTrace : List (Bool × View) := [(true, (false, true)), (false, (true, false))]

theorem deterministic_and_stochastic_left_trace_probabilities :
    traceProbability (deterministicTransition model) leftView initial leftTrace = 1 ∧
      traceProbability stochasticTransition leftView initial leftTrace = 9 / 16 ∧
      traceProbability (leftTransition noisyCommand) id (leftView initial) leftTrace = 9 / 16 := by
  have localPath : traceProbability (leftTransition noisyCommand) id (leftView initial) leftTrace = 9 / 16 := by
    norm_num [traceProbability, leftTransition, noisyCommand, binaryDistribution, pushforwardDistribution,
      readingProbability, leftView, initial, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  refine ⟨(trace_probability_deterministic_transition model leftView initial leftTrace).trans (if_pos rfl), ?_, localPath⟩
  exact (trace_probability_left_projection noisyCommand id initial leftTrace).trans localPath

theorem stochastic_transition_preserves_tag (command : Bool) (start finish : model.State)
    (positive : 0 < (stochasticTransition command start).mass finish) : finish.val.2.2 = start.val.2.2 := by
  by_contra changed
  have notGenerated (sampled : Bool) : model.act sampled start ≠ finish := by
    intro same
    exact changed (congrArg (fun state : model.State => state.val.2.2) same).symm
  simp [stochasticTransition, generationTransition, pushforwardDistribution, readingProbability,
    Finset.sum_filter, notGenerated] at positive

noncomputable def tagValue (state : model.State) : ℝ := if state.val.2.2 then 1 else 0

theorem stochastic_expected_tag_preserved (actions : List Bool) (start : model.State) :
    expectedAfter stochasticTransition tagValue actions start = tagValue start :=
  expected_after_preserves_of_positive_support stochasticTransition tagValue
    (fun command first second positive =>
      congrArg (fun bit : Bool => if bit then (1 : ℝ) else 0)
        (stochastic_transition_preserves_tag command first second positive)) actions start

theorem separately_realizable_views_have_no_common_state :
    (∃ state : model.State, leftView state = (false, true)) ∧
      (∃ state : model.State, rightView state = (false, true)) ∧
      ¬ ∃ state : model.State, leftView state = (false, true) ∧ rightView state = (false, true) := by
  refine ⟨⟨⟨(false, true, true), True.intro⟩, rfl⟩, ⟨initial, rfl⟩, ?_⟩
  intro jointlyAttained
  exact (by decide : true ≠ false) ((exists_shared_state_iff (false, true) (false, true)).1 jointlyAttained)

/-- Keep the right tag update and use the false-command memory law for either command. -/
noncomputable def incompatibleRightTransition (_ : Bool) (start : View) : Distribution (Finset.univ : Finset View) :=
  rightTransition noisyCommand false start

abbrev SharedState := CompatibleState (Prod.snd : View → Bool) (Prod.fst : View → Bool)

noncomputable def initialViews : SharedState := ⟨(leftView initial, rightView initial), rfl⟩

theorem changed_right_bias_disagrees_at_initial_views :
    readingProbability (leftTransition noisyCommand true initialViews.val.1) Prod.snd true = 3 / 4 ∧
      readingProbability (incompatibleRightTransition true initialViews.val.2) Prod.fst true = 1 / 4 := by
  constructor <;> norm_num [leftTransition, rightTransition, incompatibleRightTransition, noisyCommand,
    binaryDistribution, pushforwardDistribution, readingProbability, initialViews, leftView, rightView, initial,
    Finset.sum_filter, Fintype.sum_bool, Fintype.sum_prod_type]

theorem changed_right_bias_prevents_a_common_transition :
    ¬ ∃ joint : Bool → SharedState → Distribution (Finset.univ : Finset SharedState),
      (∀ command start next, readingProbability (joint command start) (fun state => state.val.1) next =
        (leftTransition noisyCommand command start.val.1).mass next) ∧
      (∀ command start next, readingProbability (joint command start) (fun state => state.val.2) next =
        (incompatibleRightTransition command start.val.2).mass next) := by
  intro joint
  have same := (exists_controlled_observation_coupling_iff (leftTransition noisyCommand)
    incompatibleRightTransition Prod.snd Prod.fst).1 joint true initialViews true
  rw [changed_right_bias_disagrees_at_initial_views.1, changed_right_bias_disagrees_at_initial_views.2] at same
  norm_num at same

end GCT.Examples.IntegratedGenerationBoundary
