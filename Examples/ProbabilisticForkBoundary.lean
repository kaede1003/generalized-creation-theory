import VerifiedIdent.Branching.ProbabilisticProjection

namespace VerifiedIdent.Examples.ProbabilisticForkBoundary

open VerifiedIdent.Branching VerifiedIdent.Entropy

abbrev State := Bool × Bool
abbrev Command := Unit × Bool

noncomputable def originalReadout (state : State) : Bool := state.1

private noncomputable def originalTrueWeight (start : State) : ℝ :=
  if start.2 then 1 else 1 / 2

/-- Record the child command in the hidden bit and draw the original bit using the previous child state. -/
noncomputable def feedbackTransition (command : Command) (start : State) :
    Distribution (Finset.univ : Finset State) where
  mass finish := if finish.2 = command.2 then
    if finish.1 then originalTrueWeight start else 1 - originalTrueWeight start
    else 0
  nonnegative := by
    intro finish _
    cases hidden : start.2 <;> cases visible : finish.1 <;>
      by_cases selected : finish.2 = command.2 <;> norm_num [originalTrueWeight, hidden, visible, selected]
  normalized := by
    cases hidden : start.2 <;> cases commandBit : command.2 <;>
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, originalTrueWeight, hidden, commandBit]

private theorem next_original_probability (command : Command) (start : State) (reading : Bool) :
    readingProbability (feedbackTransition command start) originalReadout reading =
      if reading then originalTrueWeight start else 1 - originalTrueWeight start := by
  rcases command with ⟨_, child⟩
  cases child <;> cases reading <;>
    simp [readingProbability, feedbackTransition, originalReadout, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]

theorem first_original_reading_is_fair (child reading : Bool) :
    traceProbability feedbackTransition originalReadout (false, false) [(((), child), reading)] = 1 / 2 := by
  rw [trace_probability_singleton, next_original_probability]
  cases reading <;> norm_num [originalTrueWeight]

noncomputable def branchFalseTrace : List (Command × Bool) :=
  [(((), false), true), (((), false), true)]

noncomputable def branchTrueTrace : List (Command × Bool) :=
  [(((), true), true), (((), false), true)]

theorem traces_share_original_commands_and_readings :
    branchFalseTrace.map (fun entry => entry.1.1) = branchTrueTrace.map (fun entry => entry.1.1) ∧
      branchFalseTrace.map Prod.snd = branchTrueTrace.map Prod.snd ∧
      branchFalseTrace[1]? = branchTrueTrace[1]? :=
  ⟨rfl, rfl, rfl⟩

theorem two_step_original_trace_probabilities :
    traceProbability feedbackTransition originalReadout (false, false) branchFalseTrace = 1 / 4 ∧
      traceProbability feedbackTransition originalReadout (false, false) branchTrueTrace = 1 / 2 := by
  norm_num [branchFalseTrace, branchTrueTrace, traceProbability, feedbackTransition, originalTrueWeight,
    originalReadout, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

theorem reachable_equal_original_states_have_different_next_probabilities :
    originalReadout (true, false) = originalReadout (true, true) ∧
      0 < (feedbackTransition ((), false) (false, false)).mass (true, false) ∧
      0 < (feedbackTransition ((), true) (false, false)).mass (true, true) ∧
      readingProbability (feedbackTransition ((), false) (true, false)) originalReadout true = 1 / 2 ∧
      readingProbability (feedbackTransition ((), false) (true, true)) originalReadout true = 1 := by
  rw [next_original_probability, next_original_probability]
  norm_num [feedbackTransition, originalTrueWeight, originalReadout]

end VerifiedIdent.Examples.ProbabilisticForkBoundary
