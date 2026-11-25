import Examples.IntegratedGenerationBoundary

namespace GCT.Examples.IntegratedFeedback

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.IntegratedGeneration
  (stochasticTransition leftView leftTransition noisyCommand trace_probability_left_projection)
open GCT.Examples.IntegratedGenerationBoundary (initial)
open scoped BigOperators

abbrev LeftReading := Bool × Bool
abbrev LeftHistory := List (Bool × LeftReading)
abbrev VisibleHistory := List (Bool × Bool)

/-- Force the first command to true, then copy the memory in the last public reading. -/
noncomputable def memoryPolicy (history : LeftHistory) : BinaryLaw :=
  match history.getLast? with
  | none => pointDistribution true
  | some (_, reading) => pointDistribution reading.2

/-- Force the same first command and restrict subsequent decisions to the visible history. -/
noncomputable def coarsePolicyOnLeft (policy : VisibleHistory → BinaryLaw) (history : LeftHistory) : BinaryLaw :=
  match history.map (fun entry => (entry.1, entry.2.1)) with
  | [] => pointDistribution true
  | past => policy past

/-- Sum the two-step record masses with first command true and unchanged memory. -/
noncomputable def retentionProbability (policy : LeftHistory → BinaryLaw) : ℝ :=
  ∑ first : LeftReading, ∑ command : Bool, ∑ second : LeftReading,
    if first.2 = second.2 then
      feedbackTraceProbability stochasticTransition leftView (fun past _ => policy past) [] initial
        [(true, first), (command, second)]
    else 0

private theorem left_step_mass (command : Bool) (start finish : LeftReading) :
    (leftTransition noisyCommand command start).mass finish =
      if finish.1 = start.2 then (noisyCommand command).mass finish.2 else 0 := by
  rcases start with ⟨_, oldMemory⟩
  rcases finish with ⟨visible, newMemory⟩
  cases oldMemory <;> cases visible <;> cases newMemory <;>
    simp [leftTransition, pushforwardDistribution, readingProbability, Finset.sum_filter, Fintype.sum_bool]

private theorem left_trace_cons (command : Bool) (start finish : LeftReading) (tail : LeftHistory) :
    traceProbability (leftTransition noisyCommand) id start ((command, finish) :: tail) =
      (leftTransition noisyCommand command start).mass finish *
        traceProbability (leftTransition noisyCommand) id finish tail := by
  rw [traceProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem finish (Finset.mem_univ _)]
  · simp
  · intro other _ different
    simp [different]

private theorem two_step_left_forced_probability (first second : LeftReading) (command : Bool) :
    traceProbability stochasticTransition leftView initial [(true, first), (command, second)] =
      (if first.1 = false then (noisyCommand true).mass first.2 else 0) *
        (if second.1 = first.2 then (noisyCommand command).mass second.2 else 0) := by
  calc
    _ = traceProbability (leftTransition noisyCommand) id (leftView initial) [(true, first), (command, second)] :=
      trace_probability_left_projection noisyCommand id initial _
    _ = _ := by
      rw [left_trace_cons, left_trace_cons, left_step_mass, left_step_mass]
      simp [traceProbability, leftView, initial]

private theorem two_step_left_feedback_probability (policy : LeftHistory → BinaryLaw)
    (first second : LeftReading) (command : Bool) :
    feedbackTraceProbability stochasticTransition leftView (fun past _ => policy past) [] initial
        [(true, first), (command, second)] =
      ((policy []).mass true * (policy [(true, first)]).mass command) *
        ((if first.1 = false then (noisyCommand true).mass first.2 else 0) *
          (if second.1 = first.2 then (noisyCommand command).mass second.2 else 0)) := by
  rw [public_feedback_trace_probability_eq_weight_mul, two_step_left_forced_probability]
  simp [policyTraceWeight]

private theorem retention_probability_eq_four_traces (policy : LeftHistory → BinaryLaw) :
    retentionProbability policy =
      ∑ memory : Bool, ∑ command : Bool,
        ((policy []).mass true * (policy [(true, (false, memory))]).mass command) *
          ((noisyCommand true).mass memory * (noisyCommand command).mass memory) := by
  simp [retentionProbability, two_step_left_feedback_probability, Fintype.sum_prod_type, Fintype.sum_bool]

theorem memory_policy_retention_probability : retentionProbability memoryPolicy = 3 / 4 := by
  rw [retention_probability_eq_four_traces]
  norm_num [memoryPolicy, Fintype.sum_bool, noisyCommand, binaryDistribution]

theorem coarse_policy_retention_probability (policy : VisibleHistory → BinaryLaw) :
    retentionProbability (coarsePolicyOnLeft policy) =
      3 / 8 + (policy [(true, false)]).mass true / 4 := by
  rw [retention_probability_eq_four_traces]
  norm_num [coarsePolicyOnLeft, Fintype.sum_bool, noisyCommand, binaryDistribution, binary_law_false_mass]
  ring

theorem coarse_policy_retention_le_five_eighths (policy : VisibleHistory → BinaryLaw) :
    retentionProbability (coarsePolicyOnLeft policy) ≤ 5 / 8 := by
  rw [coarse_policy_retention_probability]
  have nonnegative := (policy [(true, false)]).nonnegative false (Finset.mem_univ false)
  rw [binary_law_false_mass] at nonnegative
  linarith

theorem constant_true_coarse_policy_attains_bound :
    retentionProbability (coarsePolicyOnLeft (fun _ => pointDistribution true)) = 5 / 8 := by
  rw [coarse_policy_retention_probability]
  norm_num

end GCT.Examples.IntegratedFeedback
