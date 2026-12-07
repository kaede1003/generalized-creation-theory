import VerifiedIdent.Causality.ProbabilisticFeedback

namespace VerifiedIdent.Examples.ProbabilisticFeedback

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev State := Bool × Bool
abbrev Trace := List (Bool × Bool)

def observe (state : State) : Bool := state.1

noncomputable def step (action : Bool) (state : State) : State :=
  (if action then !state.1 else state.1, state.2)

noncomputable def transition (action : Bool) (state : State) : Distribution (Finset.univ : Finset State) :=
  pointDistribution (step action state)

private theorem point_reading_sum (chosen : State) (reading : Bool) (continuation : State → ℝ) :
    (∑ finish ∈ Finset.univ with observe finish = reading, (pointDistribution chosen).mass finish * continuation finish) =
      if observe chosen = reading then continuation chosen else 0 := by
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem chosen (Finset.mem_univ chosen)]
  · simp
  · intro finish _ different
    simp [different]

theorem transition_has_same_next_reading_probabilities : SameNextReadingProbabilities transition observe := by
  intro action first second same reading
  have next : observe (step action first) = observe (step action second) := by
    change first.1 = second.1 at same
    simp [observe, step, same]
  simp only [transition, point_distribution_reading_probability, next]

private noncomputable def fairCommand : Distribution (Finset.univ : Finset Bool) where
  mass _ := 1 / 2
  nonnegative _ _ := by norm_num
  normalized := by
    have all : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [all]
    norm_num [Finset.sum_insert]

noncomputable def publicPolicy (history : Trace) : Distribution (Finset.univ : Finset Bool) :=
  match history.getLast? with
  | none => fairCommand
  | some (_, reading) => pointDistribution (!reading)

noncomputable def hiddenPolicy (_ : Trace) (state : State) : Distribution (Finset.univ : Finset Bool) :=
  pointDistribution state.2

theorem public_feedback_agrees_on_same_reading (history : Trace) (first second : State)
    (same : observe first = observe second) (trace : Trace) :
    feedbackTraceProbability transition observe (fun past _ => publicPolicy past) history first trace =
      feedbackTraceProbability transition observe (fun past _ => publicPolicy past) history second trace :=
  (same_next_reading_probabilities_iff_public_feedback_traces transition observe).mp
    transition_has_same_next_reading_probabilities publicPolicy history first second same trace

private theorem feedback_cons_of_step (policy : Trace → State → Distribution (Finset.univ : Finset Bool))
    (history : Trace) (start : State) (action reading : Bool) (tail : Trace) :
    feedbackTraceProbability transition observe policy history start ((action, reading) :: tail) =
      (policy history start).mass action * (if observe (step action start) = reading then
        feedbackTraceProbability transition observe policy (history ++ [(action, reading)]) (step action start) tail else 0) := by
  simp only [feedbackTraceProbability, transition, point_reading_sum]

private theorem feedback_nil (policy : Trace → State → Distribution (Finset.univ : Finset Bool))
    (history : Trace) (start : State) : feedbackTraceProbability transition observe policy history start [] = 1 := rfl

theorem public_feedback_traces_from_false (hidden : Bool) :
    feedbackTraceProbability transition observe (fun past _ => publicPolicy past) [] (false, hidden)
        [(false, false), (true, true)] = 1 / 2 ∧
      feedbackTraceProbability transition observe (fun past _ => publicPolicy past) [] (false, hidden)
        [(true, true), (false, true)] = 1 / 2 := by
  norm_num [feedback_cons_of_step, feedback_nil, publicPolicy, fairCommand, observe, step]

noncomputable def hiddenPolicyNextTrue (start : State) : ℝ :=
  ∑ action : Bool, feedbackTraceProbability transition observe hiddenPolicy [] start [(action, true)]

theorem hidden_feedback_separates_same_reading_starts :
    observe (false, false) = observe (false, true) ∧
      hiddenPolicyNextTrue (false, false) = 0 ∧ hiddenPolicyNextTrue (false, true) = 1 := by
  have all : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp only [hiddenPolicyNextTrue, all]
  norm_num [Finset.sum_insert, feedback_cons_of_step, feedback_nil, hiddenPolicy, observe, step]

theorem public_feedback_second_reading_true (hidden : Bool) :
    (∑ firstAction : Bool, ∑ firstReading : Bool, ∑ secondAction : Bool,
      feedbackTraceProbability transition observe (fun past _ => publicPolicy past) [] (false, hidden)
        [(firstAction, firstReading), (secondAction, true)]) = 1 := by
  have all : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp only [all]
  norm_num [Finset.sum_insert, feedback_cons_of_step, feedback_nil, publicPolicy, fairCommand, observe, step]

theorem public_feedback_can_exclude_forced_trace (hidden : Bool) :
    traceProbability transition observe (false, hidden) [(false, false), (false, false)] = 1 ∧
      feedbackTraceProbability transition observe (fun past _ => publicPolicy past) [] (false, hidden)
        [(false, false), (false, false)] = 0 := by
  constructor
  · have traceCons (start : State) (action reading : Bool) (tail : Trace) :
        traceProbability transition observe start ((action, reading) :: tail) =
          if observe (step action start) = reading then
            traceProbability transition observe (step action start) tail else 0 := by
      simp only [traceProbability, transition, point_reading_sum]
    have traceNil (start : State) : traceProbability transition observe start [] = 1 := rfl
    simp [traceCons, traceNil, observe, step]
  · norm_num [feedback_cons_of_step, feedback_nil, publicPolicy, fairCommand, observe, step]

end VerifiedIdent.Examples.ProbabilisticFeedback
