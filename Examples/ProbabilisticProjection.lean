import VerifiedIdent.Branching.ProbabilisticProjection

namespace VerifiedIdent.Examples.ProbabilisticProjection

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

abbrev State := Bool × Bool

def observe (state : State) : Bool := state.1

private theorem all_states : (Finset.univ : Finset State) =
    {(false, false), (false, true), (true, false), (true, true)} := by
  ext state
  rcases state with ⟨visible, hidden⟩
  cases visible <;> cases hidden <;> simp

private noncomputable def retainHidden (trueWeight : State → ℝ)
    (nonnegative : ∀ start, 0 ≤ trueWeight start) (atMostOne : ∀ start, trueWeight start ≤ 1)
    (_ : Unit) (start : State) : Distribution (Finset.univ : Finset State) where
  mass finish := if finish.2 = start.2 then
    if finish.1 then trueWeight start else 1 - trueWeight start
    else 0
  nonnegative := by
    intro finish _
    split
    · split
      · exact nonnegative start
      · exact sub_nonneg.mpr (atMostOne start)
    · exact le_rfl
  normalized := by
    rw [all_states]
    cases hidden : start.2 <;> simp [hidden, Finset.sum_insert]

private theorem retained_hidden_reading_probability (trueWeight : State → ℝ)
    (nonnegative : ∀ start, 0 ≤ trueWeight start) (atMostOne : ∀ start, trueWeight start ≤ 1)
    (action : Unit) (start : State) (reading : Bool) :
    readingProbability (retainHidden trueWeight nonnegative atMostOne action start) observe reading =
      if reading then trueWeight start else 1 - trueWeight start := by
  rcases start with ⟨visible, hidden⟩
  cases hidden <;> cases reading <;>
    simp [readingProbability, retainHidden, observe, all_states, Finset.filter_insert,
      Finset.filter_singleton, Finset.sum_insert]

noncomputable def fairStep : Unit → State → Distribution (Finset.univ : Finset State) :=
  retainHidden (fun _ => 1 / 2) (by intro _; norm_num) (by intro _; norm_num)

theorem fair_next_reading_probability (action : Unit) (start : State) (reading : Bool) :
    readingProbability (fairStep action start) observe reading = 1 / 2 := by
  rw [fairStep, retained_hidden_reading_probability]
  cases reading <;> norm_num

theorem fair_step_has_same_next_reading_probabilities : SameNextReadingProbabilities fairStep observe := by
  intro action first second _ reading
  rw [fair_next_reading_probability, fair_next_reading_probability]

theorem fair_traces_ignore_hidden (first second : State) (sameReading : observe first = observe second)
    (trace : List (Unit × Bool)) :
    traceProbability fairStep observe first trace = traceProbability fairStep observe second trace :=
  (same_next_reading_probabilities_iff_trace_probabilities fairStep observe).mp
    fair_step_has_same_next_reading_probabilities first second sameReading trace

theorem fair_two_step_probability (start : State) :
    traceProbability fairStep observe start [((), true), ((), false)] = 1 / 4 := by
  rcases start with ⟨visible, hidden⟩
  cases hidden <;>
    norm_num [traceProbability, fairStep, retainHidden, observe, all_states,
      Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]

theorem fair_hidden_states_keep_distinct_transition_rows :
    (fairStep () (false, false)).mass (true, false) = 1 / 2 ∧
      (fairStep () (false, true)).mass (true, false) = 0 := by
  norm_num [fairStep, retainHidden]

private noncomputable def hiddenBias (hidden : Bool) : ℝ := if hidden then 3 / 4 else 1 / 4

noncomputable def biasedStep : Unit → State → Distribution (Finset.univ : Finset State) :=
  retainHidden (fun start => hiddenBias start.2)
    (by rintro ⟨_, hidden⟩; cases hidden <;> norm_num [hiddenBias])
    (by rintro ⟨_, hidden⟩; cases hidden <;> norm_num [hiddenBias])

theorem biased_next_reading_probability (action : Unit) (start : State) (reading : Bool) :
    readingProbability (biasedStep action start) observe reading = if reading = start.2 then 3 / 4 else 1 / 4 := by
  rw [biasedStep, retained_hidden_reading_probability]
  rcases start with ⟨visible, hidden⟩
  cases hidden <;> cases reading <;> norm_num [hiddenBias]

theorem both_biased_next_readings_have_positive_probability (action : Unit) (start : State) (reading : Bool) :
    0 < readingProbability (biasedStep action start) observe reading := by
  rw [biased_next_reading_probability]
  split <;> norm_num

theorem biased_singleton_trace_probabilities :
    observe (false, false) = observe (false, true) ∧
      traceProbability biasedStep observe (false, false) [((), true)] = 1 / 4 ∧
      traceProbability biasedStep observe (false, true) [((), true)] = 3 / 4 := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa [trace_probability_singleton] using biased_next_reading_probability () (false, false) true
  · simpa [trace_probability_singleton] using biased_next_reading_probability () (false, true) true

theorem biased_step_fails_next_reading_probability_condition : ¬ SameNextReadingProbabilities biasedStep observe := by
  intro respects
  obtain ⟨sameReading, firstWeight, secondWeight⟩ := biased_singleton_trace_probabilities
  have sameWeight := (same_next_reading_probabilities_iff_trace_probabilities biasedStep observe).mp
    respects (false, false) (false, true) sameReading [((), true)]
  rw [firstWeight, secondWeight] at sameWeight
  norm_num at sameWeight

private noncomputable def delayedTrueWeight (start : State) : ℝ :=
  if start.1 then if start.2 then 1 else 0 else 1

noncomputable def delayedStep : Unit → State → Distribution (Finset.univ : Finset State) :=
  retainHidden delayedTrueWeight
    (by rintro ⟨visible, hidden⟩; cases visible <;> cases hidden <;> norm_num [delayedTrueWeight])
    (by rintro ⟨visible, hidden⟩; cases visible <;> cases hidden <;> norm_num [delayedTrueWeight])

theorem one_step_agreement_for_one_pair_can_fail_later :
    observe (false, false) = observe (false, true) ∧
      (∀ reading, traceProbability delayedStep observe (false, false) [((), reading)] =
        traceProbability delayedStep observe (false, true) [((), reading)]) ∧
      traceProbability delayedStep observe (false, false) [((), true), ((), true)] = 0 ∧
      traceProbability delayedStep observe (false, true) [((), true), ((), true)] = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro reading
    simp [trace_probability_singleton, delayedStep, retained_hidden_reading_probability, delayedTrueWeight]
  all_goals
    norm_num [traceProbability, delayedStep, retainHidden, delayedTrueWeight, observe, all_states,
      Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]

end VerifiedIdent.Examples.ProbabilisticProjection
