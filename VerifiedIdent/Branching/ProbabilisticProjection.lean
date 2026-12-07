import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Readout : Type w}
variable [Fintype State] [DecidableEq Readout]

def SameNextReadingProbabilities (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) : Prop :=
  ∀ action first second, observe first = observe second → ∀ reading,
    readingProbability (transition action first) observe reading =
      readingProbability (transition action second) observe reading

noncomputable def traceProbability (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) : State → List (Action × Readout) → ℝ
  | _, [] => 1
  | start, (action, reading) :: rest =>
    ∑ finish ∈ Finset.univ with observe finish = reading,
      (transition action start).mass finish * traceProbability transition observe finish rest

theorem trace_probability_singleton (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (start : State) (action : Action) (reading : Readout) :
    traceProbability transition observe start [(action, reading)] =
      readingProbability (transition action start) observe reading := by
  simp [traceProbability, readingProbability]

private theorem trace_probability_cons_eq_marginal_mul
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (observe : State → Readout)
    (start : State) (action : Action) (reading : Readout) (rest : List (Action × Readout))
    (continuation : ℝ) (uniform : ∀ finish, observe finish = reading →
      traceProbability transition observe finish rest = continuation) :
    traceProbability transition observe start ((action, reading) :: rest) =
      readingProbability (transition action start) observe reading * continuation := by
  rw [traceProbability, readingProbability, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro finish included
  rw [uniform finish (Finset.mem_filter.mp included).2]

theorem same_next_reading_probabilities_iff_trace_probabilities
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (observe : State → Readout) :
    SameNextReadingProbabilities transition observe ↔
      ∀ first second, observe first = observe second → ∀ trace,
        traceProbability transition observe first trace = traceProbability transition observe second trace := by
  constructor
  · intro stable first second same trace
    induction trace generalizing first second with
    | nil => rfl
    | cons entry tail ih =>
      obtain ⟨action, reading⟩ := entry
      by_cases realized : ∃ representative, observe representative = reading
      · obtain ⟨representative, reads⟩ := realized
        have factor (start : State) :
            traceProbability transition observe start ((action, reading) :: tail) =
              readingProbability (transition action start) observe reading *
                traceProbability transition observe representative tail :=
          trace_probability_cons_eq_marginal_mul transition observe start action reading tail _
            (fun finish included => ih finish representative (included.trans reads.symm))
        rw [factor first, factor second, stable action first second same reading]
      · have empty : (Finset.univ.filter fun finish => observe finish = reading) = ∅ :=
          Finset.filter_false_of_mem fun finish _ reads => realized ⟨finish, reads⟩
        simp [traceProbability, empty]
  · intro agrees action first second same reading
    simpa only [trace_probability_singleton] using agrees first second same [(action, reading)]

/-- Matching projected commands preserve reading traces exactly when their one-step marginals agree. -/
theorem same_next_reading_probabilities_iff_projected_trace_probabilities
    {ActionView : Type x} (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (projectAction : Action → ActionView) :
    (∀ firstAction secondAction, projectAction firstAction = projectAction secondAction →
      ∀ first second, observe first = observe second → ∀ reading,
        readingProbability (transition firstAction first) observe reading =
          readingProbability (transition secondAction second) observe reading) ↔
      ∀ first second, observe first = observe second → ∀ trace otherTrace : List (Action × Readout),
        trace.map (fun entry => (projectAction entry.1, entry.2)) =
          otherTrace.map (fun entry => (projectAction entry.1, entry.2)) →
        traceProbability transition observe first trace = traceProbability transition observe second otherTrace := by
  constructor
  · intro stable
    have sameActionTrace := (same_next_reading_probabilities_iff_trace_probabilities transition observe).mp
      (fun action first second same reading => stable action action rfl first second same reading)
    intro first second same trace
    induction trace generalizing first second with
    | nil =>
      intro otherTrace sameTrace
      cases otherTrace with
      | nil => rfl
      | cons other otherTail => simp at sameTrace
    | cons entry tail ih =>
      intro otherTrace sameTrace
      cases otherTrace with
      | nil => simp at sameTrace
      | cons other otherTail =>
        obtain ⟨action, reading⟩ := entry
        obtain ⟨otherAction, otherReading⟩ := other
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at sameTrace
        obtain ⟨⟨sameAction, sameReading⟩, sameTail⟩ := sameTrace
        subst otherReading
        by_cases realized : ∃ representative, observe representative = reading
        · obtain ⟨representative, reads⟩ := realized
          have factor (start : State) (command : Action) (rest : List (Action × Readout)) :
              traceProbability transition observe start ((command, reading) :: rest) =
                readingProbability (transition command start) observe reading *
                  traceProbability transition observe representative rest :=
            trace_probability_cons_eq_marginal_mul transition observe start command reading rest _
              (fun finish included => sameActionTrace finish representative (included.trans reads.symm) rest)
          rw [factor first action tail, factor second otherAction otherTail,
            stable action otherAction sameAction first second same reading,
            ih representative representative rfl otherTail sameTail]
        · have empty : (Finset.univ.filter fun finish => observe finish = reading) = ∅ :=
            Finset.filter_false_of_mem fun finish _ reads => realized ⟨finish, reads⟩
          simp [traceProbability, empty]
  · intro agrees firstAction secondAction sameAction first second same reading
    have projected :
        [(firstAction, reading)].map (fun entry => (projectAction entry.1, entry.2)) =
          [(secondAction, reading)].map (fun entry => (projectAction entry.1, entry.2)) := by
      simp [sameAction]
    simpa only [trace_probability_singleton] using
      agrees first second same [(firstAction, reading)] [(secondAction, reading)] projected

theorem trace_probability_bounds (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (start : State) (trace : List (Action × Readout)) :
    0 ≤ traceProbability transition observe start trace ∧ traceProbability transition observe start trace ≤ 1 := by
  induction trace generalizing start with
  | nil => simp [traceProbability]
  | cons entry tail ih =>
    obtain ⟨action, reading⟩ := entry
    let weights := transition action start
    rw [traceProbability]
    constructor
    · exact Finset.sum_nonneg fun finish _ =>
        mul_nonneg (weights.nonnegative finish (Finset.mem_univ finish)) (ih finish).1
    · calc
        _ ≤ ∑ finish ∈ Finset.univ with observe finish = reading, weights.mass finish := by
          apply Finset.sum_le_sum
          intro finish _
          exact mul_le_of_le_one_right (weights.nonnegative finish (Finset.mem_univ finish)) (ih finish).2
        _ ≤ ∑ finish ∈ Finset.univ, weights.mass finish :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun finish present _ => weights.nonnegative finish present)
        _ = 1 := weights.normalized

end VerifiedIdent.Branching
