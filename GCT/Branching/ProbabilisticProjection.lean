import GCT.Branching.ObservationLaw

namespace GCT.Branching

open GCT.Entropy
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
                traceProbability transition observe representative tail := by
          rw [traceProbability, readingProbability, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro finish included
          rw [ih finish representative ((Finset.mem_filter.mp included).2.trans reads.symm)]
        rw [factor first, factor second, stable action first second same reading]
      · have empty : (Finset.univ.filter fun finish => observe finish = reading) = ∅ :=
          Finset.filter_false_of_mem fun finish _ reads => realized ⟨finish, reads⟩
        simp [traceProbability, empty]
  · intro agrees action first second same reading
    simpa only [trace_probability_singleton] using agrees first second same [(action, reading)]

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

end GCT.Branching
