import VerifiedIdent.Branching.ProbabilisticProjection

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

noncomputable def pointDistribution {Outcome : Type u} [Fintype Outcome] (chosen : Outcome) :
    Distribution (Finset.univ : Finset Outcome) := by
  classical
  refine ⟨fun outcome => if outcome = chosen then 1 else 0, ?_, ?_⟩
  · intro outcome _
    change 0 ≤ (if outcome = chosen then 1 else (0 : ℝ))
    split <;> norm_num
  · simp

@[simp] theorem point_distribution_mass_self {Outcome : Type u} [Fintype Outcome] (chosen : Outcome) :
    (pointDistribution chosen).mass chosen = 1 := by
  classical
  simp [pointDistribution]

@[simp] theorem point_distribution_mass_of_ne {Outcome : Type u} [Fintype Outcome] (chosen outcome : Outcome)
    (different : outcome ≠ chosen) : (pointDistribution chosen).mass outcome = 0 := by
  classical
  simp [pointDistribution, different]

theorem point_distribution_reading_probability {Outcome : Type u} {Readout : Type v}
    [Fintype Outcome] [DecidableEq Readout] (chosen : Outcome) (observe : Outcome → Readout) (reading : Readout) :
    readingProbability (pointDistribution chosen) observe reading = if observe chosen = reading then 1 else 0 := by
  rw [readingProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem chosen (Finset.mem_univ chosen)]
  · simp
  · intro outcome _ different
    simp [different]

variable {State : Type u} {Action : Type v} {Readout : Type w}
variable [Fintype State] [Fintype Action] [DecidableEq Readout]

noncomputable def feedbackTraceProbability (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (policy : List (Action × Readout) → State → Distribution (Finset.univ : Finset Action)) :
    List (Action × Readout) → State → List (Action × Readout) → ℝ
  | _, _, [] => 1
  | history, start, (action, reading) :: rest =>
    (policy history start).mass action *
      ∑ finish ∈ Finset.univ with observe finish = reading,
        (transition action start).mass finish *
          feedbackTraceProbability transition observe policy (history ++ [(action, reading)]) finish rest

noncomputable def policyTraceWeight (policy : List (Action × Readout) → Distribution (Finset.univ : Finset Action)) :
    List (Action × Readout) → List (Action × Readout) → ℝ
  | _, [] => 1
  | history, (action, reading) :: rest =>
    (policy history).mass action * policyTraceWeight policy (history ++ [(action, reading)]) rest

theorem public_feedback_trace_probability_eq_weight_mul
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (observe : State → Readout)
    (policy : List (Action × Readout) → Distribution (Finset.univ : Finset Action))
    (history : List (Action × Readout)) (start : State) (trace : List (Action × Readout)) :
    feedbackTraceProbability transition observe (fun past _ => policy past) history start trace =
      policyTraceWeight policy history trace * traceProbability transition observe start trace := by
  induction trace generalizing history start with
  | nil => simp [feedbackTraceProbability, policyTraceWeight, traceProbability]
  | cons entry tail ih =>
    obtain ⟨action, reading⟩ := entry
    simp only [feedbackTraceProbability, policyTraceWeight, traceProbability, ih, mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro finish _
    ring

theorem same_next_reading_probabilities_iff_public_feedback_traces
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (observe : State → Readout) :
    SameNextReadingProbabilities transition observe ↔
      ∀ (policy : List (Action × Readout) → Distribution (Finset.univ : Finset Action))
        history first second, observe first = observe second → ∀ trace,
          feedbackTraceProbability transition observe (fun past _ => policy past) history first trace =
            feedbackTraceProbability transition observe (fun past _ => policy past) history second trace := by
  constructor
  · intro stable policy history first second same trace
    rw [public_feedback_trace_probability_eq_weight_mul, public_feedback_trace_probability_eq_weight_mul,
      (same_next_reading_probabilities_iff_trace_probabilities transition observe).mp stable first second same trace]
  · intro agrees action first second same reading
    have equal := agrees (fun _ => pointDistribution action) [] first second same [(action, reading)]
    rw [public_feedback_trace_probability_eq_weight_mul, public_feedback_trace_probability_eq_weight_mul] at equal
    simpa only [policyTraceWeight, point_distribution_mass_self, one_mul, trace_probability_singleton] using equal

end VerifiedIdent.Causality
