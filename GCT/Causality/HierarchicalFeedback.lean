import GCT.Branching.ProbabilisticProjection

namespace GCT.Causality

open GCT.Branching GCT.Entropy

variable {Low : Type u} {High : Type v} {Command : Type w}
variable [Fintype Low] [Fintype High] [DecidableEq Low]

/-- Write the high state, optionally replace it, then sample the next low state. -/
noncomputable def controlledFeedbackTransition (write : Low → Command → High)
    (returning : Low → Command → High → Distribution (Finset.univ : Finset Low))
    (action : Command × Option High) (start : Low × High) :
    Distribution (Finset.univ : Finset (Low × High)) := by
  letI : DecidableEq High := Classical.decEq High
  let high := action.2.getD (write start.1 action.1)
  exact pushforwardDistribution (returning start.1 action.1 high) (fun low => (low, high))
    Finset.univ (fun _ _ => Finset.mem_univ _)

theorem reading_probability_controlled_feedback_transition (write : Low → Command → High)
    (returning : Low → Command → High → Distribution (Finset.univ : Finset Low))
    (action : Command × Option High) (start : Low × High) (low : Low) :
    readingProbability (controlledFeedbackTransition write returning action start) Prod.fst low =
      (returning start.1 action.1 (action.2.getD (write start.1 action.1))).mass low := by
  letI : DecidableEq High := Classical.decEq High
  unfold controlledFeedbackTransition
  rw [reading_probability_pushforward]
  simp [readingProbability, Function.comp_def, Finset.sum_filter]

/-- Replacing the actual high state is invisible throughout the low trace exactly
when every return row agrees with its ordinary unforced row. -/
theorem controlled_feedback_traces_agree_iff_return_ignores_high (write : Low → Command → High)
    (returning : Low → Command → High → Distribution (Finset.univ : Finset Low)) :
    (∀ first second : Low × High, first.1 = second.1 →
      ∀ firstTrace secondTrace : List ((Command × Option High) × Low),
        firstTrace.map (fun entry => (entry.1.1, entry.2)) =
          secondTrace.map (fun entry => (entry.1.1, entry.2)) →
        traceProbability (controlledFeedbackTransition write returning) Prod.fst first firstTrace =
          traceProbability (controlledFeedbackTransition write returning) Prod.fst second secondTrace) ↔
    ∀ low command high, returning low command high = returning low command (write low command) := by
  rw [← same_next_reading_probabilities_iff_projected_trace_probabilities
    (controlledFeedbackTransition write returning) Prod.fst Prod.fst]
  constructor
  · intro agrees low command high
    apply distribution_eq_of_mass
    funext next
    simpa only [reading_probability_controlled_feedback_transition, Option.getD_some, Option.getD_none] using
      agrees (command, some high) (command, none) rfl (low, high) (low, high) rfl next
  · intro independent firstAction secondAction sameCommand first second sameLow next
    simp only [reading_probability_controlled_feedback_transition, independent]
    rw [sameCommand, sameLow]

end GCT.Causality
