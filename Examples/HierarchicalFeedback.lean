import GCT.Causality.BinaryReturn
import GCT.Causality.HierarchicalFeedback

namespace GCT.Examples.HierarchicalFeedback

open GCT.Branching GCT.Causality

abbrev State := Bool × Bool
abbrev Instruction := Bool × Option Bool

noncomputable def write (low command : Bool) : Bool := command ^^ low

private noncomputable def noisyBit (bit : Bool) : BinaryLaw :=
  binaryDistribution (if bit then 3 / 4 else 1 / 4)
    (by cases bit <;> norm_num) (by cases bit <;> norm_num)

noncomputable def mediatedReturn (_low _command high : Bool) : BinaryLaw := noisyBit high

noncomputable def directReturn (low command _high : Bool) : BinaryLaw :=
  noisyBit (write low command)

theorem lower_bit_changes_natural_high (command : Bool) :
    write false command ≠ write true command := by
  cases command <;> decide

theorem ordinary_joint_rows_agree (command : Bool) (start : State) :
    controlledFeedbackTransition write mediatedReturn (command, none) start =
      controlledFeedbackTransition write directReturn (command, none) start := rfl

theorem direct_traces_ignore_clamps (first second : State) (sameLow : first.1 = second.1)
    (firstTrace secondTrace : List (Instruction × Bool))
    (sameTrace : firstTrace.map (fun entry => (entry.1.1, entry.2)) =
      secondTrace.map (fun entry => (entry.1.1, entry.2))) :
    traceProbability (controlledFeedbackTransition write directReturn) Prod.fst first firstTrace =
      traceProbability (controlledFeedbackTransition write directReturn) Prod.fst second secondTrace :=
  (controlled_feedback_traces_agree_iff_return_ignores_high write directReturn).mpr
    (fun _ _ _ => rfl) first second sameLow firstTrace secondTrace sameTrace

theorem mediated_clamped_true_probabilities (start : State) (command : Bool) :
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      start [((command, some false), true)] = 1 / 4 ∧
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      start [((command, some true), true)] = 3 / 4 := by
  simp only [trace_probability_singleton, reading_probability_controlled_feedback_transition]
  norm_num [mediatedReturn, noisyBit, binaryDistribution]

theorem first_true_probabilities :
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      ((false, false) : State) [((false, none), true)] = 1 / 4 ∧
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      ((false, false) : State) [((false, some true), true)] = 3 / 4 ∧
    traceProbability (controlledFeedbackTransition write directReturn) Prod.fst
      ((false, false) : State) [((false, some true), true)] = 1 / 4 := by
  simp only [trace_probability_singleton, reading_probability_controlled_feedback_transition]
  norm_num [mediatedReturn, directReturn, noisyBit, write, binaryDistribution]

noncomputable def ordinaryTrace : List (Instruction × Bool) :=
  [((false, none), true), ((false, none), true)]

noncomputable def clampedTrace : List (Instruction × Bool) :=
  [((false, some true), true), ((false, none), true)]

theorem two_step_true_path_probabilities :
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      ((false, false) : State) ordinaryTrace = 3 / 16 ∧
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      ((false, false) : State) clampedTrace = 9 / 16 ∧
    traceProbability (controlledFeedbackTransition write directReturn) Prod.fst
      ((false, false) : State) clampedTrace = 3 / 16 ∧
    traceProbability (controlledFeedbackTransition write directReturn) Prod.fst
      ((false, false) : State) ordinaryTrace = 3 / 16 := by
  norm_num [ordinaryTrace, clampedTrace, traceProbability, controlledFeedbackTransition,
    pushforwardDistribution, readingProbability, mediatedReturn, directReturn, noisyBit,
    binaryDistribution, write, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

theorem mediated_clamp_changes_trace :
    ordinaryTrace.map (fun entry => (entry.1.1, entry.2)) =
      clampedTrace.map (fun entry => (entry.1.1, entry.2)) ∧
    traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      ((false, false) : State) ordinaryTrace ≠
      traceProbability (controlledFeedbackTransition write mediatedReturn) Prod.fst
      ((false, false) : State) clampedTrace := by
  refine ⟨rfl, ?_⟩
  rw [two_step_true_path_probabilities.1, two_step_true_path_probabilities.2.1]
  norm_num

/-- A bypass uses the request itself as an input to the low return. -/
noncomputable def requestBypassTransition (action : Instruction) (start : State) :=
  controlledFeedbackTransition write
    (fun low command _high => noisyBit (action.2.getD (write low command))) action start

theorem request_bypass_matches_mediated_joint_rows (action : Instruction) (start : State) :
    requestBypassTransition action start =
      controlledFeedbackTransition write mediatedReturn action start := rfl

end GCT.Examples.HierarchicalFeedback
