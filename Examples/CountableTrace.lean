import VerifiedIdent.Branching.CountableTrace
import Mathlib.Probability.Distributions.Geometric

namespace VerifiedIdent.Examples.CountableTrace

open VerifiedIdent.Branching.CountableTrace
open ProbabilityTheory

abbrev CounterState := ℕ × Bool

noncomputable def halfGeometric : PMF ℕ :=
  geometricPMF (p := 1 / 2) (by norm_num) (by norm_num)

private theorem half_geometric_support : halfGeometric.support = Set.univ := by
  ext offset
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
  change ENNReal.ofReal (geometricPMFReal (1 / 2) offset) ≠ 0
  exact (ENNReal.ofReal_pos.mpr (geometricPMFReal_pos (by norm_num) (by norm_num))).ne'

/-- Draw a geometric increment independently of the hidden branch seed. -/
noncomputable def counterTransition (branch : Bool) (start : CounterState) : PMF CounterState :=
  halfGeometric.map fun offset => (start.1 + offset, branch)

def originalAction (_ : Bool) : Unit := ()

noncomputable def countTransition (_ : Unit) (count : ℕ) : PMF ℕ :=
  halfGeometric.map fun offset => count + offset

theorem counter_row_support_infinite (branch : Bool) (start : CounterState) :
    (counterTransition branch start).support.Infinite := by
  rw [counterTransition, PMF.support_map, half_geometric_support, Set.image_univ]
  exact Set.infinite_range_of_injective
    (fun _ _ same => Nat.add_left_cancel (congrArg Prod.fst same))

theorem counter_one_step_reading (branch : Bool) (start : CounterState) :
    trace counterTransition Prod.fst start [branch] =
      halfGeometric.map (fun offset => [start.1 + offset]) := by
  rw [trace_singleton, counterTransition, PMF.map_comp]
  rfl

theorem counter_every_offset_is_reported (branch : Bool) (start : CounterState) (offset : ℕ) :
    [start.1 + offset] ∈ (trace counterTransition Prod.fst start [branch]).support := by
  rw [counter_one_step_reading, PMF.support_map, half_geometric_support, Set.image_univ]
  exact ⟨offset, rfl⟩

theorem counter_trace_projects (start : CounterState) (branches : List Bool) :
    trace counterTransition Prod.fst start branches =
      trace countTransition id start.1 (branches.map originalAction) := by
  apply (projected_trace_eq_iff_of_map counterTransition Prod.fst originalAction countTransition).mp
  intro branch state
  rw [counterTransition, PMF.map_comp]
  rfl

theorem counter_trace_ignores_hidden_state_and_branch_commands
    (first second : CounterState) (firstBranches secondBranches : List Bool)
    (sameCount : first.1 = second.1)
    (sameOriginalCommands : firstBranches.map originalAction = secondBranches.map originalAction) :
    trace counterTransition Prod.fst first firstBranches = trace counterTransition Prod.fst second secondBranches := by
  rw [counter_trace_projects, counter_trace_projects, sameCount, sameOriginalCommands]

/-- The branch command writes a hidden bit that can affect the next original count. -/
noncomputable def delayedTransition (branch : Bool) (start : CounterState) : PMF CounterState :=
  PMF.pure (if start.2 then start.1 + 1 else start.1, branch)

theorem delayed_feedback_first_read_law (branch : Bool) :
    trace delayedTransition Prod.fst ((0, false) : CounterState) [branch] = PMF.pure [0] := by
  rw [trace_singleton, delayedTransition, PMF.pure_map]
  rfl

theorem delayed_feedback_two_step_laws :
    trace delayedTransition Prod.fst ((0, false) : CounterState) [false, false] = PMF.pure [0, 0] ∧
      trace delayedTransition Prod.fst ((0, false) : CounterState) [true, false] = PMF.pure [0, 1] := by
  constructor <;> simp [trace, delayedTransition, PMF.pure_map]

theorem delayed_feedback_same_first_read_and_different_two_step_traces :
    trace delayedTransition Prod.fst ((0, false) : CounterState) [false] =
      trace delayedTransition Prod.fst ((0, false) : CounterState) [true] ∧
      [false, false].map originalAction = [true, false].map originalAction ∧
      trace delayedTransition Prod.fst ((0, false) : CounterState) [false, false] ≠
        trace delayedTransition Prod.fst ((0, false) : CounterState) [true, false] := by
  refine ⟨(delayed_feedback_first_read_law false).trans (delayed_feedback_first_read_law true).symm, rfl, ?_⟩
  rw [delayed_feedback_two_step_laws.1, delayed_feedback_two_step_laws.2]
  intro equal
  have atZero := congrArg (fun law : PMF (List ℕ) => law [0, 0]) equal
  simp at atZero

end VerifiedIdent.Examples.CountableTrace
