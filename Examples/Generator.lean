import Examples.SourceState
import VerifiedIdent.Generator.Basic

namespace VerifiedIdent.Examples.Generator

noncomputable def model : SourceModel (Bool × Bool) Bool Bool :=
  { SourceState.model with
    act := fun toggle state =>
      if toggle then SourceState.model.act true state else ⟨(false, true), rfl⟩ }

private noncomputable def low : model.State := ⟨(false, true), rfl⟩
private noncomputable def high : model.State := ⟨(true, true), rfl⟩

theorem reset_then_flip (state : model.State) : model.run [false, true] state = high :=
  (model.run_append [false] [true] state).trans rfl

example (state : model.State) : model.observe (model.run [false, true] state) = true :=
  congrArg model.observe (reset_then_flip state)

example : model.run [true, false] low = low := rfl

example : model.run [] high = high := rfl

theorem reset_then_flip_has_no_primitive :
    ¬ ∃ action : Bool, ∀ state : model.State, model.act action state = model.run [false, true] state := by
  intro ⟨action, agrees⟩
  cases action with
  | false =>
    have impossible : false = true := congrArg model.observe (agrees low)
    cases impossible
  | true =>
    have impossible : false = true := congrArg model.observe (agrees high)
    cases impossible

theorem reset_collision :
    ∃ first second : model.State, first ≠ second ∧ model.act false first = model.act false second := by
  refine ⟨low, high, ?_, rfl⟩
  intro equal
  have impossible : false = true := congrArg model.observe equal
  cases impossible

end VerifiedIdent.Examples.Generator
