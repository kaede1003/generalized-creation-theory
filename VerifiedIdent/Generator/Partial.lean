import VerifiedIdent.Generator.Basic

namespace VerifiedIdent.Generator.Partial

def run (step : Action → State → Option State) : List Action → State → Option State
  | [], state => some state
  | action :: rest, state =>
    match step action state with
    | none => none
    | some next => run step rest next

theorem run_append (step : Action → State → Option State) (first second : List Action)
    (state : State) :
    run step (first ++ second) state = (run step first state).bind (run step second) := by
  induction first generalizing state with
  | nil => rfl
  | cons action rest ih =>
    cases result : step action state <;> simp [run, result, ih]

theorem run_append_some_iff (step : Action → State → Option State) (first second : List Action)
    (start finish : State) :
    run step (first ++ second) start = some finish ↔
      ∃ middle, run step first start = some middle ∧ run step second middle = some finish := by
  rw [run_append]
  cases run step first start <;> simp

theorem run_lifts_total (model : SourceModel Raw Action Observation) (actions : List Action)
    (state : model.State) :
    run (fun action point => some (model.act action point)) actions state =
      some (model.run actions state) := by
  induction actions generalizing state with
  | nil => rfl
  | cons action rest ih => exact ih (model.act action state)

end VerifiedIdent.Generator.Partial
