import VerifiedIdent.SourceState.Basic

namespace VerifiedIdent.SourceModel

def run (model : SourceModel Raw Action Observation) : List Action → model.State → model.State
  | [], state => state
  | action :: rest, state => model.run rest (model.act action state)

theorem run_append (model : SourceModel Raw Action Observation) (first second : List Action)
    (state : model.State) :
    model.run (first ++ second) state = model.run second (model.run first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons action rest ih => exact ih (model.act action state)

end VerifiedIdent.SourceModel
