import VerifiedIdent.SourceState.Response
import VerifiedIdent.Time.Clock

namespace VerifiedIdent.Hierarchy

variable {View : Type v}

theorem step_descends_iff (model : SourceModel Raw Action Observation)
    (readout : model.State → View) (action : Action) :
    (∃ step : Clock.Reading readout → Clock.Reading readout,
      (∀ state, step (Clock.read readout state) = Clock.read readout (model.act action state)) ∧
      ∀ other : Clock.Reading readout → Clock.Reading readout,
        (∀ state, other (Clock.read readout state) = Clock.read readout (model.act action state)) →
          other = step) ↔
      ∀ first second, readout first = readout second →
        readout (model.act action first) = readout (model.act action second) := by
  rw [Clock.decode_iff readout (fun state => Clock.read readout (model.act action state))]
  constructor
  · intro stable first second equal
    exact congrArg Subtype.val (stable first second equal)
  · intro stable first second equal
    exact Subtype.ext (stable first second equal)

theorem run_descends (model : SourceModel Raw Action Observation)
    (readout : model.State → View) (lowerAct : Action → Clock.Reading readout → Clock.Reading readout)
    (compatible : ∀ action state,
      lowerAct action (Clock.read readout state) = Clock.read readout (model.act action state))
    (actions : List Action) (state : model.State) :
    actions.foldl (fun reading action => lowerAct action reading) (Clock.read readout state) =
      Clock.read readout (model.run actions state) := by
  induction actions generalizing state with
  | nil => rfl
  | cons action rest ih =>
    simp only [List.foldl_cons]
    rw [compatible action state]
    exact ih (model.act action state)

theorem response_preserved_by_run (model : SourceModel Raw Action Observation)
    (initialActions : List Action) (first second : model.State)
    (equal : model.response first = model.response second) :
    model.response (model.run initialActions first) = model.response (model.run initialActions second) := by
  funext continuation
  change model.observe (model.run continuation (model.run initialActions first)) =
    model.observe (model.run continuation (model.run initialActions second))
  rw [← model.run_append, ← model.run_append]
  exact congrFun equal (initialActions ++ continuation)

end VerifiedIdent.Hierarchy
