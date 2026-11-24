import GCT.Generator.Basic

namespace GCT.Branching

theorem law_inherited (model : SourceModel Raw Action Observation) (law : model.State → Prop)
    (closed : ∀ action state, law state → law (model.act action state))
    (suffix : List Action) (state : model.State) (holds : law state) :
    law (model.run suffix state) := by
  induction suffix generalizing state with
  | nil => exact holds
  | cons action rest ih =>
    exact ih (model.act action state) (closed action state holds)

theorem same_continuations_iff (model : SourceModel Raw Action Observation)
    (origin : model.State) (first second : List Action) :
    (∀ suffix, model.run (first ++ suffix) origin = model.run (second ++ suffix) origin) ↔
      model.run first origin = model.run second origin := by
  constructor
  · intro same
    simpa using same []
  · intro merged suffix
    rw [model.run_append, model.run_append, merged]

end GCT.Branching
