import GCT.Generator.Basic

namespace GCT.Energy

theorem preserves_runs_iff (model : SourceModel Raw Action Observation)
    (quantity : model.State → Value) :
    (∀ actions state, quantity (model.run actions state) = quantity state) ↔
      ∀ action state, quantity (model.act action state) = quantity state := by
  constructor
  · intro preserves action state
    exact preserves [action] state
  · intro preserves actions state
    induction actions generalizing state with
    | nil => rfl
    | cons action rest ih =>
      exact (ih (model.act action state)).trans (preserves action state)

end GCT.Energy
