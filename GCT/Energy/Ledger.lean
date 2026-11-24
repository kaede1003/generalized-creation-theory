import GCT.Generator.Basic

namespace GCT.Energy

def flowAlong (model : SourceModel Raw Action Observation) (flux : Action → model.State → Int) :
    List Action → model.State → Int
  | [], _ => 0
  | action :: rest, state =>
    flux action state + flowAlong model flux rest (model.act action state)

theorem balance_iff (model : SourceModel Raw Action Observation) (stock : model.State → Int)
    (flux : Action → model.State → Int) :
    (∀ actions state,
      stock (model.run actions state) = stock state + flowAlong model flux actions state) ↔
      ∀ action state, stock (model.act action state) = stock state + flux action state := by
  constructor
  · intro balances action state
    simpa [SourceModel.run, flowAlong] using balances [action] state
  · intro step actions state
    induction actions generalizing state with
    | nil => simp [SourceModel.run, flowAlong]
    | cons action rest ih =>
      change stock (model.run rest (model.act action state)) =
        stock state + (flux action state + flowAlong model flux rest (model.act action state))
      rw [ih, step, Int.add_assoc]

theorem potential_drop_bound_iff (model : SourceModel Raw Action Observation)
    (potential : model.State → Int) (cost : Action → model.State → Int) :
    (∀ actions state, potential state - potential (model.run actions state) ≤
      flowAlong model cost actions state) ↔
    ∀ action state, potential state - potential (model.act action state) ≤ cost action state := by
  constructor
  · intro bound action state
    simpa [SourceModel.run, flowAlong] using bound [action] state
  · intro step actions state
    induction actions generalizing state with
    | nil => simp [SourceModel.run, flowAlong]
    | cons action rest ih =>
      have firstBound := step action state
      have restBound := ih (model.act action state)
      simp only [SourceModel.run, flowAlong]
      omega

end GCT.Energy
