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

end GCT.Energy
