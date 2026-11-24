import GCT.Causality.Stability

namespace GCT.Examples.RegionStability

noncomputable def model : SourceModel (Nat × Bool) Bool Nat where
  admissible := fun _ => True
  act := fun toggle state =>
    ⟨(state.val.1 - 1, if toggle then !state.val.2 else state.val.2), True.intro⟩
  observe := fun state => state.val.1

theorem zero_count_within_budget (actions : List Bool) (state : model.State)
    (enough : state.val.1 ≤ actions.length) : (model.run actions state).val.1 = 0 := by
  apply GCT.Causality.mem_region_after_bound model (fun point => point.val.1)
    (fun point => point.val.1 = 0) (fun _ zero => zero) _ _ actions state enough
  · intro _ point zero
    change point.val.1 - 1 = 0
    rw [zero]
  · intro _ point outside
    change point.val.1 - 1 < point.val.1
    change point.val.1 ≠ 0 at outside
    omega

example : (model.act true ⟨(0, false), True.intro⟩).val = (0, true) := rfl

noncomputable def stalled : SourceModel (Nat × Bool) Bool Nat :=
  { model with act := fun toggle state =>
      ⟨(state.val.1, if toggle then !state.val.2 else state.val.2), True.intro⟩ }

example (action : Bool) (state : stalled.State) (zero : state.val.1 = 0) :
    (stalled.act action state).val.1 = 0 := zero

example : (stalled.run [true] ⟨(1, false), True.intro⟩).val = (1, true) := rfl

noncomputable def escaping : SourceModel (Nat × Bool) Bool Nat :=
  { model with act := fun _ state =>
      ⟨(if state.val.1 = 0 then 1 else 0, state.val.2), True.intro⟩ }

example (action : Bool) (state : escaping.State) (outside : state.val.1 ≠ 0) :
    (escaping.act action state).val.1 < state.val.1 := by
  change (if state.val.1 = 0 then 1 else 0) < state.val.1
  simpa [outside] using Nat.pos_of_ne_zero outside

example : (escaping.run [false, false] ⟨(1, false), True.intro⟩).val.1 = 1 := rfl

end GCT.Examples.RegionStability
