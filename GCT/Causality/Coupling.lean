import GCT.Generator.Basic

namespace GCT.Causality

theorem equal_length_outputs_iff (model : SourceModel Raw Action Observation)
    (lift : Control → Action) (project : model.State → Low) :
    (∀ first second : List Control, first.length = second.length →
      ∀ state other, project state = project other →
        project (model.run (first.map lift) state) =
          project (model.run (second.map lift) other)) ↔
      (∀ control state other, project state = project other →
        project (model.act (lift control) state) = project (model.act (lift control) other)) ∧
      (∀ state first second,
        project (model.act (lift first) state) = project (model.act (lift second) state)) := by
  constructor
  · intro histories
    exact ⟨fun control state other same => histories [control] [control] rfl state other same,
      fun state first second => histories [first] [second] rfl state state rfl⟩
  · intro ⟨stable, silent⟩ first
    induction first with
    | nil =>
      intro second sameLength state other same
      cases second with
      | nil => exact same
      | cons _ _ => cases sameLength
    | cons control rest ih =>
      intro second sameLength state other same
      cases second with
      | nil => cases sameLength
      | cons otherControl otherRest =>
        have nextReadsAgree :=
          (stable control state other same).trans (silent other control otherControl)
        exact ih otherRest (Nat.succ.inj sameLength) _ _ nextReadsAgree

end GCT.Causality
