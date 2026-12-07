import VerifiedIdent.SourceState.Basic

namespace VerifiedIdent.Examples.SourceState

noncomputable def model : SourceModel (Bool × Bool) Bool Bool where
  admissible := fun state => state.2 = true
  act toggle state :=
    let payload := if toggle then !state.val.1 else state.val.1
    ⟨(payload, state.val.2), state.property⟩
  observe := fun state => state.val.1

theorem exists_observable_transition :
    ∃ start finish : model.State,
      model.act true start = finish ∧ model.observe start ≠ model.observe finish := by
  let start : model.State := ⟨(false, true), rfl⟩
  let finish : model.State := ⟨(true, true), rfl⟩
  refine ⟨start, finish, rfl, ?_⟩
  change false ≠ true
  decide

theorem invalid_state : ¬ model.admissible (false, false) := by
  change false ≠ true
  decide

noncomputable def emptyModel : SourceModel (Bool × Bool) Bool Bool where
  admissible := fun state => state.2 = true ∧ state.2 = false
  act := fun _ state => state
  observe := fun state => state.val.1

theorem empty_has_no_state : ¬ Nonempty emptyModel.State := by
  intro ⟨state⟩
  have impossible : true = false := state.property.1.symm.trans state.property.2
  cases impossible

noncomputable def blindModel : SourceModel (Bool × Bool) Bool Bool :=
  { model with observe := fun _ => false }

theorem blind_has_no_observable_transition :
    ¬ ∃ start finish : blindModel.State,
      blindModel.act true start = finish ∧ blindModel.observe start ≠ blindModel.observe finish := by
  intro ⟨_, _, _, different⟩
  exact different rfl

end VerifiedIdent.Examples.SourceState
