import VerifiedIdent.SourceState.Response

namespace VerifiedIdent.Examples.ChannelConfounding

noncomputable def model : SourceModel (Bool × Bool × Bool) Bool (Bool × Bool) where
  admissible := fun _ => True
  act := fun forced state => ⟨(state.val.1, state.val.2.1, forced), True.intro⟩
  observe := fun state =>
    (state.val.2.2, if state.val.1 then state.val.2.2 else state.val.2.1)

noncomputable def initial (direct factor : Bool) : model.State :=
  ⟨(direct, factor, factor), True.intro⟩

noncomputable def pairedReceiver (state : model.State) : Bool × Bool :=
  ((model.observe (model.act false state)).2, (model.observe (model.act true state)).2)

theorem passive_readouts_agree (factor : Bool) :
    model.observe (initial false factor) = model.observe (initial true factor) := rfl

theorem paired_receivers (factor : Bool) :
    pairedReceiver (initial false factor) = (factor, factor) ∧
      pairedReceiver (initial true factor) = (false, true) :=
  ⟨rfl, rfl⟩

theorem paired_receivers_distinguish (commonFactor directFactor : Bool) :
    pairedReceiver (initial false commonFactor) ≠ pairedReceiver (initial true directFactor) := by
  rw [(paired_receivers commonFactor).1, (paired_receivers directFactor).2]
  intro same
  have impossible : false = true := (congrArg Prod.fst same).symm.trans (congrArg Prod.snd same)
  cases impossible

theorem controlled_responses_differ (factor : Bool) :
    model.response (initial false factor) ≠ model.response (initial true factor) := by
  intro same
  have receivers : factor = !factor := congrArg Prod.snd (congrFun same [!factor])
  cases factor <;> cases receivers

theorem varying_factor_can_mimic (forced factor : Bool) :
    model.observe (model.act forced (initial false forced)) =
      model.observe (model.act forced (initial true factor)) := rfl

end VerifiedIdent.Examples.ChannelConfounding
