import VerifiedIdent.Generator.Basic

namespace VerifiedIdent.SourceModel

def response (model : SourceModel Raw Action Observation) (state : model.State)
    (actions : List Action) : Observation :=
  model.observe (model.run actions state)

noncomputable def responseSetoid (model : SourceModel Raw Action Observation) : Setoid model.State where
  r first second := model.response first = model.response second
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev ResponseClass (model : SourceModel Raw Action Observation) :=
  Quotient model.responseSetoid

abbrev responseClass (model : SourceModel Raw Action Observation) (state : model.State) :
    model.ResponseClass :=
  Quotient.mk model.responseSetoid state

theorem factor_response_iff (model : SourceModel Raw Action Observation) (target : model.State → Target) :
    (∃ decode : model.ResponseClass → Target,
      (∀ state, decode (model.responseClass state) = target state) ∧
      ∀ other : model.ResponseClass → Target,
        (∀ state, other (model.responseClass state) = target state) → other = decode) ↔
      ∀ first second, model.response first = model.response second → target first = target second := by
  constructor
  · intro ⟨decode, correct, _⟩ first second equal
    have sameClass : model.responseClass first = model.responseClass second := Quotient.sound equal
    exact (correct first).symm.trans ((congrArg decode sameClass).trans (correct second))
  · intro respects
    refine ⟨Quotient.lift target respects, fun _ => rfl, ?_⟩
    intro other correct
    funext cls
    exact Quotient.inductionOn cls correct

end VerifiedIdent.SourceModel
