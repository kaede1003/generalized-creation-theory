import VerifiedIdent.SourceState.Response

namespace VerifiedIdent.Examples.Response

noncomputable def swapModel : SourceModel (Bool × Bool) Unit Bool where
  admissible := fun _ => True
  act := fun _ state => ⟨(state.val.2, state.val.1), True.intro⟩
  observe := fun state => state.val.1

theorem swap_response_separates (first second : swapModel.State)
    (equal : swapModel.response first = swapModel.response second) : first = second := by
  have firstBit : first.val.1 = second.val.1 := congrFun equal []
  have secondBit : first.val.2 = second.val.2 := congrFun equal [()]
  exact Subtype.ext (Prod.ext firstBit secondBit)

example : ∃ decode : swapModel.ResponseClass → swapModel.State,
    ∀ state, decode (swapModel.responseClass state) = state := by
  obtain ⟨decode, correct, _⟩ :=
    (swapModel.factor_response_iff id).2 swap_response_separates
  exact ⟨decode, correct⟩

noncomputable def frozenModel : SourceModel (Bool × Bool) Unit Bool :=
  { swapModel with act := fun _ state => state }

private theorem frozen_run (actions : List Unit) (state : frozenModel.State) :
    frozenModel.run actions state = state := by
  induction actions with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem frozen_second_bit_not_recoverable :
    ¬ ∃ decode : frozenModel.ResponseClass → Bool,
      ∀ state, decode (frozenModel.responseClass state) = state.val.2 := by
  let first : frozenModel.State := ⟨(false, false), True.intro⟩
  let second : frozenModel.State := ⟨(false, true), True.intro⟩
  have equal : frozenModel.response first = frozenModel.response second := by
    funext actions
    change frozenModel.observe (frozenModel.run actions first) =
      frozenModel.observe (frozenModel.run actions second)
    rw [frozen_run actions first, frozen_run actions second]
    rfl
  have sameClass : frozenModel.responseClass first = frozenModel.responseClass second :=
    Quotient.sound equal
  intro ⟨decode, correct⟩
  have impossible : false = true :=
    (correct first).symm.trans ((congrArg decode sameClass).trans (correct second))
  cases impossible

example (model : SourceModel Raw Action Unit) (first second : model.State) :
    model.response first = model.response second := by
  funext actions
  exact Subsingleton.elim _ _

end VerifiedIdent.Examples.Response
