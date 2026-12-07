import Examples.Response
import VerifiedIdent.Hierarchy.Dynamics

namespace VerifiedIdent.Examples.ProjectedDynamics

open VerifiedIdent.Examples.Response (swapModel frozenModel)
open VerifiedIdent.Hierarchy

theorem first_bit_has_no_compatible_step :
    ¬ ∃ step : VerifiedIdent.Clock.Reading swapModel.observe → VerifiedIdent.Clock.Reading swapModel.observe,
      ∀ state, step (VerifiedIdent.Clock.read swapModel.observe state) =
        VerifiedIdent.Clock.read swapModel.observe (swapModel.act () state) := by
  let first : swapModel.State := ⟨(false, false), True.intro⟩
  let second : swapModel.State := ⟨(false, true), True.intro⟩
  intro ⟨step, correct⟩
  have same : VerifiedIdent.Clock.read swapModel.observe first = VerifiedIdent.Clock.read swapModel.observe second :=
    Subtype.ext rfl
  have impossible : false = true :=
    congrArg Subtype.val ((correct first).symm.trans ((congrArg step same).trans (correct second)))
  cases impossible

example :
    ∃ step : VerifiedIdent.Clock.Reading (fun state : swapModel.State => state.val) →
        VerifiedIdent.Clock.Reading (fun state : swapModel.State => state.val),
      ∀ state, step (VerifiedIdent.Clock.read (fun state : swapModel.State => state.val) state) =
        VerifiedIdent.Clock.read (fun state : swapModel.State => state.val) (swapModel.act () state) := by
  obtain ⟨step, correct, _⟩ :=
    (step_descends_iff swapModel (fun state => state.val) ()).2 fun first second same =>
      congrArg (fun state => (swapModel.act () state).val) (Subtype.ext same : first = second)
  exact ⟨step, correct⟩

example :
    ∃ step : VerifiedIdent.Clock.Reading frozenModel.observe → VerifiedIdent.Clock.Reading frozenModel.observe,
      ∀ state, step (VerifiedIdent.Clock.read frozenModel.observe state) =
        VerifiedIdent.Clock.read frozenModel.observe (frozenModel.act () state) :=
  ⟨id, fun _ => rfl⟩

end VerifiedIdent.Examples.ProjectedDynamics
