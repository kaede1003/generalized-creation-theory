import Examples.Response
import GCT.Hierarchy.Dynamics

namespace GCT.Examples.ProjectedDynamics

open GCT.Examples.Response (swapModel frozenModel)
open GCT.Hierarchy

theorem first_bit_has_no_compatible_step :
    ¬ ∃ step : GCT.Clock.Reading swapModel.observe → GCT.Clock.Reading swapModel.observe,
      ∀ state, step (GCT.Clock.read swapModel.observe state) =
        GCT.Clock.read swapModel.observe (swapModel.act () state) := by
  let first : swapModel.State := ⟨(false, false), True.intro⟩
  let second : swapModel.State := ⟨(false, true), True.intro⟩
  intro ⟨step, correct⟩
  have same : GCT.Clock.read swapModel.observe first = GCT.Clock.read swapModel.observe second :=
    Subtype.ext rfl
  have impossible : false = true :=
    congrArg Subtype.val ((correct first).symm.trans ((congrArg step same).trans (correct second)))
  cases impossible

example :
    ∃ step : GCT.Clock.Reading (fun state : swapModel.State => state.val) →
        GCT.Clock.Reading (fun state : swapModel.State => state.val),
      ∀ state, step (GCT.Clock.read (fun state : swapModel.State => state.val) state) =
        GCT.Clock.read (fun state : swapModel.State => state.val) (swapModel.act () state) := by
  obtain ⟨step, correct, _⟩ :=
    (step_descends_iff swapModel (fun state => state.val) ()).2 fun first second same =>
      congrArg (fun state => (swapModel.act () state).val) (Subtype.ext same : first = second)
  exact ⟨step, correct⟩

example :
    ∃ step : GCT.Clock.Reading frozenModel.observe → GCT.Clock.Reading frozenModel.observe,
      ∀ state, step (GCT.Clock.read frozenModel.observe state) =
        GCT.Clock.read frozenModel.observe (frozenModel.act () state) :=
  ⟨id, fun _ => rfl⟩

end GCT.Examples.ProjectedDynamics
