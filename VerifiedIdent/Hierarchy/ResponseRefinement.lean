import VerifiedIdent.Branching.Projected
import VerifiedIdent.Hierarchy.Dynamics
import VerifiedIdent.Hierarchy.ObservationDynamics

namespace VerifiedIdent.Hierarchy

theorem response_refines_observation (model : SourceModel Raw Action Observation) :
    Refines model.response model.observe :=
  fun _ _ same => congrFun same []

theorem response_preserves_fibers (model : SourceModel Raw Action Observation) (action : Action) :
    PreservesFibers (model.act action) model.response :=
  fun first second same => response_preserved_by_run model [action] first second same

theorem stable_refines_response_iff (model : SourceModel Raw Action Observation)
    (readout : model.State → View) (stable : ∀ action, PreservesFibers (model.act action) readout) :
    Refines readout model.response ↔ Refines readout model.observe := by
  constructor
  · intro refines
    exact refines_trans refines (response_refines_observation model)
  · intro refines first second same
    funext actions
    exact refines _ _ (Branching.run_preserves_projection model readout stable actions first second same)

theorem observation_stable_iff_refines_response (model : SourceModel Raw Action Observation) :
    (∀ action, PreservesFibers (model.act action) model.observe) ↔ Refines model.observe model.response := by
  constructor
  · intro stable
    exact (stable_refines_response_iff model model.observe stable).mpr (refines_refl model.observe)
  · intro refines action first second same
    exact congrFun (refines first second same) [action]

end VerifiedIdent.Hierarchy
