import VerifiedIdent.Hierarchy.ObservationDynamics

namespace VerifiedIdent.Hierarchy

open VerifiedIdent.Generator.Relational

variable {State : Type u} {Action : Type v} {Observation : Type w}

theorem successor_readings_stable_of_equivalent (step : Action → State → State → Prop)
    (firstRead : State → First) (secondRead : State → Second)
    (forward : Refines firstRead secondRead) (backward : Refines secondRead firstRead)
    (stable : SameSuccessorReadings step firstRead) : SameSuccessorReadings step secondRead := by
  intro action first second same reading
  have transfer (start other : State) (equal : secondRead start = secondRead other) :
      (∃ finish, step action start finish ∧ secondRead finish = reading) →
      ∃ finish, step action other finish ∧ secondRead finish = reading := by
    rintro ⟨finish, moves, arrives⟩
    obtain ⟨next, movesNext, equalNext⟩ :=
      (stable action start other (backward start other equal) (firstRead finish)).mp ⟨finish, moves, rfl⟩
    exact ⟨next, movesNext, (forward next finish equalNext).trans arrives⟩
  exact ⟨transfer first second same, transfer second first same.symm⟩

abbrev RelationalRefinement (step : Action → State → State → Prop) (observe : State → Observation) :=
  { partition : Setoid State // partition ≤ Setoid.ker observe ∧
    SameSuccessorReadings step (Quotient.mk partition) }

noncomputable def RelationalRefinement.ofReadout {View : Type z} (step : Action → State → State → Prop)
    (observe : State → Observation) (readout : State → View)
    (refines : Refines readout observe) (stable : SameSuccessorReadings step readout) :
    RelationalRefinement step observe := by
  refine ⟨Setoid.ker readout, (refines_iff_kernel_le readout observe).mp refines, ?_⟩
  exact successor_readings_stable_of_equivalent step readout (Quotient.mk (Setoid.ker readout))
    (fun _ _ same => Quotient.sound same) (fun _ _ same => Quotient.exact same) stable

theorem relational_refinement_nonempty (step : Action → State → State → Prop) (observe : State → Observation) :
    Nonempty (RelationalRefinement step observe) := by
  refine ⟨RelationalRefinement.ofReadout step observe id (fun _ _ same => congrArg observe same) ?_⟩
  intro _ first second same _
  change first = second at same
  subst second
  rfl

noncomputable def branchingReadout (step : Action → State → State → Prop) (observe : State → Observation) :=
  commonReadout (fun refinement : RelationalRefinement step observe => Quotient.mk refinement.val)

theorem branching_readout_refines_observation (step : Action → State → State → Prop)
    (observe : State → Observation) : Refines (branchingReadout step observe) observe := by
  apply (common_refines_iff (fun refinement : RelationalRefinement step observe => Quotient.mk refinement.val)
    observe).mpr
  intro refinement first second same
  exact refinement.property.1 (Quotient.exact same)

theorem branching_readout_stable (step : Action → State → State → Prop) (observe : State → Observation) :
    SameSuccessorReadings step (branchingReadout step observe) :=
  common_successor_readings (fun refinement : RelationalRefinement step observe => Quotient.mk refinement.val)
    step (fun refinement => refinement.property.2)

theorem stable_readout_refines_branching_iff (step : Action → State → State → Prop)
    (observe : State → Observation) {View : Type z} (readout : State → View)
    (stable : SameSuccessorReadings step readout) :
    Refines readout (branchingReadout step observe) ↔ Refines readout observe := by
  constructor
  · intro refines
    exact refines_trans refines (branching_readout_refines_observation step observe)
  · intro refines first second equal
    let candidate := RelationalRefinement.ofReadout step observe readout refines stable
    exact observation_refines_common
      (fun refinement : RelationalRefinement step observe => Quotient.mk refinement.val)
      candidate first second (Quotient.sound equal)

def endpointResponse (step : Action → State → State → Prop) (observe : State → Observation)
    (start : State) (actions : List Action) (reading : Observation) : Prop :=
  ∃ finish, Reaches step actions start finish ∧ observe finish = reading

theorem endpoint_response_refines_observation (step : Action → State → State → Prop)
    (observe : State → Observation) : Refines (endpointResponse step observe) observe := by
  intro first second same
  have emptyWord := congrFun (congrFun same []) (observe first)
  have reached : endpointResponse step observe first [] (observe first) := ⟨first, rfl, rfl⟩
  obtain ⟨finish, arrives, reads⟩ : endpointResponse step observe second [] (observe first) := emptyWord ▸ reached
  exact ((congrArg observe arrives).trans reads).symm

theorem stable_readout_refines_endpoint_response (step : Action → State → State → Prop)
    (observe : State → Observation) (readout : State → View)
    (stable : SameSuccessorReadings step readout) (refines : Refines readout observe) :
    Refines readout (endpointResponse step observe) := by
  intro first second same
  funext actions reading
  have transfer (start other : State) (equal : readout start = readout other) :
      endpointResponse step observe start actions reading → endpointResponse step observe other actions reading := by
    rintro ⟨finish, reaches, predicted⟩
    have projected := reaches_projects step readout actions start finish reaches
    rw [equal] at projected
    obtain ⟨next, reachesNext, equalNext⟩ :=
      (projected_reaches_iff step readout stable actions other (readout finish)).mp projected
    exact ⟨next, reachesNext, (refines next finish equalNext).trans predicted⟩
  exact propext ⟨transfer first second same, transfer second first same.symm⟩

theorem branching_readout_refines_endpoint_response (step : Action → State → State → Prop)
    (observe : State → Observation) : Refines (branchingReadout step observe) (endpointResponse step observe) :=
  stable_readout_refines_endpoint_response step observe _ (branching_readout_stable step observe)
    (branching_readout_refines_observation step observe)

theorem endpoint_response_stable_iff_refines_branching (step : Action → State → State → Prop)
    (observe : State → Observation) :
    SameSuccessorReadings step (endpointResponse step observe) ↔
      Refines (endpointResponse step observe) (branchingReadout step observe) := by
  constructor
  · intro stable
    exact (stable_readout_refines_branching_iff step observe _ stable).mpr
      (endpoint_response_refines_observation step observe)
  · intro refines
    exact successor_readings_stable_of_equivalent step _ _ (branching_readout_refines_endpoint_response step observe)
      refines (branching_readout_stable step observe)

end VerifiedIdent.Hierarchy
