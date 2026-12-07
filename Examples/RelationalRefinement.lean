import VerifiedIdent.Hierarchy.RelationalRefinement
import Examples.ObservationDynamics

namespace VerifiedIdent.Examples.RelationalRefinement

open VerifiedIdent.Generator.Relational VerifiedIdent.Hierarchy

abbrev State := Fin 7

noncomputable def leftRoot : State := 0

noncomputable def rightRoot : State := 1

def step (_ : Unit) (start finish : State) : Prop :=
  (start = 0 ∧ finish = 2) ∨
    (start = 1 ∧ (finish = 3 ∨ finish = 4)) ∨
    (start = 2 ∧ (finish = 5 ∨ finish = 6)) ∨
    (start = 3 ∧ finish = 5) ∨
    (start = 4 ∧ finish = 6)

def observe (point : State) : Bool := decide (point.val = 6)

private theorem through_left_root (action : Unit) (suffix : List Unit) (finish : State) :
    Reaches step (action :: suffix) leftRoot finish ↔ Reaches step suffix 2 finish := by
  simp [Reaches, step, leftRoot]

private theorem through_right_root (action : Unit) (suffix : List Unit) (finish : State) :
    Reaches step (action :: suffix) rightRoot finish ↔
      Reaches step suffix 3 finish ∨ Reaches step suffix 4 finish := by
  simp [Reaches, step, rightRoot, or_and_right, exists_or]

private theorem middle_endpoints_agree (action : Unit) (suffix : List Unit) (finish : State) :
    Reaches step (action :: suffix) 2 finish ↔
      Reaches step (action :: suffix) 3 finish ∨ Reaches step (action :: suffix) 4 finish := by
  simp [Reaches, step, or_and_right, exists_or]

theorem roots_agree_on_endpoint_readings (actions : List Unit) (reading : Bool) :
    (∃ finish, Reaches step actions leftRoot finish ∧ observe finish = reading) ↔
      ∃ finish, Reaches step actions rightRoot finish ∧ observe finish = reading := by
  cases actions with
  | nil => simp [Reaches, leftRoot, rightRoot, observe]
  | cons action rest =>
    simp only [through_left_root, through_right_root]
    cases rest with
    | nil =>
      have atTwo : observe 2 = false := rfl
      have atThree : observe 3 = false := rfl
      have atFour : observe 4 = false := rfl
      simp [Reaches, or_and_right, exists_or, atTwo, atThree, atFour]
    | cons _ _ => simp only [middle_endpoints_agree]

theorem stable_refinements_separate_roots (readout : State → View)
    (stable : SameSuccessorReadings step readout) (refines : Refines readout observe) :
    readout leftRoot ≠ readout rightRoot := by
  intro sameRoots
  obtain ⟨next, fromRight, sameNext⟩ :=
    (stable () leftRoot rightRoot sameRoots (readout 2)).mp ⟨2, by simp [step, leftRoot], rfl⟩
  have rightSuccessors : next = 3 ∨ next = 4 := by simpa [step, rightRoot] using fromRight
  rcases rightSuccessors with rfl | rfl
  · obtain ⟨finish, fromThree, sameFinish⟩ :=
      (stable () 2 3 sameNext.symm (readout 6)).mp ⟨6, by simp [step], rfl⟩
    have atFive : finish = 5 := by simpa [step] using fromThree
    subst finish
    exact Bool.false_ne_true (refines 5 6 sameFinish)
  · obtain ⟨finish, fromFour, sameFinish⟩ :=
      (stable () 2 4 sameNext.symm (readout 5)).mp ⟨5, by simp [step], rfl⟩
    have atSix : finish = 6 := by simpa [step] using fromFour
    subst finish
    exact Bool.false_ne_true (refines 6 5 sameFinish).symm

theorem endpoint_response_loses_branch_matching :
    endpointResponse step observe leftRoot = endpointResponse step observe rightRoot ∧
      branchingReadout step observe leftRoot ≠ branchingReadout step observe rightRoot := by
  refine ⟨?_, stable_refinements_separate_roots _ (branching_readout_stable step observe)
    (branching_readout_refines_observation step observe)⟩
  funext actions reading
  exact propext (roots_agree_on_endpoint_readings actions reading)

theorem endpoint_response_not_stable : ¬ SameSuccessorReadings step (endpointResponse step observe) := by
  intro stable
  obtain ⟨equal, different⟩ := endpoint_response_loses_branch_matching
  have refines := (endpoint_response_stable_iff_refines_branching step observe).mp stable
  exact different (refines leftRoot rightRoot equal)

open VerifiedIdent.Examples.CommonObservation (TaggedState)
open VerifiedIdent.Examples.ObservationDynamics (flipTagStep)

theorem branch_refinement_can_keep_exactly_a_shared_tag (first second : TaggedState) :
    branchingReadout flipTagStep Prod.fst first = branchingReadout flipTagStep Prod.fst second ↔
      first.1 = second.1 := by
  have stable : SameSuccessorReadings flipTagStep (Prod.fst : TaggedState → Bool) := by
    intro _ start finish same reading
    change start.1 = finish.1 at same
    simp only [flipTagStep, same]
  exact ⟨branching_readout_refines_observation flipTagStep Prod.fst first second,
    ((stable_readout_refines_branching_iff flipTagStep Prod.fst Prod.fst stable).mpr
      (refines_refl Prod.fst)) first second⟩

end VerifiedIdent.Examples.RelationalRefinement
