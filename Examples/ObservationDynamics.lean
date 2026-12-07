import VerifiedIdent.Hierarchy.ObservationDynamics
import Examples.CommonObservation

namespace VerifiedIdent.Examples.ObservationDynamics

open VerifiedIdent.Hierarchy
open VerifiedIdent.Examples.CommonObservation (TaggedState taggedObservation)

abbrev State := Bool × Bool × Bool

def visible (index : Bool) (state : State) : Bool := if index then state.2.1 else state.1

def flipBoth (state : State) : State := (!state.1, !state.2.1, state.2.2)

theorem flip_both_respects_readouts :
    PreservesFibers flipBoth (jointReadout visible) ∧ PreservesFibers flipBoth (commonReadout visible) := by
  have stable (index : Bool) : PreservesFibers flipBoth (visible index) := by
    intro first second same
    cases index <;> exact congrArg Bool.not same
  exact ⟨joint_preserves_fibers visible flipBoth stable, common_preserves_fibers visible flipBoth stable⟩

def parityStep (_ : Unit) (start finish : State) : Prop :=
  finish.2.1 = (finish.1 ^^ start.2.2) ∧ finish.2.2 = false

theorem every_coordinate_reading_is_reachable (action : Unit) (index : Bool) (start : State) (reading : Bool) :
    ∃ next, parityStep action start next ∧ visible index next = reading := by
  cases index with
  | false => exact ⟨(reading, reading ^^ start.2.2, false), ⟨rfl, rfl⟩, rfl⟩
  | true =>
    refine ⟨(reading ^^ start.2.2, reading, false), ⟨?_, rfl⟩, rfl⟩
    change reading = ((reading ^^ start.2.2) ^^ start.2.2)
    cases reading <;> cases start.2.2 <;> rfl

theorem coordinate_successors_stable (index : Bool) : SameSuccessorReadings parityStep (visible index) := by
  intro action first second _ reading
  exact ⟨fun _ => every_coordinate_reading_is_reachable action index second reading,
    fun _ => every_coordinate_reading_is_reachable action index first reading⟩

theorem joint_successors_not_stable : ¬ SameSuccessorReadings parityStep (jointReadout visible) := by
  intro stable
  let zero : State := (false, false, false)
  have matched := (stable () zero (false, false, true) rfl (jointReadout visible zero)).mp
    ⟨zero, ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨next, allowed, same⟩ := matched
  have first : next.1 = false := congrFun same false
  have second : next.2.1 = false := congrFun same true
  have parity : next.2.1 = (next.1 ^^ true) := allowed.1
  rw [first, second] at parity
  cases parity

def flipTagStep (_ : Unit) (start finish : TaggedState) : Prop := finish.1 = !start.1

theorem tagged_components_stable (index : Bool) : SameSuccessorReadings flipTagStep (taggedObservation index) := by
  intro _ first second same reading
  have tags : first.1 = second.1 := congrArg (Prod.fst : Bool × Bool → Bool) same
  simp only [flipTagStep, tags]

theorem shared_tag_successors_stable : SameSuccessorReadings flipTagStep (commonReadout taggedObservation) :=
  common_successor_readings taggedObservation flipTagStep tagged_components_stable

theorem tag_successors_can_be_matched_jointly : SameSuccessorReadings flipTagStep (jointReadout taggedObservation) := by
  apply joint_successor_readings_of_matching taggedObservation flipTagStep tagged_components_stable
  intro action start candidate each
  obtain ⟨next, moves, agrees⟩ := each false
  have tags : next.1 = candidate.1 := congrArg (Prod.fst : Bool × Bool → Bool) agrees
  exact ⟨candidate, tags.symm.trans moves, rfl⟩

end VerifiedIdent.Examples.ObservationDynamics
