import VerifiedIdent.Hierarchy.CommonObservation
import Examples.ObservationOrder

namespace VerifiedIdent.Examples.CommonObservation

open VerifiedIdent.Hierarchy
open VerifiedIdent.Examples.ObservationOrder (State coordinates)

theorem coordinates_common_constant (first second : State) :
    commonReadout coordinates first = commonReadout coordinates second := by
  let middle : State := (first.1, second.2)
  apply (common_eq_iff_chain coordinates first second).mpr
  have firstEdge : ∃ index, coordinates index first = coordinates index middle := ⟨false, rfl⟩
  have secondEdge : ∃ index, coordinates index middle = coordinates index second := ⟨true, rfl⟩
  exact (Relation.ReflTransGen.single firstEdge).tail secondEdge

theorem common_equality_can_require_chain :
    commonReadout coordinates (false, 0) = commonReadout coordinates (true, 1) ∧
      ¬ ∃ index, coordinates index (false, 0) = coordinates index (true, 1) := by
  refine ⟨coordinates_common_constant _ _, ?_⟩
  rintro ⟨index, same⟩
  cases index <;> cases same

theorem targets_recoverable_from_both_coordinates_are_constant {Value : Type u} (target : State → Value)
    (left : Refines (coordinates false) target) (right : Refines (coordinates true) target)
    (first second : State) : target first = target second := by
  apply (common_refines_iff coordinates target).mpr _ first second
    (coordinates_common_constant first second)
  intro index
  cases index with
  | false => exact left
  | true => exact right

abbrev TaggedState := Bool × Bool × Bool

def taggedObservation (index : Bool) (state : TaggedState) : Bool × Bool :=
  (state.1, if index then state.2.2 else state.2.1)

theorem tagged_common_eq_iff (first second : TaggedState) :
    commonReadout taggedObservation first = commonReadout taggedObservation second ↔ first.1 = second.1 := by
  constructor
  · intro same
    have all : ∀ index, Refines (taggedObservation index) (Prod.fst : TaggedState → Bool) :=
      fun _ _ _ equal => congrArg (Prod.fst : Bool × Bool → Bool) equal
    exact (common_refines_iff taggedObservation Prod.fst).mpr all first second same
  · intro tagsAgree
    let middle : TaggedState := (first.1, first.2.1, second.2.2)
    exact (observation_refines_common taggedObservation false first middle rfl).trans
      (observation_refines_common taggedObservation true middle second (Prod.ext tagsAgree rfl))

theorem empty_family_common_recovers_state :
    Refines (commonReadout (fun _ : Empty => (Prod.fst : State → Bool))) (id : State → State) :=
  (common_refines_iff _ _).mpr fun index => index.elim

end VerifiedIdent.Examples.CommonObservation
