import VerifiedIdent.Hierarchy.ObservationOrder

namespace VerifiedIdent.Examples.ObservationOrder

open VerifiedIdent.Hierarchy

abbrev State := Bool × Nat

def View : Bool → Type
  | false => Bool
  | true => Nat

noncomputable def coordinates : (index : Bool) → State → View index
  | false, state => state.1
  | true, state => state.2

theorem coordinates_incomparable :
    ¬ Refines (coordinates false) (coordinates true) ∧
      ¬ Refines (coordinates true) (coordinates false) := by
  constructor
  · intro refines
    have impossible : (0 : Nat) = 1 := refines (false, 0) (false, 1) rfl
    cases impossible
  · intro refines
    have impossible : false = true := refines (false, 0) (true, 0) rfl
    cases impossible

theorem joint_coordinates_recover_state : Refines (jointReadout coordinates) (id : State → State) :=
  fun _ _ same => Prod.ext (congrFun same false) (congrFun same true)

theorem joint_strictly_refines_each (index : Bool) :
    Refines (jointReadout coordinates) (coordinates index) ∧
      ¬ Refines (coordinates index) (jointReadout coordinates) := by
  refine ⟨joint_refines coordinates index, ?_⟩
  intro reverse
  have all := (refines_joint_iff coordinates (coordinates index)).mp reverse
  cases index with
  | false => exact coordinates_incomparable.1 (all true)
  | true => exact coordinates_incomparable.2 (all false)

theorem option_encoding_same_kernel :
    Setoid.ker (some : Bool → Option Bool) = Setoid.ker (id : Bool → Bool) := by
  apply (mutual_refinement_iff_kernel_eq _ _).mp
  exact ⟨fun _ _ same => Option.some.inj same, fun _ _ same => congrArg some same⟩

theorem empty_family_is_refined_by_any (observe : State → Value) :
    Refines observe (jointReadout (fun _ : Empty => (Prod.fst : State → Bool))) :=
  (refines_joint_iff _ _).mpr (fun index => index.elim)

theorem empty_source_refines_without_total_extension :
    let fine : Empty → Unit := Empty.elim
    let coarse : Empty → Empty := id
    Refines fine coarse ∧ ¬ ∃ drop : Unit → Empty, Compatible fine coarse drop := by
  refine ⟨fun state => state.elim, ?_⟩
  rintro ⟨drop, _⟩
  exact (drop ()).elim

end VerifiedIdent.Examples.ObservationOrder
