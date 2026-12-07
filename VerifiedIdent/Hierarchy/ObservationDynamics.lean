import VerifiedIdent.Hierarchy.CommonObservation
import VerifiedIdent.Hierarchy.Relational

namespace VerifiedIdent.Hierarchy

variable {Index : Type u} {View : Index → Type v} {Source : Type w}

abbrev PreservesFibers (step : Source → Source) (observe : Source → Reading) : Prop :=
  Refines observe (observe ∘ step)

theorem joint_preserves_fibers (observations : (index : Index) → Source → View index)
    (step : Source → Source) (stable : ∀ index, PreservesFibers step (observations index)) :
    PreservesFibers step (jointReadout observations) := by
  intro first second same
  exact funext fun index => stable index first second (congrFun same index)

theorem common_preserves_fibers (observations : (index : Index) → Source → View index)
    (step : Source → Source) (stable : ∀ index, PreservesFibers step (observations index)) :
    PreservesFibers step (commonReadout observations) := by
  apply (common_refines_iff observations (commonReadout observations ∘ step)).mpr
  intro index first second same
  exact observation_refines_common observations index (step first) (step second) (stable index first second same)

theorem common_successor_readings (observations : (index : Index) → Source → View index)
    (step : Action → Source → Source → Prop)
    (stable : ∀ index, SameSuccessorReadings step (observations index)) :
    SameSuccessorReadings step (commonReadout observations) := by
  intro action first second same reading
  let reachesReading := fun start =>
    ∃ finish, step action start finish ∧ commonReadout observations finish = reading
  have transfer (start other : Source) (equal : commonReadout observations start = commonReadout observations other) :
      reachesReading start → reachesReading other := by
    have chain := (common_eq_iff_chain observations start other).mp equal
    clear equal
    intro reachable
    induction chain with
    | refl => exact reachable
    | tail _ edge ih =>
      obtain ⟨index, agrees⟩ := edge
      obtain ⟨finish, moves, arrives⟩ := ih
      obtain ⟨next, movesNext, sameReading⟩ :=
        (stable index action _ _ agrees (observations index finish)).mp ⟨finish, moves, rfl⟩
      have commonAgrees := observation_refines_common observations index next finish sameReading
      exact ⟨next, movesNext, commonAgrees.trans arrives⟩
  exact ⟨transfer first second same, transfer second first same.symm⟩

theorem joint_successor_readings_of_matching (observations : (index : Index) → Source → View index)
    (step : Action → Source → Source → Prop)
    (stable : ∀ index, SameSuccessorReadings step (observations index))
    (combine : ∀ action start candidate,
      (∀ index, ∃ next, step action start next ∧ observations index next = observations index candidate) →
      ∃ next, step action start next ∧ jointReadout observations next = jointReadout observations candidate) :
    SameSuccessorReadings step (jointReadout observations) := by
  intro action first second same reading
  let reachesReading := fun start =>
    ∃ finish, step action start finish ∧ jointReadout observations finish = reading
  have transfer (start other : Source) (equal : jointReadout observations start = jointReadout observations other) :
      reachesReading start → reachesReading other := by
    rintro ⟨finish, moves, arrives⟩
    have matched index := (stable index action start other (congrFun equal index) (observations index finish)).mp
      ⟨finish, moves, rfl⟩
    obtain ⟨next, movesNext, sameReading⟩ := combine action other finish matched
    exact ⟨next, movesNext, sameReading.trans arrives⟩
  exact ⟨transfer first second same, transfer second first same.symm⟩

end VerifiedIdent.Hierarchy
