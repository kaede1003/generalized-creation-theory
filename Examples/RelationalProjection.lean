import VerifiedIdent.Hierarchy.Relational

namespace VerifiedIdent.Examples.RelationalProjection

open VerifiedIdent.Hierarchy
open VerifiedIdent.Generator.Relational

def disjointEdges (label : Bool) (start finish : Fin 4) : Prop :=
  if label then start = 2 ∧ finish = 3 else start = 0 ∧ finish = 1

noncomputable def mergeMiddle (state : Fin 4) : Nat :=
  if state = 0 then 0 else if state = 3 then 2 else 1

theorem projected_path_can_be_spurious :
    Reaches (ProjectedStep disjointEdges mergeMiddle) [false, true] 0 2 ∧
      ¬ ∃ finish, Reaches disjointEdges [false, true] (0 : Fin 4) finish := by
  constructor
  · exact ⟨1, ⟨0, 1, rfl, ⟨rfl, rfl⟩, rfl⟩,
      ⟨2, ⟨2, 3, rfl, ⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
  · intro ⟨_, middle, first, _, second, _⟩
    have impossible : (1 : Fin 4) = 2 := first.2.symm.trans second.1
    exact (by decide : (1 : Fin 4) ≠ 2) impossible

def flipVisible (_ : Unit) (start finish : Bool × Bool) : Prop := finish.1 = !start.1

example : Reaches flipVisible [()] (false, false) (true, false) ∧
    Reaches flipVisible [()] (false, false) (true, true) :=
  ⟨⟨(true, false), rfl, rfl⟩, ⟨(true, true), rfl, rfl⟩⟩

theorem flip_has_stable_successor_readings :
    SameSuccessorReadings flipVisible Prod.fst := by
  intro _ first second same reading
  change first.1 = second.1 at same
  simp only [flipVisible, same]

example (actions : List Unit) (start : Bool × Bool) (reading : Bool) :
    Reaches (ProjectedStep flipVisible Prod.fst) actions start.1 reading ↔
      ∃ finish, Reaches flipVisible actions start finish ∧ finish.1 = reading :=
  projected_reaches_iff flipVisible Prod.fst flip_has_stable_successor_readings actions start reading

end VerifiedIdent.Examples.RelationalProjection
