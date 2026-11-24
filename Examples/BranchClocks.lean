import GCT.Time.BranchClock

namespace GCT.Examples.BranchClocks

open GCT.Clock

def Visit : Bool → Type
  | false => Fin 2
  | true => Fin 3

noncomputable def stateAt : (branch : Bool) → Visit branch → Nat
  | false, point => point.val * 2
  | true, point => point.val

noncomputable def age : (branch : Bool) → Visit branch → Nat
  | false, point => point.val
  | true, point => point.val

private noncomputable def shortEnd : Sigma Visit := ⟨false, (1 : Fin 2)⟩
private noncomputable def longEnd : Sigma Visit := ⟨true, (2 : Fin 3)⟩

theorem unit_edge_counts_conflict :
    ¬ ∃ clock : Reading (atOccurrence stateAt) → Nat,
      ∀ event, clock (read (atOccurrence stateAt) event) = atOccurrence age event := by
  intro ⟨clock, correct⟩
  have sameState : read (atOccurrence stateAt) shortEnd =
      read (atOccurrence stateAt) longEnd := Subtype.ext rfl
  have impossible : (1 : Nat) = 2 :=
    (correct shortEnd).symm.trans ((congrArg clock sameState).trans (correct longEnd))
  cases impossible

example (branch : Bool) (earlier later : Visit branch)
    (ordered : age branch earlier < age branch later) :
    stateAt branch earlier < stateAt branch later := by
  cases branch
  · exact Nat.mul_lt_mul_of_pos_right ordered (by decide : 0 < 2)
  · exact ordered

example :
    ∃ clock : Reading (atOccurrence stateAt) → Nat,
      ∀ event, clock (read (atOccurrence stateAt) event) = atOccurrence stateAt event := by
  obtain ⟨clock, correct, _⟩ :=
    (glue_iff stateAt stateAt).2 (fun _ _ same => same)
  exact ⟨clock, correct⟩

end GCT.Examples.BranchClocks
