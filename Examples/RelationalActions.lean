import VerifiedIdent.Generator.Relational

namespace VerifiedIdent.Examples.RelationalActions

open VerifiedIdent.Generator.Relational

def step (action state finish : Bool) : Prop :=
  if action then state = true ∧ finish = true else state = false

example : Reaches step [false] false false ∧ Reaches step [false] false true :=
  ⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩

example : ¬ ∃ finish, Reaches step [true] false finish := by
  simp [Reaches, step]

theorem gate_leaves_one_possible_endpoint (finish : Bool) :
    Reaches step [false, true] false finish ↔ finish = true := by
  constructor
  · intro reaches
    obtain ⟨middle, _, ⟨next, accepted, arrives⟩⟩ :=
      (reaches_append_iff step [false] [true] false finish).1 reaches
    have nextTrue : next = true := accepted.2
    exact arrives.symm.trans nextTrue
  · rintro rfl
    exact (reaches_append_iff step [false] [true] false true).2
      ⟨true, ⟨true, rfl, rfl⟩, ⟨true, ⟨rfl, rfl⟩, rfl⟩⟩

end VerifiedIdent.Examples.RelationalActions
