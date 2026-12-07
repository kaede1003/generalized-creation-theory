import VerifiedIdent.Generator.Partial

namespace VerifiedIdent.Examples.PartialActions

open VerifiedIdent.Generator.Partial

def flipWhen (action state : Bool) : Option Bool :=
  if action = state then some (!state) else none

example (state : Bool) : run flipWhen [] state = some state := rfl

example : run flipWhen [false] false = some true := rfl

example (state : Bool) : run flipWhen [false, false] state = none := by
  cases state <;> rfl

example : run flipWhen [false, true] false = some false :=
  (run_append_some_iff flipWhen [false] [true] false false).2 ⟨true, rfl, rfl⟩

example (state : Bool) : (∃ finish, run flipWhen [false, true] state = some finish) ↔ state = false := by
  cases state <;> simp [run, flipWhen]

example (state : Bool) : (∃ finish, run flipWhen [true, false] state = some finish) ↔ state = true := by
  cases state <;> simp [run, flipWhen]

end VerifiedIdent.Examples.PartialActions
