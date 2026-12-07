import VerifiedIdent.Hierarchy.Projection

namespace VerifiedIdent.Examples.Hierarchy

open VerifiedIdent.Hierarchy

abbrev Upper := Bool × Bool × Bool
abbrev Source := Upper × Bool

def upper (state : Source) : Upper := state.1
def left (reading : Upper) : Bool × Bool := (reading.1, reading.2.1)
def right (reading : Upper) : Bool × Bool := (reading.1, reading.2.2)
def bottom (state : Source) : Bool := state.1.1

theorem diamond_paths_agree (reading : Upper) :
    (Prod.fst ∘ left) reading = (Prod.fst ∘ right) reading := by
  have leftPath : Compatible upper bottom (Prod.fst ∘ left) :=
    compatible_comp upper (left ∘ upper) bottom left Prod.fst
      (fun _ => rfl) (fun _ => rfl)
  have rightPath : Compatible upper bottom (Prod.fst ∘ right) :=
    compatible_comp upper (right ∘ upper) bottom right Prod.fst
      (fun _ => rfl) (fun _ => rfl)
  exact agree_on_reached upper bottom _ _ leftPath rightPath reading ⟨(reading, false), rfl⟩

def recodeLeft (reading : Bool × Bool) : Bool × Bool := (!reading.1, reading.2)

theorem left_reading_recoverable (reading : Bool × Bool) :
    recodeLeft (recodeLeft reading) = reading := by
  rcases reading with ⟨first, second⟩
  cases first <;> rfl

theorem upper_not_recoverable_from_left :
    ¬ ∃ decode : Bool × Bool → Upper, ∀ reading, decode (recodeLeft (left reading)) = reading := by
  intro ⟨decode, correct⟩
  have same : (false, false, false) = (false, false, true) :=
    (correct (false, false, false)).symm.trans (correct (false, false, true))
  have impossible : false = true := congrArg (fun reading : Upper => reading.2.2) same
  cases impossible

theorem source_not_recoverable_from_upper :
    ¬ ∃ decode : Upper → Source, ∀ state, decode (upper state) = state := by
  intro ⟨decode, correct⟩
  have same : ((false, false, false), false) = ((false, false, false), true) :=
    (correct ((false, false, false), false)).symm.trans (correct ((false, false, false), true))
  have impossible : false = true := congrArg (fun state : Source => state.2) same
  cases impossible

theorem compatible_maps_may_differ_off_image :
    Compatible (fun _ : Unit => false) (fun _ => false) (id : Bool → Bool) ∧
    Compatible (fun _ : Unit => false) (fun _ => false) (fun _ : Bool => false) ∧
    id true ≠ false :=
  ⟨fun _ => rfl, fun _ => rfl, by decide⟩

end VerifiedIdent.Examples.Hierarchy
