import GCT.Causality.Coupling

namespace GCT.Examples.Coupling

noncomputable def hidden : SourceModel (Bool × Bool) Bool Bool where
  admissible := fun _ => True
  act := fun control state => ⟨(state.val.1, control), True.intro⟩
  observe := fun state => state.val.1

example (first second : List Bool) (sameLength : first.length = second.length)
    (state other : hidden.State) (same : hidden.observe state = hidden.observe other) :
    hidden.observe (hidden.run (first.map id) state) =
      hidden.observe (hidden.run (second.map id) other) :=
  (GCT.Causality.equal_length_outputs_iff hidden id hidden.observe).2
    ⟨fun _ _ _ equal => equal, fun _ _ _ => rfl⟩ first second sameLength state other same

example :
    hidden.act false ⟨(false, false), True.intro⟩ ≠
      hidden.act true ⟨(false, false), True.intro⟩ := by
  intro equal
  have impossible : false = true :=
    congrArg (fun state : hidden.State => state.val.2) equal
  cases impossible

noncomputable def delayed : SourceModel (Bool × Bool) Bool Bool :=
  { hidden with act := fun control state => ⟨(state.val.2, control), True.intro⟩ }

theorem delayed_control_invisible_in_one_step (state : delayed.State) (first second : Bool) :
    delayed.observe (delayed.act first state) = delayed.observe (delayed.act second state) :=
  rfl

theorem delayed_control_visible_in_two_steps :
    ∃ state : delayed.State,
      delayed.observe (delayed.run [false, false] state) ≠
        delayed.observe (delayed.run [true, false] state) :=
  ⟨⟨(false, false), True.intro⟩, by decide⟩

noncomputable def immediate : SourceModel (Bool × Bool) Bool Bool :=
  { hidden with act := fun control state => ⟨(control, state.val.2), True.intro⟩ }

example (control : Bool) (first second : immediate.State) :
    immediate.observe (immediate.act control first) =
      immediate.observe (immediate.act control second) := rfl

example (state : immediate.State) :
    immediate.observe (immediate.act false state) ≠ immediate.observe (immediate.act true state) := by
  change false ≠ true
  decide

end GCT.Examples.Coupling
