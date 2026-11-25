import GCT.Generator.Relational
import GCT.Time.CausalClock
import Mathlib.Data.Nat.Find

namespace GCT.Clock

open GCT.Generator.Relational

variable {State : Type u} {Action : Type v}

def IncomingPathLength (step : Action → State → State → Prop) (finish : State) (length : Nat) : Prop :=
  ∃ start actions, Reaches step actions start finish ∧ actions.length = length

def IncomingPathLengthsBounded (step : Action → State → State → Prop) : Prop :=
  ∀ finish, ∃ bound : Nat, ∀ length, IncomingPathLength step finish length → length ≤ bound

theorem strict_causal_clock_bounds_reaches {step : Action → State → State → Prop} {clock : State → Nat}
    (increases : StrictCausalClock (fun start finish => ∃ action, step action start finish) clock)
    {actions : List Action} {start finish : State} (path : Reaches step actions start finish) :
    clock start + actions.length ≤ clock finish := by
  induction actions generalizing start with
  | nil =>
    have same : start = finish := path
    subst finish
    simp
  | cons action rest ih =>
    obtain ⟨next, edge, tail⟩ := path
    calc
      clock start + (action :: rest).length = (clock start + 1) + rest.length := by
        rw [List.length_cons, Nat.add_assoc, Nat.add_comm rest.length 1]
      _ ≤ clock next + rest.length := Nat.add_le_add_right (Nat.succ_le_of_lt (increases ⟨action, edge⟩)) _
      _ ≤ clock finish := ih tail

theorem incoming_path_lengths_bounded_of_strict_clock {step : Action → State → State → Prop} {clock : State → Nat}
    (increases : StrictCausalClock (fun start finish => ∃ action, step action start finish) clock) :
    IncomingPathLengthsBounded step := by
  intro finish
  refine ⟨clock finish, ?_⟩
  rintro _ ⟨start, actions, path, rfl⟩
  exact (Nat.le_add_left actions.length (clock start)).trans (strict_causal_clock_bounds_reaches increases path)

/-- The maximum length of a finite path ending at the given state. -/
noncomputable def longestPathClock (step : Action → State → State → Prop)
    (bounded : IncomingPathLengthsBounded step) (finish : State) : Nat := by
  classical
  exact Nat.findGreatest (IncomingPathLength step finish) (Classical.choose (bounded finish))

theorem longest_path_clock_attained (step : Action → State → State → Prop)
    (bounded : IncomingPathLengthsBounded step) (finish : State) :
    IncomingPathLength step finish (longestPathClock step bounded finish) := by
  classical
  unfold longestPathClock
  exact Nat.findGreatest_spec (Nat.zero_le _) ⟨finish, [], rfl, rfl⟩

theorem incoming_path_length_le_longest_path_clock (step : Action → State → State → Prop)
    (bounded : IncomingPathLengthsBounded step) {finish : State} {length : Nat}
    (path : IncomingPathLength step finish length) :
    length ≤ longestPathClock step bounded finish := by
  classical
  unfold longestPathClock
  exact Nat.le_findGreatest (Classical.choose_spec (bounded finish) length path) path

theorem longest_path_clock_strict (step : Action → State → State → Prop)
    (bounded : IncomingPathLengthsBounded step) :
    StrictCausalClock (fun start finish => ∃ action, step action start finish) (longestPathClock step bounded) := by
  rintro start finish ⟨action, edge⟩
  obtain ⟨origin, actions, path, length⟩ := longest_path_clock_attained step bounded start
  have finalEdge : Reaches step [action] start finish := ⟨finish, edge, rfl⟩
  have extended := (reaches_append_iff step actions [action] origin finish).mpr ⟨start, path, finalEdge⟩
  have upper := incoming_path_length_le_longest_path_clock step bounded ⟨origin, actions ++ [action], extended, rfl⟩
  exact Nat.lt_of_succ_le (by simpa only [List.length_append, List.length_singleton, length] using upper)

theorem longest_path_clock_le (step : Action → State → State → Prop)
    (bounded : IncomingPathLengthsBounded step) {clock : State → Nat}
    (increases : StrictCausalClock (fun start finish => ∃ action, step action start finish) clock) (finish : State) :
    longestPathClock step bounded finish ≤ clock finish := by
  obtain ⟨start, actions, path, length⟩ := longest_path_clock_attained step bounded finish
  rw [← length]
  exact (Nat.le_add_left actions.length (clock start)).trans (strict_causal_clock_bounds_reaches increases path)

theorem exists_strict_causal_clock_iff_incoming_paths_bounded (step : Action → State → State → Prop) :
    (∃ clock : State → Nat, StrictCausalClock (fun start finish => ∃ action, step action start finish) clock) ↔
      IncomingPathLengthsBounded step := by
  constructor
  · rintro ⟨_, increases⟩
    exact incoming_path_lengths_bounded_of_strict_clock increases
  · intro bounded
    exact ⟨longestPathClock step bounded, longest_path_clock_strict step bounded⟩

end GCT.Clock
