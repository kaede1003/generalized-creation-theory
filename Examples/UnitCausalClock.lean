import GCT.Time.UnitCausalClock
import Examples.CausalClock

namespace GCT.Examples.UnitCausalClock

open GCT.Clock GCT.Generator.Relational
open GCT.Examples.CausalClock (Event explicitClock step)

def labeledStep (_ : Unit) : Event → Event → Prop := step

theorem explicit_diamond_increments : UnitCausalClock labeledStep explicitClock := by
  intro action start finish direct
  change step start finish at direct
  cases direct <;> decide

theorem top_reached_via_left : Reaches labeledStep [(), ()] Event.bottom Event.top :=
  ⟨Event.left, step.bottomLeft, Event.top, step.leftTop, rfl⟩

theorem top_reached_via_right : Reaches labeledStep [(), ()] Event.bottom Event.top :=
  ⟨Event.right, step.bottomRight, Event.top, step.rightTop, rfl⟩

theorem every_diamond_event_reached (finish : Event) :
    ∃ actions, Reaches labeledStep actions Event.bottom finish := by
  obtain ⟨first, second⟩ := finish
  cases first <;> cases second
  · exact ⟨[], rfl⟩
  · exact ⟨[()], Event.left, step.bottomLeft, rfl⟩
  · exact ⟨[()], Event.right, step.bottomRight, rfl⟩
  · exact ⟨[(), ()], top_reached_via_left⟩

theorem diamond_paths_equal_length (finish : Event) (first second : List Unit)
    (firstPath : Reaches labeledStep first Event.bottom finish)
    (secondPath : Reaches labeledStep second Event.bottom finish) : first.length = second.length := by
  have firstTime := unit_causal_clock_reaches_length explicit_diamond_increments firstPath
  have secondTime := unit_causal_clock_reaches_length explicit_diamond_increments secondPath
  omega

theorem diamond_top_paths_have_length_two (actions : List Unit)
    (path : Reaches labeledStep actions Event.bottom Event.top) : actions.length = 2 :=
  diamond_paths_equal_length Event.top actions [(), ()] path top_reached_via_right

theorem diamond_unique_rooted_clock :
    ∃! clock : Event → ℕ, clock Event.bottom = 0 ∧ UnitCausalClock labeledStep clock :=
  (exists_unique_rooted_unit_causal_clock_iff labeledStep Event.bottom every_diamond_event_reached).mpr
    diamond_paths_equal_length

theorem diamond_rooted_clock_eq_explicit (clock : Event → ℕ) (startsAtZero : clock Event.bottom = 0)
    (increments : UnitCausalClock labeledStep clock) : clock = explicitClock := by
  obtain ⟨_, _, unique⟩ := diamond_unique_rooted_clock
  exact (unique clock ⟨startsAtZero, increments⟩).trans
    (unique explicitClock ⟨rfl, explicit_diamond_increments⟩).symm

def successorStep (_ : Unit) (start finish : ℕ) : Prop := finish = start + 1

theorem successor_reaches_after_steps (steps start : ℕ) :
    Reaches successorStep (List.replicate steps ()) start (start + steps) := by
  induction steps generalizing start with
  | zero => rfl
  | succ steps ih =>
    rw [List.replicate_succ]
    refine ⟨start + 1, rfl, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 steps] using ih (start + 1)

theorem successor_unique_rooted_clock :
    ∃! clock : ℕ → ℕ, clock 0 = 0 ∧ UnitCausalClock successorStep clock := by
  have reachable (finish : ℕ) : ∃ actions, Reaches successorStep actions 0 finish :=
    ⟨List.replicate finish (), by simpa using successor_reaches_after_steps finish 0⟩
  have increments : UnitCausalClock successorStep id := by
    intro action start finish direct
    exact direct
  apply (exists_unique_rooted_unit_causal_clock_iff successorStep 0 reachable).mpr
  intro finish first second firstPath secondPath
  have firstTime := unit_causal_clock_reaches_length increments firstPath
  have secondTime := unit_causal_clock_reaches_length increments secondPath
  omega

end GCT.Examples.UnitCausalClock
