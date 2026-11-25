import GCT.Time.LongestPathClock

namespace GCT.Examples.LongestPathClockBoundary

open GCT.Clock GCT.Generator.Relational

abbrev ArmPoint := { point : Nat × Nat // point.2 ≤ point.1 }
abbrev State := Option ArmPoint

def armStep (_ : Unit) : State → State → Prop
  | some start, none => start.val.2 = 0
  | some start, some finish => start.val.1 = finish.val.1 ∧ start.val.2 = finish.val.2 + 1
  | none, _ => False

private def armDepth : State → Nat
  | none => 0
  | some point => point.val.2 + 1

private theorem edge_decreases {action : Unit} {start finish : State}
    (edge : armStep action start finish) : armDepth finish < armDepth start := by
  cases start with
  | none => cases finish <;> exact edge.elim
  | some before =>
    cases finish with
    | none => exact Nat.zero_lt_succ _
    | some after =>
      change before.val.1 = after.val.1 ∧ before.val.2 = after.val.2 + 1 at edge
      change after.val.2 + 1 < before.val.2 + 1
      rw [edge.2]
      exact Nat.lt_succ_self _

theorem arm_graph_acyclic (state : State) :
    ¬ Relation.TransGen (fun start finish => ∃ action, armStep action start finish) state state := by
  intro cycle
  have decreases {start finish : State}
      (path : Relation.TransGen (fun before after => ∃ action, armStep action before after) start finish) :
      armDepth finish < armDepth start := by
    induction path with
    | single edge =>
      obtain ⟨_, moves⟩ := edge
      exact edge_decreases moves
    | tail _ edge earlier =>
      obtain ⟨_, moves⟩ := edge
      exact (edge_decreases moves).trans earlier
  exact (Nat.lt_irrefl _) (decreases cycle)

private theorem arm_reaches_apex (arm level : Nat) (within : level ≤ arm) :
    Reaches armStep (List.replicate (level + 1) ()) (some ⟨(arm, level), within⟩) none := by
  induction level with
  | zero => exact ⟨none, rfl, rfl⟩
  | succ level smaller =>
    have lower : level ≤ arm := Nat.le_of_succ_le within
    exact ⟨some ⟨(arm, level), lower⟩, ⟨rfl, rfl⟩, smaller lower⟩

theorem apex_has_every_incoming_length (length : Nat) : IncomingPathLength armStep none length := by
  cases length with
  | zero => exact ⟨none, [], rfl, rfl⟩
  | succ length =>
    refine ⟨some ⟨(length, length), le_rfl⟩, List.replicate (length + 1) (),
      arm_reaches_apex length length le_rfl, ?_⟩
    simp

theorem incoming_lengths_are_unbounded : ¬ IncomingPathLengthsBounded armStep := by
  intro bounded
  obtain ⟨bound, limits⟩ := bounded none
  have impossible := limits _ (apex_has_every_incoming_length (bound + 1))
  omega

theorem arm_graph_has_no_strict_clock :
    ¬ ∃ clock : State → Nat, StrictCausalClock (fun start finish => ∃ action, armStep action start finish) clock := by
  intro clock
  exact incoming_lengths_are_unbounded ((exists_strict_causal_clock_iff_incoming_paths_bounded armStep).mp clock)

end GCT.Examples.LongestPathClockBoundary
