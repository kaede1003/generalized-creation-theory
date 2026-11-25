import GCT.Generator.Relational
import Mathlib.Logic.ExistsUnique

namespace GCT.Clock

open GCT.Generator.Relational

variable {State : Type u} {Action : Type v}

/-- A state clock gains exactly one tick on every allowed labeled edge. -/
def UnitCausalClock (step : Action → State → State → Prop) (clock : State → Nat) : Prop :=
  ∀ ⦃action start finish⦄, step action start finish → clock finish = clock start + 1

theorem unit_causal_clock_reaches_length {step : Action → State → State → Prop} {clock : State → Nat}
    (increments : UnitCausalClock step clock) {actions : List Action} {start finish : State}
    (path : Reaches step actions start finish) : clock finish = clock start + actions.length := by
  induction actions generalizing start with
  | nil =>
    have same : start = finish := path
    subst finish
    simp
  | cons action rest ih =>
    obtain ⟨next, edge, tail⟩ := path
    rw [ih tail, increments edge, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem exists_unique_rooted_unit_causal_clock_iff
    (step : Action → State → State → Prop) (root : State)
    (reachable : ∀ state, ∃ actions, Reaches step actions root state) :
    (∃! clock : State → Nat, clock root = 0 ∧ UnitCausalClock step clock) ↔
      ∀ finish first second, Reaches step first root finish →
        Reaches step second root finish → first.length = second.length := by
  constructor
  · rintro ⟨clock, ⟨zero, increments⟩, _⟩ finish first second firstPath secondPath
    have firstLength := unit_causal_clock_reaches_length increments firstPath
    have secondLength := unit_causal_clock_reaches_length increments secondPath
    rw [zero, Nat.zero_add] at firstLength secondLength
    exact firstLength.symm.trans secondLength
  · intro consistent
    let clock (state : State) : Nat := (Classical.choose (reachable state)).length
    have readsLength {state : State} {actions : List Action} (path : Reaches step actions root state) :
        clock state = actions.length :=
      consistent state _ actions (Classical.choose_spec (reachable state)) path
    have zero : clock root = 0 := readsLength (actions := []) (by rfl)
    have increments : UnitCausalClock step clock := by
      intro action start finish edge
      let initialWord := Classical.choose (reachable start)
      have initialPath : Reaches step initialWord root start := Classical.choose_spec (reachable start)
      have finalEdge : Reaches step [action] start finish := ⟨finish, edge, rfl⟩
      have path := (reaches_append_iff step initialWord [action] root finish).mpr ⟨start, initialPath, finalEdge⟩
      simpa only [List.length_append, List.length_singleton, clock, initialWord] using readsLength path
    refine ⟨clock, ⟨zero, increments⟩, ?_⟩
    rintro other ⟨otherZero, otherIncrements⟩
    funext state
    have length := unit_causal_clock_reaches_length otherIncrements (Classical.choose_spec (reachable state))
    simpa only [otherZero, Nat.zero_add, clock] using length

end GCT.Clock
