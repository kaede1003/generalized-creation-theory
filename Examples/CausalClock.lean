import GCT.Time.CausalClock
import Mathlib.Data.Fintype.Prod

namespace GCT.Examples.CausalClock

open GCT.Clock

abbrev Event := Bool × Bool

abbrev Event.bottom : Event := (false, false)
abbrev Event.left : Event := (false, true)
abbrev Event.right : Event := (true, false)
abbrev Event.top : Event := (true, true)

inductive step : Event → Event → Prop
  | bottomLeft : step Event.bottom Event.left
  | bottomRight : step Event.bottom Event.right
  | leftTop : step Event.left Event.top
  | rightTop : step Event.right Event.top

theorem diamond_has_two_branches :
    (Event.left ≠ Event.right) ∧ step Event.bottom Event.left ∧ step Event.left Event.top ∧
      step Event.bottom Event.right ∧ step Event.right Event.top :=
  ⟨by decide, step.bottomLeft, step.leftTop, step.bottomRight, step.rightTop⟩

def explicitClock : Event → ℕ
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 1
  | (true, true) => 2

theorem explicit_clock_strict : StrictCausalClock step explicitClock := by
  intro start finish direct
  cases direct <;> decide

theorem diamond_acyclic : ∀ event, ¬ Relation.TransGen step event event :=
  (exists_strict_causal_clock_iff step).mp ⟨explicitClock, explicit_clock_strict⟩

theorem predecessor_clock_strict : StrictCausalClock step (causalPredecessorClock step) :=
  causal_predecessor_clock_strict step diamond_acyclic

theorem predecessor_clock_bounded (event : Event) : causalPredecessorClock step event < Fintype.card Event :=
  causal_predecessor_clock_lt_card step diamond_acyclic event

private noncomputable def listedPredecessors : Event → Finset Event
  | (false, false) => ∅
  | (false, true) => {Event.bottom}
  | (true, false) => {Event.bottom}
  | (true, true) => {Event.bottom, Event.left, Event.right}

private theorem listed_predecessors_propagate {source start finish : Event}
    (last : step start finish) (earlier : source ∈ listedPredecessors start) :
    source ∈ listedPredecessors finish := by
  cases last <;> simp_all [listedPredecessors]

private theorem trans_gen_iff_listed {source finish : Event} :
    Relation.TransGen step source finish ↔ source ∈ listedPredecessors finish := by
  constructor
  · intro path
    induction path with
    | single direct => cases direct <;> decide
    | tail _ last earlier => exact listed_predecessors_propagate last earlier
  · intro listed
    obtain ⟨first, second⟩ := finish
    cases first <;> cases second
    · simp [listedPredecessors] at listed
    · simp [listedPredecessors] at listed
      subst source
      exact .single step.bottomLeft
    · simp [listedPredecessors] at listed
      subst source
      exact .single step.bottomRight
    · simp only [listedPredecessors, Finset.mem_insert, Finset.mem_singleton] at listed
      rcases listed with rfl | rfl | rfl
      · exact .tail (.single step.bottomLeft) step.leftTop
      · exact .single step.leftTop
      · exact .single step.rightTop

private theorem predecessor_clock_eq_listed_card (event : Event) :
    causalPredecessorClock step event = (listedPredecessors event).card := by
  unfold causalPredecessorClock
  congr 1
  ext other
  rw [mem_causal_predecessors]
  exact trans_gen_iff_listed

theorem diamond_predecessor_clock_values :
    causalPredecessorClock step Event.bottom = 0 ∧ causalPredecessorClock step Event.left = 1 ∧
      causalPredecessorClock step Event.right = 1 ∧ causalPredecessorClock step Event.top = 3 := by
  simp only [predecessor_clock_eq_listed_card]
  decide

end GCT.Examples.CausalClock
