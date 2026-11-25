import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

namespace GCT.Clock

variable {State : Type u}

/-- A state clock strictly increases across every allowed step. -/
def StrictCausalClock (step : State → State → Prop) (clock : State → ℕ) : Prop :=
  ∀ ⦃start finish⦄, step start finish → clock start < clock finish

theorem strict_causal_clock_transGen {step : State → State → Prop} {clock : State → ℕ}
    (increases : StrictCausalClock step clock) {start finish : State}
    (path : Relation.TransGen step start finish) : clock start < clock finish := by
  induction path with
  | single edge => exact increases edge
  | tail _ edge earlier => exact earlier.trans (increases edge)

theorem no_cycle_of_strict_causal_clock {step : State → State → Prop} {clock : State → ℕ}
    (increases : StrictCausalClock step clock) (state : State) : ¬ Relation.TransGen step state state :=
  fun cycle => (Nat.lt_irrefl _) (strict_causal_clock_transGen increases cycle)

section Finite

variable [Fintype State]

noncomputable def causalPredecessors (step : State → State → Prop) (state : State) : Finset State := by
  classical
  exact Finset.univ.filter (fun before => Relation.TransGen step before state)

@[simp] theorem mem_causal_predecessors (step : State → State → Prop) (before state : State) :
    before ∈ causalPredecessors step state ↔ Relation.TransGen step before state := by
  simp [causalPredecessors]

noncomputable def causalPredecessorClock (step : State → State → Prop) (state : State) : ℕ :=
  (causalPredecessors step state).card

theorem causal_predecessor_clock_strict (step : State → State → Prop)
    (noCycle : ∀ state, ¬ Relation.TransGen step state state) : StrictCausalClock step (causalPredecessorClock step) := by
  intro start finish edge
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro before listed
    exact (mem_causal_predecessors step before finish).mpr
      (((mem_causal_predecessors step before start).mp listed).tail edge)
  · intro same
    have added : start ∈ causalPredecessors step finish :=
      (mem_causal_predecessors step start finish).mpr (.single edge)
    have already : start ∈ causalPredecessors step start := by simpa only [same] using added
    exact noCycle start ((mem_causal_predecessors step start start).mp already)

theorem causal_predecessor_clock_lt_card (step : State → State → Prop)
    (noCycle : ∀ state, ¬ Relation.TransGen step state state) (state : State) :
    causalPredecessorClock step state < Fintype.card State := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
  intro allStates
  have listed : state ∈ causalPredecessors step state := by rw [allStates]; exact Finset.mem_univ state
  exact noCycle state ((mem_causal_predecessors step state state).mp listed)

theorem exists_strict_causal_clock_iff (step : State → State → Prop) :
    (∃ clock : State → ℕ, StrictCausalClock step clock) ↔ ∀ state, ¬ Relation.TransGen step state state := by
  constructor
  · rintro ⟨_, increases⟩
    exact no_cycle_of_strict_causal_clock increases
  · intro noCycle
    exact ⟨causalPredecessorClock step, causal_predecessor_clock_strict step noCycle⟩

end Finite

end GCT.Clock
