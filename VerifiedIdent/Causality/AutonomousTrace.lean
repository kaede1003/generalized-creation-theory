import Mathlib.Data.Finite.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Function.Iterate

namespace VerifiedIdent.Causality

universe u v w

variable {State : Type u} {Scenario : Type v} {Reading : Type w}

/-- Each scenario selects an initial state, after which the same dynamics and readout apply. -/
structure AutonomousModel (State : Type u) (Scenario : Type v) (Reading : Type w) where
  step : State → State
  read : State → Reading
  start : Scenario → State

namespace AutonomousModel

def stateAt (model : AutonomousModel State Scenario Reading) (scenario : Scenario)
    (time : ℕ) : State :=
  (model.step^[time]) (model.start scenario)

def future (model : AutonomousModel State Scenario Reading) (state : State) (offset : ℕ) : Reading :=
  model.read ((model.step^[offset]) state)

def Realizes (model : AutonomousModel State Scenario Reading) (trace : Scenario → ℕ → Reading) :
    Prop :=
  ∀ scenario time, model.read (model.stateAt scenario time) = trace scenario time

end AutonomousModel

def traceSuffix (trace : Scenario → ℕ → Reading) (position : Scenario × ℕ) (offset : ℕ) : Reading :=
  trace position.1 (position.2 + offset)

private theorem trace_suffix_step (trace : Scenario → ℕ → Reading) (scenario : Scenario)
    (time : ℕ) : traceSuffix trace (scenario, time + 1) =
      fun offset => traceSuffix trace (scenario, time) (offset + 1) := by
  funext offset
  change trace scenario (time + 1 + offset) = trace scenario (time + (offset + 1))
  rw [Nat.add_assoc, Nat.add_comm 1 offset]

abbrev SuffixState (trace : Scenario → ℕ → Reading) :=
  ↥(Set.range (traceSuffix trace))

variable {trace : Scenario → ℕ → Reading}

theorem trace_suffix_eq_future (model : AutonomousModel State Scenario Reading)
    (realizes : model.Realizes trace) (scenario : Scenario) (time : ℕ) :
    traceSuffix trace (scenario, time) = model.future (model.stateAt scenario time) := by
  funext offset
  change trace scenario (time + offset) = model.future (model.stateAt scenario time) offset
  rw [Nat.add_comm time offset, ← realizes scenario (offset + time)]
  simp only [AutonomousModel.stateAt, AutonomousModel.future, Function.iterate_add_apply]

private theorem suffix_range_subset (model : AutonomousModel State Scenario Reading)
    (realizes : model.Realizes trace) : Set.range (traceSuffix trace) ⊆ Set.range model.future := by
  rintro _ ⟨⟨scenario, time⟩, rfl⟩
  exact ⟨model.stateAt scenario time, (trace_suffix_eq_future model realizes scenario time).symm⟩

noncomputable def canonicalAutonomousModel (trace : Scenario → ℕ → Reading) :
    AutonomousModel (SuffixState trace) Scenario Reading where
  step suffix := ⟨fun offset => suffix.val (offset + 1), by
    obtain ⟨⟨scenario, time⟩, suffixEq⟩ := suffix.property
    rw [← suffixEq]
    exact ⟨(scenario, time + 1), trace_suffix_step trace scenario time⟩⟩
  read suffix := suffix.val 0
  start scenario := Set.rangeFactorization (traceSuffix trace) (scenario, 0)

theorem canonical_autonomous_realizes (trace : Scenario → ℕ → Reading) :
    (canonicalAutonomousModel trace).Realizes trace := by
  intro scenario time
  let model := canonicalAutonomousModel trace
  have stateEq : model.stateAt scenario time = Set.rangeFactorization (traceSuffix trace)
      (scenario, time) := by
    induction time with
    | zero => rfl
    | succ time ih =>
      change (model.step^[time + 1]) (model.start scenario) = _
      rw [Function.iterate_succ_apply']
      change model.step (model.stateAt scenario time) = _
      rw [ih]
      exact Subtype.ext (trace_suffix_step trace scenario time).symm
  change model.read (model.stateAt scenario time) = trace scenario time
  rw [stateEq]
  rfl

theorem finite_suffixes_of_autonomous_realizes (model : AutonomousModel State Scenario Reading)
    [Finite State] (realizes : model.Realizes trace) : Set.Finite (Set.range (traceSuffix trace)) :=
  (Set.finite_range model.future).subset (suffix_range_subset model realizes)

theorem finite_autonomous_realization_iff (trace : Scenario → ℕ → Reading) :
    (∃ (State : Type w) (model : AutonomousModel State Scenario Reading),
      Finite State ∧ model.Realizes trace) ↔ Set.Finite (Set.range (traceSuffix trace)) := by
  constructor
  · rintro ⟨State, model, finite, realizes⟩
    letI : Finite State := finite
    exact finite_suffixes_of_autonomous_realizes model realizes
  · intro finite
    exact ⟨SuffixState trace, canonicalAutonomousModel trace, finite,
      canonical_autonomous_realizes trace⟩

theorem suffix_card_le_state_card (model : AutonomousModel State Scenario Reading) [Finite State]
    (realizes : model.Realizes trace) : Nat.card (SuffixState trace) ≤ Nat.card State := by
  have subset := suffix_range_subset model realizes
  exact (Nat.card_le_card_of_injective (Set.inclusion subset)
    (Set.inclusion_injective subset)).trans
    (Nat.card_le_card_of_surjective (Set.rangeFactorization model.future) Set.surjective_onto_range)

theorem finite_autonomous_realization_with_suffix_card (trace : Scenario → ℕ → Reading)
    (finite : Set.Finite (Set.range (traceSuffix trace))) :
    ∃ (State : Type w) (model : AutonomousModel State Scenario Reading),
      Finite State ∧ model.Realizes trace ∧ Nat.card State = Nat.card (SuffixState trace) :=
  ⟨SuffixState trace, canonicalAutonomousModel trace, finite, canonical_autonomous_realizes trace, rfl⟩

theorem traces_eq_of_same_start (model : AutonomousModel State Scenario Reading)
    (realizes : model.Realizes trace) {first second : Scenario}
    (sameStart : model.start first = model.start second) : trace first = trace second := by
  funext time
  rw [← realizes first time, ← realizes second time, AutonomousModel.stateAt,
    AutonomousModel.stateAt, sameStart]

/-- An observed different reading at some common offset certifies two distinct states. -/
theorem state_card_lower_bound_of_distinguishing_suffixes
    (model : AutonomousModel State Scenario Reading) [Finite State] (realizes : model.Realizes trace)
    {count : ℕ} (positions : Fin count → Scenario × ℕ)
    (distinguishes : ∀ i j, i ≠ j → ∃ offset,
      traceSuffix trace (positions i) offset ≠ traceSuffix trace (positions j) offset) :
    count ≤ Nat.card State := by
  let reached (index : Fin count) := model.stateAt (positions index).1 (positions index).2
  have injective : Function.Injective reached := by
    intro i j sameState
    by_contra different
    obtain ⟨offset, differentReading⟩ := distinguishes i j different
    apply differentReading
    have suffixEq (index : Fin count) : traceSuffix trace (positions index) =
        model.future (reached index) :=
      trace_suffix_eq_future model realizes (positions index).1 (positions index).2
    rw [suffixEq i, suffixEq j, sameState]
  simpa only [Nat.card_eq_fintype_card (α := Fin count), Fintype.card_fin] using
    Nat.card_le_card_of_injective reached injective

end VerifiedIdent.Causality
