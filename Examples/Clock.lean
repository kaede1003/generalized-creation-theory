import GCT.Time.Clock

namespace GCT.Examples.Clock

abbrev State := Nat × Bool

def tick (state : State) : State :=
  if state.2 then (state.1 + 1, false) else (state.1, true)

def elapsed (state : State) : Nat :=
  2 * state.1 + if state.2 then 1 else 0

example : elapsed (0, false) = 0 := rfl

theorem elapsed_tick (state : State) : elapsed (tick state) = elapsed state + 1 := by
  rcases state with ⟨lap, phase⟩
  cases phase <;> simp [tick, elapsed, Nat.mul_succ, Nat.add_assoc]

def phase (state : State) : Bool := state.2

theorem phase_loses_lap :
    ¬ ∃ decode : GCT.Clock.Reading phase → Nat,
      ∀ state : State, decode (GCT.Clock.read phase state) = state.1 := by
  let origin : State := (0, false)
  let afterTwo := tick (tick origin)
  intro ⟨decode, correct⟩
  have sameReading : GCT.Clock.read phase origin = GCT.Clock.read phase afterTwo :=
    Subtype.ext rfl
  have impossible : 0 = 1 :=
    (correct origin).symm.trans ((congrArg decode sameReading).trans (correct afterTwo))
  cases impossible

def phaseWithLap (state : State) : Bool × Nat := (state.2, state.1)

theorem phase_with_lap_recovers_elapsed :
    ∃ decode : GCT.Clock.Reading phaseWithLap → Nat,
      (∀ state, decode (GCT.Clock.read phaseWithLap state) = elapsed state) ∧
      ∀ other : GCT.Clock.Reading phaseWithLap → Nat,
        (∀ state, other (GCT.Clock.read phaseWithLap state) = elapsed state) → other = decode := by
  apply (GCT.Clock.decode_iff phaseWithLap elapsed).2
  intro first second equal
  have samePhase : first.2 = second.2 := congrArg Prod.fst equal
  have sameLap : first.1 = second.1 := congrArg Prod.snd equal
  exact congrArg elapsed (Prod.ext sameLap samePhase)

theorem no_strict_clock_on_two_cycle :
    ¬ ∃ clock : Bool → Nat, ∀ state, clock state < clock (!state) := by
  intro ⟨clock, increases⟩
  exact Nat.lt_asymm (increases false) (increases true)

end GCT.Examples.Clock
