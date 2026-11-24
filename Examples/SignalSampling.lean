import GCT.Time.Sampling

namespace GCT.Examples.SignalSampling

open GCT.Sampling

-- The anchor is `none`. The two auxiliary slots are `some false` and `some true`.
abbrev Slot := Option Bool

abbrev Signal := Slot → Bool

def anchorOnly (_ : Unit) : Slot := none

def alignment : Bool → Slot → Slot
  | true, some bit => some (!bit)
  | _, slot => slot

def pulse (atBit : Bool) : Signal
  | none => false
  | some slotBit => slotBit == atBit

theorem anchor_only_cannot_recover_first :
    ¬ ∃ decode : (Unit → Bool) → Bool, ∀ signal : Signal,
      decode (sample anchorOnly signal) = signal (some false) := by
  intro hasDecoder
  obtain ⟨_, equal⟩ := (decode_at_iff anchorOnly (some false)).mp hasDecoder
  cases equal

theorem constant_signals_recover_from_anchor (value : Bool) :
    (fun _ : Slot => sample anchorOnly (fun _ => value) ()) = (fun _ => value) := rfl

theorem every_alignment_covers (swapped : Bool) : Function.Surjective (alignment swapped) := by
  intro slot
  refine ⟨alignment swapped slot, ?_⟩
  cases slot with
  | none => cases swapped <;> rfl
  | some bit => cases swapped <;> cases bit <;> rfl

theorem known_alignment_recovers (swapped : Bool) :
    ∃ decode : Signal → Signal, ∀ signal : Signal,
      decode (sample (alignment swapped) signal) = signal :=
  (decode_iff_surjective (alignment swapped)).mpr (every_alignment_covers swapped)

theorem swapped_pulses_have_same_readings :
    sample (alignment false) (pulse false) = sample (alignment true) (pulse true) := by
  funext slot
  cases slot with
  | none => rfl
  | some bit => cases bit <;> rfl

theorem unknown_alignment_decode_at_iff (target : Slot) :
    (∃ decode : Signal → Bool, ∀ (swapped : Bool) (signal : Signal),
      decode (sample (alignment swapped) signal) = signal target) ↔
    target = none := by
  constructor
  · rintro ⟨decode, correct⟩
    have same := congrArg decode swapped_pulses_have_same_readings
    have equalAtTarget : pulse false target = pulse true target :=
      (correct false (pulse false)).symm.trans (same.trans (correct true (pulse true)))
    cases target with
    | none => rfl
    | some bit => cases bit <;> cases equalAtTarget
  · rintro rfl
    refine ⟨fun readings => readings none, ?_⟩
    intro swapped signal
    cases swapped <;> rfl

end GCT.Examples.SignalSampling
