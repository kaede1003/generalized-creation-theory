import Mathlib.Logic.Function.Defs

namespace GCT.Sampling

def sample (schedule : Index → Time) (signal : Time → Bool) : Index → Bool :=
  fun index => signal (schedule index)

theorem decode_at_iff (schedule : Index → Time) (time : Time) :
    (∃ decode : (Index → Bool) → Bool, ∀ signal : Time → Bool,
      decode (sample schedule signal) = signal time) ↔
    ∃ index, schedule index = time := by
  constructor
  · rintro ⟨decode, correct⟩
    classical
    by_cases covered : ∃ index, schedule index = time
    · exact covered
    · let baseline : Time → Bool := fun _ => false
      let pulse : Time → Bool := fun t => if t = time then true else false
      have same : sample schedule baseline = sample schedule pulse := by
        funext index
        have misses : schedule index ≠ time := fun equal => covered ⟨index, equal⟩
        simp [sample, baseline, pulse, misses]
      have equalAtTime : baseline time = pulse time :=
        (correct baseline).symm.trans ((congrArg decode same).trans (correct pulse))
      simp [baseline, pulse] at equalAtTime
  · rintro ⟨index, aligned⟩
    exact ⟨fun readings => readings index, fun signal => congrArg signal aligned⟩

theorem decode_iff_surjective (schedule : Index → Time) :
    (∃ decode : (Index → Bool) → (Time → Bool), ∀ signal : Time → Bool,
      decode (sample schedule signal) = signal) ↔
    Function.Surjective schedule := by
  constructor
  · rintro ⟨decode, correct⟩ time
    exact (decode_at_iff schedule time).mp
      ⟨fun readings => decode readings time, fun signal => congrFun (correct signal) time⟩
  · intro covers
    refine ⟨fun readings time => readings (Classical.choose (covers time)), ?_⟩
    intro signal
    funext time
    exact congrArg signal (Classical.choose_spec (covers time))

end GCT.Sampling
