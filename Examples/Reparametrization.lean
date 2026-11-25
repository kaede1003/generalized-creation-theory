import GCT.Time.Reparametrization

namespace GCT.Examples.Reparametrization

open GCT.Reparametrization

noncomputable def collapseSecond (time : Bool × Bool) : Bool × Bool := (time.1, false)

noncomputable def repeatedReadout : Bool × Bool → Bool × Bool :=
  pairedReadout Prod.fst Prod.fst

theorem collapse_second_covers_paired_readout : CoversReadout collapseSecond repeatedReadout := by
  intro time
  exact ⟨time, rfl⟩

theorem collapse_second_preserves_paired_range :
    Set.range (repeatedReadout ∘ collapseSecond) = Set.range repeatedReadout :=
  (covers_readout_iff_range_eq collapseSecond repeatedReadout).mp collapse_second_covers_paired_readout

theorem collapse_second_preserves_paired_laws (law : Bool × Bool → Prop) :
    (∀ parameter, law (repeatedReadout (collapseSecond parameter))) ↔ ∀ time, law (repeatedReadout time) :=
  (covers_readout_iff_pointwise_laws collapseSecond repeatedReadout).mp collapse_second_covers_paired_readout law

theorem collapse_second_duplicates_and_omits_times :
    ¬ Function.Injective collapseSecond ∧ ¬ Function.Surjective collapseSecond := by
  constructor
  · intro injective
    have duplicate : collapseSecond (false, false) = collapseSecond (false, true) := rfl
    exact Bool.false_ne_true (congrArg Prod.snd (injective duplicate))
  · intro surjective
    obtain ⟨_, equal⟩ := surjective (false, true)
    exact Bool.false_ne_true (congrArg Prod.snd equal)

theorem repeated_readout_has_distinct_values :
    repeatedReadout (false, false) ≠ repeatedReadout (true, false) := by
  intro equal
  exact Bool.false_ne_true (congrArg Prod.fst equal)

noncomputable def diagonal (parameter : Bool) : Bool × Bool := (parameter, parameter)

noncomputable def fullReadout : Bool × Bool → Bool × Bool :=
  pairedReadout Prod.fst Prod.snd

theorem diagonal_covers_individual_readouts :
    CoversReadout diagonal Prod.fst ∧ CoversReadout diagonal Prod.snd := by
  exact ⟨fun time => ⟨time.1, rfl⟩, fun time => ⟨time.2, rfl⟩⟩

theorem diagonal_misses_a_paired_reading : ¬ CoversReadout diagonal fullReadout := by
  intro covers
  obtain ⟨parameter, equal⟩ := covers (false, true)
  have first : parameter = false := congrArg Prod.fst equal
  have second : parameter = true := congrArg Prod.snd equal
  exact Bool.false_ne_true (first.symm.trans second)

theorem diagonal_introduces_equality_law :
    (∀ parameter, (fullReadout (diagonal parameter)).1 = (fullReadout (diagonal parameter)).2) ∧
      ¬ (∀ time, (fullReadout time).1 = (fullReadout time).2) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro law
  exact Bool.false_ne_true (law (false, true))

end GCT.Examples.Reparametrization
