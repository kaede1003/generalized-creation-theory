import Mathlib.Data.Set.Basic

namespace GCT.Reparametrization

def pairedReadout (clock : Time → Tick) (observe : Time → Value) (time : Time) : Tick × Value :=
  (clock time, observe time)

/-- Each original reading is attained at some new parameter, possibly over a different old parameter. -/
def CoversReadout (relabel : Parameter → Time) (readout : Time → Reading) : Prop :=
  ∀ time, ∃ parameter, readout (relabel parameter) = readout time

theorem reparametrized_range_subset (relabel : Parameter → Time) (readout : Time → Reading) :
    Set.range (readout ∘ relabel) ⊆ Set.range readout := by
  rintro _ ⟨parameter, rfl⟩
  exact ⟨relabel parameter, rfl⟩

theorem covers_readout_iff_range_eq (relabel : Parameter → Time) (readout : Time → Reading) :
    CoversReadout relabel readout ↔ Set.range (readout ∘ relabel) = Set.range readout := by
  constructor
  · intro covers
    apply Set.Subset.antisymm (reparametrized_range_subset relabel readout)
    rintro _ ⟨time, rfl⟩
    exact covers time
  · intro same time
    have reached : readout time ∈ Set.range readout := ⟨time, rfl⟩
    rw [← same] at reached
    exact reached

/-- Coverage of a fixed readout is exactly what preserves every law about one reading. -/
theorem covers_readout_iff_pointwise_laws (relabel : Parameter → Time) (readout : Time → Reading) :
    CoversReadout relabel readout ↔
      ∀ law : Reading → Prop, (∀ parameter, law (readout (relabel parameter))) ↔ ∀ time, law (readout time) := by
  constructor
  · intro covers law
    constructor
    · intro newLaw time
      obtain ⟨parameter, same⟩ := covers time
      rw [← same]
      exact newLaw parameter
    · exact fun oldLaw parameter => oldLaw (relabel parameter)
  · intro sameLaws
    exact (sameLaws (fun reading => ∃ parameter, readout (relabel parameter) = reading)).mp
      (fun parameter => ⟨parameter, rfl⟩)

theorem covers_readout_of_surjective (relabel : Parameter → Time) (readout : Time → Reading)
    (onto : Function.Surjective relabel) : CoversReadout relabel readout := by
  intro time
  obtain ⟨parameter, hit⟩ := onto time
  exact ⟨parameter, congrArg readout hit⟩

theorem covers_readout_iff_surjective_of_injective (relabel : Parameter → Time) (readout : Time → Reading)
    (distinct : Function.Injective readout) : CoversReadout relabel readout ↔ Function.Surjective relabel := by
  refine ⟨?_, covers_readout_of_surjective relabel readout⟩
  intro covers time
  obtain ⟨parameter, hit⟩ := covers time
  exact ⟨parameter, distinct hit⟩

theorem covers_readout_comp_iff (first : Parameter → Time) (second : Refined → Parameter)
    (readout : Time → Reading) :
    CoversReadout (first ∘ second) readout ↔ CoversReadout first readout ∧ CoversReadout second (readout ∘ first) := by
  constructor
  · intro covers
    refine ⟨?_, fun parameter => covers (first parameter)⟩
    intro time
    obtain ⟨refined, hit⟩ := covers time
    exact ⟨second refined, hit⟩
  · rintro ⟨coversFirst, coversSecond⟩ time
    obtain ⟨parameter, hit⟩ := coversFirst time
    obtain ⟨refined, same⟩ := coversSecond parameter
    exact ⟨refined, same.trans hit⟩

/-- Every designated earlier pair in the new domain maps to an earlier pair in the original domain. -/
def PreservesEarlier (relabel : Parameter → Time) (earlier : Time → Time → Prop)
    (newEarlier : Parameter → Parameter → Prop) : Prop :=
  ∀ first second, newEarlier first second → earlier (relabel first) (relabel second)

theorem preserves_earlier_iff_causal_laws (relabel : Parameter → Time) (earlier : Time → Time → Prop)
    (newEarlier : Parameter → Parameter → Prop) :
    PreservesEarlier relabel earlier newEarlier ↔
      ∀ law : Time → Time → Prop, (∀ first second, earlier first second → law first second) →
        ∀ first second, newEarlier first second → law (relabel first) (relabel second) := by
  constructor
  · intro preserves law originalLaw first second ordered
    exact originalLaw _ _ (preserves first second ordered)
  · intro transfers
    exact transfers earlier (fun _ _ ordered => ordered)

theorem injective_of_preserves_earlier (relabel : Parameter → Time) (earlier : Time → Time → Prop)
    (newEarlier : Parameter → Parameter → Prop)
    (preserves : PreservesEarlier relabel earlier newEarlier)
    (comparable : ∀ first second, first ≠ second → newEarlier first second ∨ newEarlier second first)
    (irreflexive : ∀ time, ¬ earlier time time) : Function.Injective relabel := by
  intro first second equal
  by_contra different
  rcases comparable first second different with ordered | ordered
  · have oldOrder := preserves first second ordered
    rw [equal] at oldOrder
    exact irreflexive _ oldOrder
  · have oldOrder := preserves second first ordered
    rw [equal] at oldOrder
    exact irreflexive _ oldOrder

end GCT.Reparametrization
