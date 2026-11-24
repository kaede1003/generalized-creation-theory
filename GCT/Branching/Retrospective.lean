import GCT.Time.Clock

namespace GCT.Retrospective

def withRecord (present : History → State) (archive : History → Record)
    (history : History) : State × Record :=
  (present history, archive history)

abbrev Recoverable (observe : History → View) (target : History → Value) : Prop :=
  ∃ decode : Clock.Reading observe → Value,
    ∀ history, decode (Clock.read observe history) = target history

theorem recoverable_iff (observe : History → View) (target : History → Value) :
    Recoverable observe target ↔
      ∀ first second, observe first = observe second → target first = target second := by
  constructor
  · rintro ⟨decode, correct⟩ first second equal
    have sameReading : Clock.read observe first = Clock.read observe second := Subtype.ext equal
    exact (correct first).symm.trans ((congrArg decode sameReading).trans (correct second))
  · intro preserves
    obtain ⟨decode, correct, _⟩ := (Clock.decode_iff observe target).mpr preserves
    exact ⟨decode, correct⟩

theorem with_record_iff (present : History → State) (archive : History → Record)
    (target : History → Value) :
    Recoverable (withRecord present archive) target ↔
      ∀ first second, present first = present second → archive first = archive second →
        target first = target second := by
  rw [recoverable_iff]
  constructor
  · intro preserves first second presentEqual archiveEqual
    exact preserves first second (Prod.ext presentEqual archiveEqual)
  · intro preserves first second equal
    exact preserves first second (congrArg Prod.fst equal) (congrArg Prod.snd equal)

theorem late_record_recovery_iff (present : History → State) (capture : State → Record)
    (target : History → Value) :
    Recoverable (withRecord present (capture ∘ present)) target ↔ Recoverable present target := by
  rw [with_record_iff, recoverable_iff]
  constructor
  · intro preserves first second equal
    exact preserves first second equal (congrArg capture equal)
  · intro preserves first second equal _
    exact preserves first second equal

theorem later_recovery_implies_earlier (present : History → State) (archive : History → Record)
    (step : State → Future) (target : History → Value)
    (later : Recoverable (withRecord (step ∘ present) archive) target) :
    Recoverable (withRecord present archive) target := by
  apply (with_record_iff present archive target).mpr
  intro first second presentEqual archiveEqual
  exact (with_record_iff (step ∘ present) archive target).mp later first second
    (congrArg step presentEqual) archiveEqual

end GCT.Retrospective
