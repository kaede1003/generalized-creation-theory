import VerifiedIdent.Hierarchy.FiniteHorizon
import VerifiedIdent.Hierarchy.ObservationOrder

namespace VerifiedIdent.Branching

variable {Source : Type u} {Date : Type v} {Level : Type w} {View : Level → Type x}

/-- A snapshot records an internal date and a family of readouts of the same state. -/
noncomputable def datedSnapshot (date : Source → Date) (observe : (level : Level) → Source → View level)
    (state : Source) : Date × ((level : Level) → View level) :=
  (date state, VerifiedIdent.Hierarchy.jointReadout observe state)

theorem dated_snapshot_eq_iff (date : Source → Date) (observe : (level : Level) → Source → View level)
    (state : Source) (snapshot : Date × ((level : Level) → View level)) :
    datedSnapshot date observe state = snapshot ↔
      date state = snapshot.1 ∧ ∀ level, observe level state = snapshot.2 level := by
  constructor
  · intro equal
    exact ⟨congrArg Prod.fst equal, fun level => congrFun (congrArg Prod.snd equal) level⟩
  · rintro ⟨sameDate, sameViews⟩
    exact Prod.ext sameDate (funext sameViews)

/-- If one recorded readout determines all the others and the date, it suffices to check that readout's attainability. -/
theorem dated_snapshot_attainable_iff_of_anchor (date : Source → Date)
    (observe : (level : Level) → Source → View level) (anchor : Level)
    (dateFromAnchor : View anchor → Date) (viewFromAnchor : (level : Level) → View anchor → View level)
    (determinesDate : ∀ state, date state = dateFromAnchor (observe anchor state))
    (determinesViews : ∀ level state, observe level state = viewFromAnchor level (observe anchor state))
    (snapshot : Date × ((level : Level) → View level)) :
    (∃ state, datedSnapshot date observe state = snapshot) ↔
      (∃ state, observe anchor state = snapshot.2 anchor) ∧
        dateFromAnchor (snapshot.2 anchor) = snapshot.1 ∧
        ∀ level, viewFromAnchor level (snapshot.2 anchor) = snapshot.2 level := by
  constructor
  · rintro ⟨state, captured⟩
    obtain ⟨sameDate, sameViews⟩ := (dated_snapshot_eq_iff date observe state snapshot).mp captured
    refine ⟨⟨state, sameViews anchor⟩, ?_, ?_⟩
    · rw [← sameViews anchor, ← determinesDate state, sameDate]
    · intro level
      rw [← sameViews anchor, ← determinesViews level state, sameViews level]
  · rintro ⟨⟨state, sameAnchor⟩, sameDate, sameViews⟩
    refine ⟨state, (dated_snapshot_eq_iff date observe state snapshot).mpr ⟨?_, ?_⟩⟩
    · rw [determinesDate state, sameAnchor, sameDate]
    · intro level
      rw [determinesViews level state, sameAnchor, sameViews level]

/-- A snapshot initializes a unique future response exactly when it is attained and all completions agree. -/
theorem unique_response_iff_attainable_and_agreement (model : SourceModel Raw Action Observation)
    (capture : model.State → Record) (snapshot : Record) :
    (∃! response : List Action → Observation,
      ∃ state : model.State, capture state = snapshot ∧ model.response state = response) ↔
      (∃ state : model.State, capture state = snapshot) ∧
        ∀ first second : model.State, capture first = snapshot → capture second = snapshot →
          model.response first = model.response second := by
  constructor
  · rintro ⟨_, ⟨state, captured, _⟩, unique⟩
    refine ⟨⟨state, captured⟩, fun first second matchFirst matchSecond => ?_⟩
    exact (unique _ ⟨first, matchFirst, rfl⟩).trans (unique _ ⟨second, matchSecond, rfl⟩).symm
  · rintro ⟨⟨state, captured⟩, agrees⟩
    refine ⟨model.response state, ⟨state, captured, rfl⟩, ?_⟩
    rintro other ⟨second, matchSecond, response⟩
    exact response.symm.trans (agrees second state matchSecond captured)

/-- In a finite model, all completions of an attained snapshot agree on the future iff they agree up to the distinguishing bound. -/
theorem unique_response_iff_attainable_and_agreement_through_bound (model : SourceModel Raw Action Observation)
    [Finite model.State] (capture : model.State → Record) (snapshot : Record) :
    (∃! response : List Action → Observation,
      ∃ state : model.State, capture state = snapshot ∧ model.response state = response) ↔
      (∃ state : model.State, capture state = snapshot) ∧
        ∀ first second : model.State, capture first = snapshot → capture second = snapshot →
          ∀ actions, actions.length ≤ Nat.card model.State - 2 →
            model.response first actions = model.response second actions := by
  rw [unique_response_iff_attainable_and_agreement]
  constructor
  · rintro ⟨attained, agrees⟩
    exact ⟨attained, fun first second matchFirst matchSecond actions _ =>
      congrFun (agrees first second matchFirst matchSecond) actions⟩
  · rintro ⟨attained, agrees⟩
    refine ⟨attained, fun first second matchFirst matchSecond => ?_⟩
    classical
    by_contra different
    obtain ⟨actions, within, differs⟩ := VerifiedIdent.Hierarchy.distinguishing_word_within_state_bound model first second different
    exact differs (agrees first second matchFirst matchSecond actions within)

end VerifiedIdent.Branching
