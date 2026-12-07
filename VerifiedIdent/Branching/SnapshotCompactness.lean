import VerifiedIdent.Branching.SnapshotInitialization
import Mathlib.Topology.Separation.Hausdorff

namespace VerifiedIdent.Branching

variable {Source : Type u} {Date : Type v} {Level : Type w} {View : Level → Type x}
variable [TopologicalSpace Source]

/-- On a compact legal domain, a dated snapshot with closed matching fibers is
realized exactly when every finite group of readouts has a common same-date witness. -/
theorem dated_snapshot_attainable_iff_finite_on_compact
    (legal : Set Source) (compact : IsCompact legal)
    (date : Source → Date) (observe : (level : Level) → Source → View level)
    (snapshot : Date × ((level : Level) → View level))
    (dateClosed : IsClosed {state | date state = snapshot.1})
    (levelsClosed : ∀ level, IsClosed {state | observe level state = snapshot.2 level}) :
    (∃ state ∈ legal, datedSnapshot date observe state = snapshot) ↔
      ∀ levels : Finset Level, ∃ state ∈ legal,
        date state = snapshot.1 ∧ ∀ level ∈ levels, observe level state = snapshot.2 level := by
  constructor
  · rintro ⟨state, allowed, captured⟩ levels
    obtain ⟨sameDate, sameViews⟩ := (dated_snapshot_eq_iff date observe state snapshot).mp captured
    exact ⟨state, allowed, sameDate, fun level _ => sameViews level⟩
  · intro finiteWitness
    let sameDate : Set Source := {state | date state = snapshot.1}
    let sameView (level : Level) : Set Source := {state | observe level state = snapshot.2 level}
    have finiteInter (levels : Finset Level) :
        ((legal ∩ sameDate) ∩ ⋂ level ∈ levels, sameView level).Nonempty := by
      obtain ⟨state, allowed, dated, reads⟩ := finiteWitness levels
      exact ⟨state, ⟨allowed, dated⟩, Set.mem_iInter.mpr fun level =>
        Set.mem_iInter.mpr fun included => reads level included⟩
    obtain ⟨state, ⟨allowed, dated⟩, reads⟩ :=
      (compact.inter_right dateClosed).inter_iInter_nonempty sameView levelsClosed finiteInter
    exact ⟨state, allowed, (dated_snapshot_eq_iff date observe state snapshot).mpr
      ⟨dated, Set.mem_iInter.mp reads⟩⟩

theorem dated_snapshot_attainable_iff_finite_on_compact_of_continuous
    [TopologicalSpace Date] [T2Space Date]
    [∀ level, TopologicalSpace (View level)] [∀ level, T2Space (View level)]
    (legal : Set Source) (compact : IsCompact legal)
    (date : Source → Date) (observe : (level : Level) → Source → View level)
    (snapshot : Date × ((level : Level) → View level))
    (dateContinuous : Continuous date) (levelsContinuous : ∀ level, Continuous (observe level)) :
    (∃ state ∈ legal, datedSnapshot date observe state = snapshot) ↔
      ∀ levels : Finset Level, ∃ state ∈ legal,
        date state = snapshot.1 ∧ ∀ level ∈ levels, observe level state = snapshot.2 level :=
  dated_snapshot_attainable_iff_finite_on_compact legal compact date observe snapshot
    (isClosed_eq dateContinuous continuous_const)
    (fun level => isClosed_eq (levelsContinuous level) continuous_const)

end VerifiedIdent.Branching
