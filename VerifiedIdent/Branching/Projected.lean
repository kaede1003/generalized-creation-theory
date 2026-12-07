import VerifiedIdent.Generator.Basic

namespace VerifiedIdent.Branching

theorem run_preserves_projection (model : SourceModel Raw Action Observation)
    (readout : model.State → View)
    (stable : ∀ action first second, readout first = readout second →
      readout (model.act action first) = readout (model.act action second))
    (suffix : List Action) (first second : model.State) (merged : readout first = readout second) :
    readout (model.run suffix first) = readout (model.run suffix second) := by
  induction suffix generalizing first second with
  | nil => exact merged
  | cons action rest ih =>
    exact ih _ _ (stable action first second merged)

theorem projected_continuations_iff (model : SourceModel Raw Action Observation)
    (readout : model.State → View)
    (stable : ∀ action first second, readout first = readout second →
      readout (model.act action first) = readout (model.act action second))
    (origin : model.State) (first second : List Action) :
    (∀ suffix, readout (model.run (first ++ suffix) origin) =
      readout (model.run (second ++ suffix) origin)) ↔
        readout (model.run first origin) = readout (model.run second origin) := by
  constructor
  · intro agrees
    simpa using agrees []
  · intro merged suffix
    rw [model.run_append, model.run_append]
    exact run_preserves_projection model readout stable suffix _ _ merged

theorem target_agrees_after_projected_merge (model : SourceModel Raw Action Observation)
    (readout : model.State → View) (target : model.State → Value)
    (stable : ∀ action first second, readout first = readout second →
      readout (model.act action first) = readout (model.act action second))
    (factors : ∀ first second, readout first = readout second → target first = target second)
    (suffix : List Action) (first second : model.State) (merged : readout first = readout second) :
    target (model.run suffix first) = target (model.run suffix second) :=
  factors _ _ (run_preserves_projection model readout stable suffix first second merged)

end VerifiedIdent.Branching
