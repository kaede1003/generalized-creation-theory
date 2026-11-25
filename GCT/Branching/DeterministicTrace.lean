import GCT.Causality.ProbabilisticFeedback
import GCT.SourceState.Basic

namespace GCT.Branching

open GCT.Causality GCT.Entropy

variable {Raw : Type u} {Action : Type v} {Observation : Type w} {Readout : Type x}

/-- Record the observation after each action of a deterministic run. -/
def deterministicTrace (model : SourceModel Raw Action Observation) (observe : model.State → Readout) :
    model.State → List Action → List (Action × Readout)
  | _, [] => []
  | start, action :: rest =>
    let next := model.act action start
    (action, observe next) :: deterministicTrace model observe next rest

theorem deterministic_trace_map_fst (model : SourceModel Raw Action Observation)
    (observe : model.State → Readout) (start : model.State) (actions : List Action) :
    (deterministicTrace model observe start actions).map Prod.fst = actions := by
  induction actions generalizing start with
  | nil => rfl
  | cons action rest ih => simp [deterministicTrace, ih]

/-- View each deterministic action as a normalized point transition. -/
noncomputable def deterministicTransition (model : SourceModel Raw Action Observation) [Fintype model.State]
    (action : Action) (start : model.State) : Distribution (Finset.univ : Finset model.State) :=
  pointDistribution (model.act action start)

private theorem trace_probability_deterministic_cons (model : SourceModel Raw Action Observation)
    [Fintype model.State] [DecidableEq Readout] (observe : model.State → Readout)
    (start : model.State) (action : Action) (reading : Readout) (rest : List (Action × Readout)) :
    traceProbability (deterministicTransition model) observe start ((action, reading) :: rest) =
      if observe (model.act action start) = reading then
        traceProbability (deterministicTransition model) observe (model.act action start) rest else 0 := by
  rw [traceProbability, Finset.sum_filter,
    Finset.sum_eq_single_of_mem (model.act action start) (Finset.mem_univ _)]
  · simp [deterministicTransition]
  · intro other _ different
    simp [deterministicTransition, different]

open scoped Classical in
/-- A finite record has probability one precisely when it is the canonical
record of the deterministic action word, and probability zero otherwise. -/
theorem trace_probability_deterministic_transition (model : SourceModel Raw Action Observation)
    [Fintype model.State] [DecidableEq Readout] (observe : model.State → Readout)
    (start : model.State) (trace : List (Action × Readout)) :
    traceProbability (deterministicTransition model) observe start trace =
      if deterministicTrace model observe start (trace.map Prod.fst) = trace then 1 else 0 := by
  induction trace generalizing start with
  | nil => simp [traceProbability, deterministicTrace]
  | cons entry rest ih =>
    obtain ⟨action, reading⟩ := entry
    rw [trace_probability_deterministic_cons]
    by_cases reads : observe (model.act action start) = reading
    · simp [deterministicTrace, reads, ih]
    · simp [deterministicTrace, reads]

end GCT.Branching
