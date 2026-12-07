import Mathlib.Probability.Kernel.IonescuTulcea.Traj

namespace VerifiedIdent.Branching

open Finset MeasureTheory Preorder ProbabilityTheory

universe u v w

/-- A prefix through time `last`, including the initial coordinate at time zero. -/
abbrev PathPrefix (Value : Type u) (last : ℕ) := Iic last → Value

noncomputable def pathPrefixLaw {Value : Type u} [MeasurableSpace Value]
    (law : Measure (ℕ → Value)) (last : ℕ) : Measure (PathPrefix Value last) :=
  law.map ((Iic last).restrict (π := fun _ => Value))

/-- Initial intervals suffice to compare laws on the product measurable space. -/
theorem path_laws_eq_iff_prefix_laws_eq {Value : Type u} [MeasurableSpace Value]
    (first second : Measure (ℕ → Value)) [IsFiniteMeasure first] :
    first = second ↔ ∀ last, pathPrefixLaw first last = pathPrefixLaw second last := by
  refine ⟨fun equal last => congrArg (fun law => pathPrefixLaw law last) equal, ?_⟩
  intro agrees
  let family (indices : Finset ℕ) := first.map (indices.restrict (π := fun _ => Value))
  have firstLimit : IsProjectiveLimit first family := fun _ => rfl
  letI (indices : Finset ℕ) : IsFiniteMeasure (family indices) := first.isFiniteMeasure_map _
  apply firstLimit.unique
  intro indices
  have included := indices.subset_Iic_sup_id
  have restrictPrefix (law : Measure (ℕ → Value)) : law.map indices.restrict =
      (pathPrefixLaw law (indices.sup id)).map (restrict₂ (π := fun _ => Value) included) := by
    rw [pathPrefixLaw, Measure.map_map (measurable_restrict₂ _) (measurable_restrict _),
      restrict₂_comp_restrict]
  change second.map indices.restrict = first.map indices.restrict
  rw [restrictPrefix second, restrictPrefix first, agrees]

section Trajectory

variable {State : Type u} {OtherState : Type v} {Readout : Type w}
variable [MeasurableSpace State] [MeasurableSpace OtherState] [MeasurableSpace Readout]

private theorem measurable_observe_coordinates {Index : Type*} {observe : State → Readout}
    (measurableObserve : Measurable observe) :
    Measurable (fun (path : Index → State) (time : Index) => observe (path time)) :=
  measurable_pi_lambda _ fun time => measurableObserve.comp (measurable_pi_apply time)

/-- A prescribed command at time `time` evolves the last state of the current prefix. -/
noncomputable def scheduledHistoryKernel {Action : Type v}
    (transition : Action → Kernel State State) (schedule : ℕ → Action) (time : ℕ) :
    Kernel (PathPrefix State time) State :=
  (transition (schedule time)).comap
    (fun history => history ⟨time, mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance {Action : Type v} (transition : Action → Kernel State State)
    [∀ action, IsMarkovKernel (transition action)] (schedule : ℕ → Action) (time : ℕ) :
    IsMarkovKernel (scheduledHistoryKernel transition schedule time) := by
  unfold scheduledHistoryKernel
  infer_instance

theorem scheduled_history_kernel_apply {Action : Type v}
    (transition : Action → Kernel State State) (schedule : ℕ → Action) (time : ℕ)
    (history : PathPrefix State time) :
    scheduledHistoryKernel transition schedule time history =
      transition (schedule time) (history ⟨time, mem_Iic.mpr le_rfl⟩) := rfl

/-- The law of the observed sequence after starting at `start` and following the given history kernels. -/
noncomputable def observedTrajectoryLaw
    (step : (time : ℕ) → Kernel (PathPrefix State time) State) [∀ time, IsMarkovKernel (step time)]
    (start : State) (observe : State → Readout) : Measure (ℕ → Readout) :=
  (Kernel.traj (X := fun _ => State) step 0 (fun _ => start)).map (fun path time => observe (path time))

/-- The law obtained by observing the finite history generated through `last`. -/
noncomputable def observedPrefixLaw
    (step : (time : ℕ) → Kernel (PathPrefix State time) State) [∀ time, IsMarkovKernel (step time)]
    (start : State) (observe : State → Readout) (last : ℕ) : Measure (PathPrefix Readout last) :=
  (Kernel.partialTraj (X := fun _ => State) step 0 last (fun _ => start)).map
    (fun history time => observe (history time))

theorem is_probability_measure_observed_trajectory_law
    (step : (time : ℕ) → Kernel (PathPrefix State time) State) [∀ time, IsMarkovKernel (step time)]
    (start : State) {observe : State → Readout} (measurableObserve : Measurable observe) :
    IsProbabilityMeasure (observedTrajectoryLaw step start observe) :=
  isProbabilityMeasure_map (measurable_observe_coordinates (Index := ℕ) measurableObserve).aemeasurable

/-- The observed infinite law restricts to the observed finite law at every time. -/
theorem path_prefix_law_observed_trajectory
    (step : (time : ℕ) → Kernel (PathPrefix State time) State) [∀ time, IsMarkovKernel (step time)]
    (start : State) {observe : State → Readout} (measurableObserve : Measurable observe) (last : ℕ) :
    pathPrefixLaw (observedTrajectoryLaw step start observe) last = observedPrefixLaw step start observe last := by
  rw [pathPrefixLaw, observedTrajectoryLaw, observedPrefixLaw,
    Measure.map_map (measurable_restrict _)
      (measurable_observe_coordinates (Index := ℕ) measurableObserve),
    ← Kernel.traj_map_frestrictLe_apply (X := fun _ => State) (κ := step) 0 last (fun _ => start),
    Measure.map_map (measurable_observe_coordinates (Index := Iic last) measurableObserve)
      (measurable_frestrictLe _)]
  rfl

/-- The initial observed prefix consists of the single readout of the starting state. -/
theorem observed_prefix_law_zero
    (step : (time : ℕ) → Kernel (PathPrefix State time) State) [∀ time, IsMarkovKernel (step time)]
    (start : State) {observe : State → Readout} (measurableObserve : Measurable observe) :
    observedPrefixLaw step start observe 0 = Measure.dirac (fun _ => observe start) := by
  rw [observedPrefixLaw, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.map_dirac (measurable_observe_coordinates (Index := Iic (0 : ℕ)) measurableObserve)]

/-- There is exactly one probability law with the observed finite-history marginals. -/
theorem exists_unique_observed_trajectory_law
    (step : (time : ℕ) → Kernel (PathPrefix State time) State) [∀ time, IsMarkovKernel (step time)]
    (start : State) {observe : State → Readout} (measurableObserve : Measurable observe) :
    ∃! law : Measure (ℕ → Readout), IsProbabilityMeasure law ∧
      ∀ last, pathPrefixLaw law last = observedPrefixLaw step start observe last := by
  have trajectoryNormalized := is_probability_measure_observed_trajectory_law step start measurableObserve
  have prefixes := path_prefix_law_observed_trajectory step start measurableObserve
  refine ⟨observedTrajectoryLaw step start observe, ⟨trajectoryNormalized, prefixes⟩, ?_⟩
  intro law laws
  letI := laws.1
  exact (path_laws_eq_iff_prefix_laws_eq law _).2 fun last => (laws.2 last).trans (prefixes last).symm

/-- Hidden state spaces may differ. Their observed infinite laws agree exactly when all observed prefixes agree. -/
theorem observed_trajectory_laws_eq_iff_prefix_laws_eq
    (firstStep : (time : ℕ) → Kernel (PathPrefix State time) State)
    (secondStep : (time : ℕ) → Kernel (PathPrefix OtherState time) OtherState)
    [∀ time, IsMarkovKernel (firstStep time)] [∀ time, IsMarkovKernel (secondStep time)]
    (firstStart : State) (secondStart : OtherState)
    {firstObserve : State → Readout} {secondObserve : OtherState → Readout}
    (measurableFirst : Measurable firstObserve) (measurableSecond : Measurable secondObserve) :
    observedTrajectoryLaw firstStep firstStart firstObserve =
        observedTrajectoryLaw secondStep secondStart secondObserve ↔
      ∀ last, observedPrefixLaw firstStep firstStart firstObserve last =
        observedPrefixLaw secondStep secondStart secondObserve last := by
  letI := is_probability_measure_observed_trajectory_law firstStep firstStart measurableFirst
  rw [path_laws_eq_iff_prefix_laws_eq]
  simp only [path_prefix_law_observed_trajectory firstStep firstStart measurableFirst,
    path_prefix_law_observed_trajectory secondStep secondStart measurableSecond]

end Trajectory

end VerifiedIdent.Branching
