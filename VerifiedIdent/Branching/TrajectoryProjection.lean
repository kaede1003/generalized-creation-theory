import VerifiedIdent.Branching.InfiniteTrace
import VerifiedIdent.Branching.ProjectiveLawExtension
import Mathlib.Probability.Kernel.Composition.MeasureComp

namespace VerifiedIdent.Branching

open Finset MeasureTheory Preorder ProbabilityTheory

variable {State Readout Action : Type*} [MeasurableSpace State] [MeasurableSpace Readout]

/-- The complete state trajectory, including the supplied starting state at time zero. -/
noncomputable def scheduledTrajectoryKernel (step : Action → Kernel State State)
    [∀ a, IsMarkovKernel (step a)] (schedule : ℕ → Action) : Kernel State (ℕ → State) :=
  (Kernel.traj (X := fun _ => State) (scheduledHistoryKernel step schedule) 0).comap
    (fun x _ => x) (measurable_pi_lambda _ fun _ => measurable_id)

instance (step : Action → Kernel State State) [∀ a, IsMarkovKernel (step a)] (schedule : ℕ → Action) :
    IsMarkovKernel (scheduledTrajectoryKernel step schedule) := by
  unfold scheduledTrajectoryKernel
  infer_instance

private def readPath {ι : Type*} (read : State → Readout) (p : ι → State) : ι → Readout :=
  fun i => read (p i)

private theorem measurable_readPath {ι : Type*} {read : State → Readout} (hr : Measurable read) :
    Measurable (readPath (ι := ι) read) :=
  measurable_pi_lambda _ fun i => hr.comp (measurable_pi_apply i)

private theorem readPath_append {n : ℕ} (read : State → Readout) (p : PathPrefix State n) :
    readPath read ∘ ProjectiveLaw.extendPrefix (Level := fun _ => State) n p =
      ProjectiveLaw.extendPrefix (Level := fun _ => Readout) n (readPath read p) ∘ read := by
  funext x i
  simp only [Function.comp_apply, readPath, ProjectiveLaw.extendPrefix, IicProdIoc_def]
  split_ifs with hi
  · rfl
  · simp [MeasurableEquiv.piSingleton]

section Projection

variable (step : Action → Kernel State State) (localStep : Action → Kernel Readout Readout)
  [∀ a, IsMarkovKernel (step a)] [∀ a, IsMarkovKernel (localStep a)]
  (schedule : ℕ → Action) {read : State → Readout} (hr : Measurable read)
  (commutes : ∀ a x, (step a x).map read = localStep a (read x))

private noncomputable def prefixRead (n : ℕ) : Kernel (PathPrefix State n) (PathPrefix Readout n) :=
  Kernel.deterministic (readPath read) (measurable_readPath hr)

include commutes hr

private theorem append_commutes (n : ℕ) :
    prefixRead hr (n + 1) ∘ₖ
        Kernel.partialTraj (X := fun _ => State) (scheduledHistoryKernel step schedule) n (n + 1) =
      Kernel.partialTraj (X := fun _ => Readout) (scheduledHistoryKernel localStep schedule) n (n + 1)
        ∘ₖ prefixRead hr n := by
  unfold prefixRead
  rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]
  ext1 p
  rw [Kernel.map_apply _ (measurable_readPath hr), Kernel.comap_apply,
    ProjectiveLaw.partialTraj_succ_apply (Level := fun _ => State),
    ProjectiveLaw.partialTraj_succ_apply (Level := fun _ => Readout),
    Measure.map_map (measurable_readPath hr)
      (ProjectiveLaw.measurable_extendPrefix (Level := fun _ => State) n p),
    readPath_append, ← Measure.map_map
      (ProjectiveLaw.measurable_extendPrefix (Level := fun _ => Readout) n _) hr,
    scheduled_history_kernel_apply, scheduled_history_kernel_apply, commutes]
  rfl

private theorem prefixes_commute (n : ℕ) :
    prefixRead hr n ∘ₖ
        Kernel.partialTraj (X := fun _ => State) (scheduledHistoryKernel step schedule) 0 n =
      Kernel.partialTraj (X := fun _ => Readout) (scheduledHistoryKernel localStep schedule) 0 n
        ∘ₖ prefixRead hr 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Kernel.partialTraj_comp_partialTraj (X := fun _ => State)
          (κ := scheduledHistoryKernel step schedule) (Nat.zero_le n) n.le_succ,
      ← Kernel.partialTraj_comp_partialTraj (X := fun _ => Readout)
          (κ := scheduledHistoryKernel localStep schedule) (Nat.zero_le n) n.le_succ,
      ← Kernel.comp_assoc, append_commutes step localStep schedule hr commutes, Kernel.comp_assoc,
      ih, ← Kernel.comp_assoc]

/-- Pushing the complete trajectory through a commuting readout produces the local trajectory. -/
theorem scheduledTrajectoryKernel_map :
    (scheduledTrajectoryKernel step schedule).map (fun path t => read (path t)) =
      (scheduledTrajectoryKernel localStep schedule).comap read hr := by
  ext1 x
  change ((scheduledTrajectoryKernel step schedule).map (readPath read)) x = _
  rw [Kernel.map_apply _ (measurable_readPath hr), Kernel.comap_apply]
  change observedTrajectoryLaw (scheduledHistoryKernel step schedule) x read =
    Kernel.traj (X := fun _ => Readout) (scheduledHistoryKernel localStep schedule) 0 (fun _ => read x)
  letI := is_probability_measure_observed_trajectory_law (scheduledHistoryKernel step schedule) x hr
  apply (path_laws_eq_iff_prefix_laws_eq _ _).2
  intro n
  rw [path_prefix_law_observed_trajectory _ _ hr, pathPrefixLaw]
  change _ = Measure.map (frestrictLe (π := fun _ => Readout) n) _
  rw [Kernel.traj_map_frestrictLe_apply (X := fun _ => Readout)]
  have h := prefixes_commute step localStep schedule hr commutes n
  unfold prefixRead at h
  rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap] at h
  have rows := DFunLike.congr_fun h (fun _ => x)
  rw [Kernel.map_apply _ (measurable_readPath hr), Kernel.comap_apply] at rows
  exact rows

/-- A projected random start induces the same complete law as projecting the random trajectory. -/
theorem scheduledTrajectory_mixture_map (initial : Measure State) :
    ((scheduledTrajectoryKernel step schedule) ∘ₘ initial).map (fun path t => read (path t)) =
      (scheduledTrajectoryKernel localStep schedule) ∘ₘ initial.map read := by
  rw [Measure.map_comp _ _ (show Measurable (fun (p : ℕ → State) t => read (p t)) from
    measurable_readPath hr),
    scheduledTrajectoryKernel_map step localStep schedule hr commutes,
    ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]

end Projection

/-- Time zero of each fixed-start trajectory has the specified point mass. -/
theorem scheduledTrajectoryKernel_zero (step : Action → Kernel State State)
    [∀ a, IsMarkovKernel (step a)] (schedule : ℕ → Action) (x : State) :
    (scheduledTrajectoryKernel step schedule x).map (fun path => path 0) = Measure.dirac x := by
  let zero : Iic (0 : ℕ) := ⟨0, mem_Iic.mpr le_rfl⟩
  change (Kernel.traj (X := fun _ => State) (scheduledHistoryKernel step schedule) 0 (fun _ => x)).map
    ((fun p : PathPrefix State 0 => p zero) ∘ frestrictLe 0) = _
  rw [← Measure.map_map (measurable_pi_apply zero) (measurable_frestrictLe (X := fun _ => State) 0),
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.map_dirac (measurable_pi_apply zero)]

/-- Mixing over initial states recovers the initial measure at coordinate zero. -/
theorem scheduledTrajectory_mixture_zero (step : Action → Kernel State State)
    [∀ a, IsMarkovKernel (step a)] (schedule : ℕ → Action) (initial : Measure State) :
    ((scheduledTrajectoryKernel step schedule) ∘ₘ initial).map (fun path => path 0) = initial := by
  have hk : (scheduledTrajectoryKernel step schedule).map (fun path => path 0) = Kernel.id := by
    ext1 x
    rw [Kernel.map_apply _ (measurable_pi_apply 0), scheduledTrajectoryKernel_zero, Kernel.id_apply]
  rw [Measure.map_comp _ _ (measurable_pi_apply 0), hk, Measure.id_comp]

end VerifiedIdent.Branching
