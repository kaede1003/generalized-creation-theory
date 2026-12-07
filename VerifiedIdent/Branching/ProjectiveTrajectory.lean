import VerifiedIdent.Branching.ProjectiveTransition
import VerifiedIdent.Branching.TrajectoryProjection

namespace VerifiedIdent.Branching.ProjectiveLaw

open MeasureTheory ProbabilityTheory

universe u v

variable {Level : ℕ → Type u} {Action : Type v}
variable [∀ n, Fintype (Level n)] [∀ n, MeasurableSpace (Level n)]
variable [∀ n, DiscreteMeasurableSpace (Level n)]
variable (project : (n : ℕ) → Level (n + 1) → Level n)
variable (surjective : ∀ n, Function.Surjective (project n))
variable (step : (n : ℕ) → Action → Kernel (Level n) (Level n))
variable [∀ n a, IsMarkovKernel (step n a)]
variable (commutes : CommutingRows project step) (schedule : ℕ → Action)

/-- The joint path kernel on compatible states for a prescribed command sequence. -/
noncomputable def globalTrajectoryKernel : Kernel (Compatible project) (ℕ → Compatible project) :=
  scheduledTrajectoryKernel (globalTransition project surjective step commutes) schedule

instance : IsMarkovKernel (globalTrajectoryKernel project surjective step commutes schedule) := by
  unfold globalTrajectoryKernel
  infer_instance

/-- Observing one coordinate of the entire joint path gives its prescribed local path law. -/
theorem globalTrajectory_projection (n : ℕ) (start : Compatible project) :
    (globalTrajectoryKernel project surjective step commutes schedule start).map
      (fun path t => coordinate project n (path t)) =
    scheduledTrajectoryKernel (step n) schedule (coordinate project n start) := by
  have observePath : Measurable (fun (path : ℕ → Compatible project) t =>
      coordinate project n (path t)) :=
    measurable_pi_lambda _ fun t => (measurable_coordinate project n).comp (measurable_pi_apply t)
  change (scheduledTrajectoryKernel (globalTransition project surjective step commutes)
    schedule start).map _ = _
  rw [← Kernel.map_apply _ observePath, scheduledTrajectoryKernel_map
    (globalTransition project surjective step commutes) (step n) schedule
    (measurable_coordinate project n)
    (fun a x => globalTransition_marginal project surjective step commutes a n x)]
  rfl

theorem globalTrajectory_fixed_zero (start : Compatible project) :
    (globalTrajectoryKernel project surjective step commutes schedule start).map
      (fun path => path 0) = Measure.dirac start :=
  scheduledTrajectoryKernel_zero (globalTransition project surjective step commutes) schedule start

/-- Mixing fixed-source runs preserves the equality of complete local trajectories. -/
theorem globalTrajectory_mixture_projection (initial : Measure (Compatible project)) (n : ℕ) :
    (globalTrajectoryKernel project surjective step commutes schedule ∘ₘ initial).map
      (fun path t => coordinate project n (path t)) =
    scheduledTrajectoryKernel (step n) schedule ∘ₘ initial.map (coordinate project n) :=
  scheduledTrajectory_mixture_map (globalTransition project surjective step commutes) (step n)
    schedule (measurable_coordinate project n)
    (fun a x => globalTransition_marginal project surjective step commutes a n x) initial

theorem globalTrajectory_initial (initial : Measure (Compatible project)) :
    (globalTrajectoryKernel project surjective step commutes schedule ∘ₘ initial).map
      (fun path => path 0) = initial :=
  scheduledTrajectory_mixture_zero (globalTransition project surjective step commutes) schedule initial

/-- One common initial law and one scheduled evolution realize all specified local paths. -/
theorem exists_common_trajectory (marginal : (n : ℕ) → Measure (Level n))
    [∀ n, IsProbabilityMeasure (marginal n)]
    (agrees : ∀ n, (marginal (n + 1)).map (project n) = marginal n) :
    ∃ initial : Measure (Compatible project), IsProbabilityMeasure initial ∧
      (∀ n, initial.map (coordinate project n) = marginal n) ∧
      ∀ n, (globalTrajectoryKernel project surjective step commutes schedule ∘ₘ initial).map
        (fun path t => coordinate project n (path t)) =
      scheduledTrajectoryKernel (step n) schedule ∘ₘ marginal n := by
  obtain ⟨initial, ⟨normalized, initialMarginals⟩, _⟩ :=
    exists_unique_initial_law project surjective marginal agrees
  refine ⟨initial, normalized, initialMarginals, fun n => ?_⟩
  rw [globalTrajectory_mixture_projection, initialMarginals]

end VerifiedIdent.Branching.ProjectiveLaw
