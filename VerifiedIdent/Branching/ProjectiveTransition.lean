import VerifiedIdent.Branching.ProjectiveInitialLaw

namespace VerifiedIdent.Branching.ProjectiveLaw

open MeasureTheory ProbabilityTheory Set

universe u v

variable {Level : ℕ → Type u} {Action : Type v}
variable [∀ n, MeasurableSpace (Level n)]
variable (project : (n : ℕ) → Level (n + 1) → Level n)
variable (surjective : ∀ n, Function.Surjective (project n))
variable (step : (n : ℕ) → Action → Kernel (Level n) (Level n))

/-- Each fine transition row projects to the coarse row at its projected current state. -/
def CommutingRows : Prop :=
  ∀ n a (x : Level (n + 1)), (step (n + 1) a x).map (project n) = step n a (project n x)

variable [∀ n, Fintype (Level n)] [∀ n, DiscreteMeasurableSpace (Level n)]

/-- Even a single compatible current state imposes the adjacent row condition. -/
theorem commutingRows_at_state_of_marginals (a : Action) (x : Compatible project)
    (other : Kernel (Compatible project) (Compatible project))
    (marginals : ∀ n, (other x).map (coordinate project n) = step n a (coordinate project n x))
    (n : ℕ) :
    (step (n + 1) a (coordinate project (n + 1) x)).map (project n) =
      step n a (coordinate project n x) := by
  rw [← marginals (n + 1), adjacent_marginals project, marginals n]

variable [∀ n a, IsMarkovKernel (step n a)]
variable (commutes : CommutingRows project step)

include surjective commutes in
private theorem transitionRow_exists (a : Action) (x : Compatible project) :
    ∃ law : Measure (Compatible project),
      IsProbabilityMeasure law ∧
        ∀ n, law.map (coordinate project n) = step n a (coordinate project n x) := by
  apply (exists_unique_initial_law project surjective
    (fun n => step n a (coordinate project n x)) ?_).exists
  intro n
  rw [commutes n a, project_coordinate project n x]

private noncomputable def transitionRow (a : Action) (x : Compatible project) :
    Measure (Compatible project) :=
  (transitionRow_exists project surjective step commutes a x).choose

private instance transitionRow_probability (a : Action) (x : Compatible project) :
    IsProbabilityMeasure (transitionRow project surjective step commutes a x) :=
  (transitionRow_exists project surjective step commutes a x).choose_spec.1

private theorem transitionRow_marginal (a : Action) (n : ℕ) (x : Compatible project) :
    (transitionRow project surjective step commutes a x).map (coordinate project n) =
      step n a (coordinate project n x) :=
  (transitionRow_exists project surjective step commutes a x).choose_spec.2 n

private noncomputable def ambientTransition (a : Action) :
    Kernel (Compatible project) ((n : ℕ) → Level n) where
  toFun x := (transitionRow project surjective step commutes a x).map Subtype.val
  measurable' := by
    letI (x : Compatible project) :
        IsProbabilityMeasure
          ((transitionRow project surjective step commutes a x).map Subtype.val) :=
      isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
    intro cylinderSet member
    obtain ⟨indices, event, measurableEvent, rfl⟩ :=
      (mem_measurableCylinders cylinderSet).mp member
    -- The largest index determines the whole finite restriction of a compatible state.
    have evaluation (x : Compatible project) :
        ((transitionRow project surjective step commutes a x).map Subtype.val)
            (cylinder indices event) =
          step (indices.sup id) a (coordinate project (indices.sup id) x)
            (lowerCoordinates project indices ⁻¹' event) := by
      rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict indices) measurableEvent,
        restrict_law_eq_coordinate_map project, transitionRow_marginal,
        Measure.map_apply (measurable_lowerCoordinates project indices) measurableEvent]
    simp_rw [evaluation]
    exact ((step (indices.sup id) a).measurable_coe
      (measurable_lowerCoordinates project indices measurableEvent)).comp
      (measurable_coordinate project (indices.sup id))

/-- The common transition with the prescribed local rows on the compatible sequence space. -/
noncomputable def globalTransition (a : Action) :
    Kernel (Compatible project) (Compatible project) :=
  (ambientTransition project surjective step commutes a).comapRight
    (measurableEmbedding_compatible project)

private theorem globalTransition_apply (a : Action) (x : Compatible project) :
    globalTransition project surjective step commutes a x =
      transitionRow project surjective step commutes a x :=
  (measurableEmbedding_compatible project).comap_map _

instance globalTransition_isMarkov (a : Action) :
    IsMarkovKernel (globalTransition project surjective step commutes a) := by
  constructor
  intro x
  rw [globalTransition_apply]
  infer_instance

theorem globalTransition_marginal (a : Action) (n : ℕ) (x : Compatible project) :
    (globalTransition project surjective step commutes a x).map (coordinate project n) =
      step n a (coordinate project n x) := by
  rw [globalTransition_apply, transitionRow_marginal]

/-- A row with the prescribed finite-scale marginals is uniquely determined. -/
theorem globalTransition_row_unique (a : Action) (x : Compatible project)
    (law : Measure (Compatible project))
    (marginals : ∀ n, law.map (coordinate project n) = step n a (coordinate project n x)) :
    law = globalTransition project surjective step commutes a x := by
  symm
  exact law_eq_of_coordinate_laws project _ _ fun n =>
    (globalTransition_marginal project surjective step commutes a n x).trans (marginals n).symm

/-- Any kernel with the prescribed coordinate transitions is the common kernel. -/
theorem globalTransition_unique (a : Action)
    (other : Kernel (Compatible project) (Compatible project))
    (marginals : ∀ n x,
      (other x).map (coordinate project n) = step n a (coordinate project n x)) :
    other = globalTransition project surjective step commutes a := by
  ext1 x
  exact globalTransition_row_unique project surjective step commutes a x (other x)
    (fun n => marginals n x)

end VerifiedIdent.Branching.ProjectiveLaw
