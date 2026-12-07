import VerifiedIdent.Branching.ProjectiveLawExtension

namespace VerifiedIdent.Branching.ProjectiveLaw

open MeasureTheory Finset Filter Set

universe u

variable {Level : ℕ → Type u} (project : (n : ℕ) → Level (n + 1) → Level n)

/-- Sequences whose adjacent coordinates project to one another. -/
abbrev Compatible := {x : (n : ℕ) → Level n // ∀ n, project n (x (n + 1)) = x n}

def coordinate (n : ℕ) (x : Compatible project) : Level n := x.val n

theorem project_coordinate (n : ℕ) (x : Compatible project) :
    project n (coordinate project (n + 1) x) = coordinate project n x :=
  x.property n

/-- Compose adjacent projections from a finer level down to a specified level. -/
def projectTo {i j : ℕ} (le : i ≤ j) : Level j → Level i :=
  Nat.leRecOn (C := fun k => Level k → Level i) le (fun {k} down => down ∘ project k) id

theorem projectTo_coordinate {i j : ℕ} (le : i ≤ j) (x : Compatible project) :
    projectTo project le (coordinate project j x) = coordinate project i x := by
  induction j, le using Nat.le_induction with
  | base =>
    rw [projectTo, Nat.leRecOn_self]
    rfl
  | succ j le ih =>
    rw [projectTo, Nat.leRecOn_succ le]
    change projectTo project le (project j (coordinate project (j + 1) x)) = _
    rw [project_coordinate project j x]
    exact ih

section Measurable

variable [∀ n, MeasurableSpace (Level n)]

theorem measurable_coordinate (n : ℕ) : Measurable (coordinate project n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

variable [∀ n, Fintype (Level n)] [∀ n, DiscreteMeasurableSpace (Level n)]

theorem measurableSet_compatible :
    MeasurableSet {x : (n : ℕ) → Level n | ∀ n, project n (x (n + 1)) = x n} := by
  rw [show {x : (n : ℕ) → Level n | ∀ n, project n (x (n + 1)) = x n} =
      ⋂ n, {x : (i : ℕ) → Level i | project n (x (n + 1)) = x n} from by ext; simp]
  refine MeasurableSet.iInter fun (n : ℕ) => ?_
  let pair (x : (n : ℕ) → Level n) : Level n × Level n := (project n (x (n + 1)), x n)
  have pairMeasurable : Measurable pair :=
    ((measurable_of_finite (project n)).comp (measurable_pi_apply (n + 1))).prodMk
      (measurable_pi_apply n)
  exact pairMeasurable (MeasurableSet.of_discrete (s := {p | p.1 = p.2}))

theorem measurableEmbedding_compatible :
    MeasurableEmbedding (Subtype.val : Compatible project → (n : ℕ) → Level n) :=
  MeasurableEmbedding.subtype_coe (measurableSet_compatible project)

/-- Every joint finite restriction of a compatible sequence is determined by one coordinate. -/
noncomputable def lowerCoordinates (indices : Finset ℕ) (value : Level (indices.sup id))
    (i : indices) : Level i :=
  projectTo project (Finset.le_sup (f := id) i.property) value

theorem measurable_lowerCoordinates (indices : Finset ℕ) :
    Measurable (lowerCoordinates project indices) :=
  measurable_of_finite _

theorem restrict_law_eq_coordinate_map (law : Measure (Compatible project))
    (indices : Finset ℕ) :
    (law.map Subtype.val).map (indices.restrict (π := Level)) =
      (law.map (coordinate project (indices.sup id))).map (lowerCoordinates project indices) := by
  rw [Measure.map_map (Finset.measurable_restrict _) measurable_subtype_coe,
    Measure.map_map (measurable_lowerCoordinates project indices) (measurable_coordinate project _)]
  congr 1
  funext x i
  exact (projectTo_coordinate project _ x).symm

/-- The given scale observables distinguish laws on their compatible sequence space. -/
theorem law_eq_of_coordinate_laws (first second : Measure (Compatible project))
    [IsFiniteMeasure first]
    (agrees : ∀ n, first.map (coordinate project n) = second.map (coordinate project n)) :
    first = second := by
  let firstProduct : Measure ((n : ℕ) → Level n) := first.map Subtype.val
  let secondProduct : Measure ((n : ℕ) → Level n) := second.map Subtype.val
  let cylinders (indices : Finset ℕ) := firstProduct.map (indices.restrict (π := Level))
  letI : IsFiniteMeasure firstProduct := first.isFiniteMeasure_map _
  letI (indices : Finset ℕ) : IsFiniteMeasure (cylinders indices) :=
    firstProduct.isFiniteMeasure_map _
  have hFirst : IsProjectiveLimit firstProduct cylinders := fun _ => rfl
  have hSecond : IsProjectiveLimit secondProduct cylinders := by
    intro indices
    change (second.map Subtype.val).map (indices.restrict (π := Level)) =
      (first.map Subtype.val).map (indices.restrict (π := Level))
    rw [restrict_law_eq_coordinate_map project, restrict_law_eq_coordinate_map project, agrees]
  have equal := congrArg (Measure.comap (Subtype.val : Compatible project → (n : ℕ) → Level n))
    (hFirst.unique hSecond)
  simpa only [firstProduct, secondProduct, (measurableEmbedding_compatible project).comap_map]
    using equal

theorem adjacent_marginals (law : Measure (Compatible project)) (n : ℕ) :
    (law.map (coordinate project (n + 1))).map (project n) = law.map (coordinate project n) := by
  rw [Measure.map_map (measurable_of_finite _) (measurable_coordinate project _)]
  exact congrArg (fun f => law.map f) (funext (project_coordinate project n))

/-- The adjacent projection conditions give one probability law on compatible sequences. -/
theorem exists_unique_initial_law
    (surjective : ∀ n, Function.Surjective (project n))
    (marginal : (n : ℕ) → Measure (Level n)) [∀ n, IsProbabilityMeasure (marginal n)]
    (agrees : ∀ n, (marginal (n + 1)).map (project n) = marginal n) :
    ∃! law : Measure (Compatible project),
      IsProbabilityMeasure law ∧ ∀ n, law.map (coordinate project n) = marginal n := by
  obtain ⟨ambient, normalized, ambientMarginals, supported⟩ :=
    exists_ambientLaw project surjective marginal agrees
  letI : IsProbabilityMeasure ambient := normalized
  let includeState : Compatible project → (n : ℕ) → Level n := Subtype.val
  have embedding : MeasurableEmbedding includeState := measurableEmbedding_compatible project
  have fullRange : ∀ᵐ x ∂ambient, x ∈ range includeState := by
    filter_upwards [supported] with x legal
    exact ⟨⟨x, legal⟩, rfl⟩
  let law := ambient.comap includeState
  haveI : IsProbabilityMeasure law := embedding.isProbabilityMeasure_comap fullRange
  have packed : law.map includeState = ambient := by
    change (ambient.comap includeState).map includeState = ambient
    rw [embedding.map_comap, Measure.restrict_eq_self_of_ae_mem fullRange]
  have marginals (n : ℕ) : law.map (coordinate project n) = marginal n := by
    calc
      law.map (coordinate project n) = (law.map includeState).map (fun x => x n) :=
        (Measure.map_map (measurable_pi_apply n) embedding.measurable).symm
      _ = marginal n := packed ▸ ambientMarginals n
  refine ⟨law, ⟨inferInstance, marginals⟩, ?_⟩
  rintro other ⟨otherNormalized, otherMarginals⟩
  letI : IsProbabilityMeasure other := otherNormalized
  exact law_eq_of_coordinate_laws project other law fun n => (otherMarginals n).trans (marginals n).symm

/-- Given surjective projections, adjacent agreement exactly characterizes realization. -/
theorem exists_unique_initial_law_iff
    (surjective : ∀ n, Function.Surjective (project n))
    (marginal : (n : ℕ) → Measure (Level n)) [∀ n, IsProbabilityMeasure (marginal n)] :
    (∃! law : Measure (Compatible project),
      IsProbabilityMeasure law ∧ ∀ n, law.map (coordinate project n) = marginal n) ↔
      ∀ n, (marginal (n + 1)).map (project n) = marginal n := by
  refine ⟨?_, exists_unique_initial_law project surjective marginal⟩
  rintro ⟨law, ⟨_, marginals⟩, _⟩ n
  rw [← marginals (n + 1), adjacent_marginals project, marginals n]

end Measurable

section Closed

variable [∀ n, TopologicalSpace (Level n)]

theorem isClosed_compatible [∀ n, DiscreteTopology (Level n)] :
    IsClosed {x : (n : ℕ) → Level n | ∀ n, project n (x (n + 1)) = x n} := by
  rw [show {x : (n : ℕ) → Level n | ∀ n, project n (x (n + 1)) = x n} =
      ⋂ n, {x : (i : ℕ) → Level i | project n (x (n + 1)) = x n} from by ext; simp]
  refine isClosed_iInter fun (n : ℕ) => ?_
  exact isClosed_eq
    ((continuous_of_discreteTopology (f := project n)).comp (continuous_apply (n + 1)))
    (continuous_apply n)

/-- Closed constraints on compatible sequences are determined by their coordinate images. -/
theorem mem_closed_iff_coordinates {legal : Set (Compatible project)} (closed : IsClosed legal)
    (x : Compatible project) :
    x ∈ legal ↔ ∀ n, coordinate project n x ∈ coordinate project n '' legal := by
  refine ⟨fun hx n => mem_image_of_mem _ hx, fun hx => ?_⟩
  choose witnesses inLegal sameCoordinate using hx
  have convergence : Tendsto witnesses atTop (nhds x) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with j le
    change coordinate project i x = coordinate project i (witnesses j)
    rw [← projectTo_coordinate project le x, ← projectTo_coordinate project le (witnesses j),
      sameCoordinate j]
  exact closed.mem_of_tendsto convergence (Eventually.of_forall inLegal)

variable [∀ n, MeasurableSpace (Level n)] [∀ n, DiscreteMeasurableSpace (Level n)]

/-- A closed legal domain has full mass precisely when every coordinate image has full mass. -/
theorem closed_support_iff (law : Measure (Compatible project)) [IsProbabilityMeasure law]
    {legal : Set (Compatible project)} (closed : IsClosed legal) :
    law legal = 1 ↔ ∀ n, (law.map (coordinate project n)) (coordinate project n '' legal) = 1 := by
  simp_rw [Measure.map_apply (measurable_coordinate project _) MeasurableSet.of_discrete]
  refine ⟨fun full n => le_antisymm prob_le_one ?_, fun full => ?_⟩
  · rw [← full]
    exact measure_mono (subset_preimage_image _ _)
  have measurableCylinder (n : ℕ) :
      MeasurableSet ((coordinate project n) ⁻¹' (coordinate project n '' legal)) :=
    measurable_coordinate project n MeasurableSet.of_discrete
  have legalEq : legal = ⋂ n, (coordinate project n) ⁻¹' (coordinate project n '' legal) := by
    ext x
    simp only [mem_iInter, Set.mem_preimage, mem_closed_iff_coordinates project closed x]
  have legalMeasurable : MeasurableSet legal := by
    rw [legalEq]
    exact MeasurableSet.iInter measurableCylinder
  apply (mem_ae_iff_prob_eq_one legalMeasurable).mp
  have allCoordinates : ∀ᵐ x ∂law, ∀ n, x ∈ coordinate project n ⁻¹' (coordinate project n '' legal) :=
    ae_all_iff.mpr fun n => (mem_ae_iff_prob_eq_one (measurableCylinder n)).mpr (full n)
  filter_upwards [allCoordinates] with x hx
  exact (mem_closed_iff_coordinates project closed x).mpr hx

end Closed

end VerifiedIdent.Branching.ProjectiveLaw
