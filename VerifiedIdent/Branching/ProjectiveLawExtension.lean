import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

namespace VerifiedIdent.Branching.ProjectiveLaw

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

section Fiber

variable {Coarse Fine : Type*} [MeasurableSpace Coarse] [DiscreteMeasurableSpace Coarse]
  [MeasurableSpace Fine] [DiscreteMeasurableSpace Fine]
  (project : Fine → Coarse) (surjective : Function.Surjective project) (fine : Measure Fine)

/-- Each row is the conditional law in a positive-mass fiber. For a zero-mass
fiber, surjectivity supplies a point on which to concentrate the row. -/
private noncomputable def fiberKernel : Kernel Coarse Fine := by
  classical
  exact ⟨fun x ↦ if fine (project ⁻¹' {x}) = 0 then
    Measure.dirac (Classical.choose (surjective x))
    else ProbabilityTheory.cond fine (project ⁻¹' {x}), Measurable.of_discrete⟩

private instance [IsProbabilityMeasure fine] : IsMarkovKernel (fiberKernel project surjective fine) := by
  classical
  refine ⟨fun x ↦ ?_⟩
  change IsProbabilityMeasure (if fine (project ⁻¹' {x}) = 0 then
    Measure.dirac (Classical.choose (surjective x)) else ProbabilityTheory.cond fine (project ⁻¹' {x}))
  split
  · infer_instance
  · exact cond_isProbabilityMeasure (by assumption)

private theorem ae_fiberKernel (x : Coarse) :
    ∀ᵐ y ∂fiberKernel project surjective fine x, project y = x := by
  classical
  change ∀ᵐ y ∂(if fine (project ⁻¹' {x}) = 0 then
    Measure.dirac (Classical.choose (surjective x)) else ProbabilityTheory.cond fine (project ⁻¹' {x})),
    project y = x
  split
  · rw [ae_dirac_eq]
    exact Classical.choose_spec (surjective x)
  · exact ae_cond_mem MeasurableSet.of_discrete

private theorem fiberKernel_comp [Fintype Coarse] [IsProbabilityMeasure fine] :
    fiberKernel project surjective fine ∘ₘ fine.map project = fine := by
  classical
  refine (Eq.trans ?_ (sum_meas_smul_cond_fiber (Measurable.of_discrete (f := project)) fine))
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_fintype]
  -- The terms with zero fiber mass vanish regardless of the chosen row.
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (.singleton x)]
  change fine (project ⁻¹' {x}) • (if fine (project ⁻¹' {x}) = 0 then
    Measure.dirac (Classical.choose (surjective x)) else ProbabilityTheory.cond fine (project ⁻¹' {x})) =
    fine (project ⁻¹' {x}) • ProbabilityTheory.cond fine (project ⁻¹' {x})
  split <;> simp_all

end Fiber

section Tower

universe u
variable {Level : ℕ → Type u} [∀ n, MeasurableSpace (Level n)]

abbrev ScalePrefix (Level : ℕ → Type u) (n : ℕ) :=
  (i : Iic n) → Level i

private noncomputable def last (n : ℕ) (x : ScalePrefix Level n) : Level n :=
  x ⟨n, mem_Iic.2 le_rfl⟩

private theorem measurable_last (n : ℕ) : Measurable (last (Level := Level) n) :=
  measurable_pi_apply _

private noncomputable def firstPrefix (x : Level 0) : ScalePrefix Level 0 :=
  fun i ↦ (Nat.eq_zero_of_le_zero (mem_Iic.1 i.2)).symm ▸ x

omit [∀ n, MeasurableSpace (Level n)] in
private theorem last_firstPrefix (x : Level 0) : last 0 (firstPrefix x) = x := rfl

/-- Append a new coordinate to a finite dependent prefix. -/
noncomputable def extendPrefix (n : ℕ) (x : ScalePrefix Level n) (y : Level (n + 1)) :
    ScalePrefix Level (n + 1) :=
  IicProdIoc n (n + 1) (x, MeasurableEquiv.piSingleton n y)

theorem measurable_extendPrefix (n : ℕ) (x : ScalePrefix Level n) :
    Measurable (extendPrefix n x) :=
  measurable_IicProdIoc.comp (measurable_const.prodMk (MeasurableEquiv.piSingleton n).measurable)

private theorem last_extendPrefix (n : ℕ) (x : ScalePrefix Level n) (y : Level (n + 1)) :
    last (n + 1) (extendPrefix n x y) = y := by
  simp [last, extendPrefix, IicProdIoc, MeasurableEquiv.piSingleton]

private theorem prev_extendPrefix (n : ℕ) (x : ScalePrefix Level n) (y : Level (n + 1)) :
    extendPrefix n x y ⟨n, mem_Iic.2 n.le_succ⟩ = last n x := by
  simp [last, extendPrefix, IicProdIoc]

/-- One trajectory step appends the sampled coordinate to the fixed prefix. -/
theorem partialTraj_succ_apply
    (step : (n : ℕ) → Kernel (ScalePrefix Level n) (Level (n + 1)))
    [∀ n, IsMarkovKernel (step n)] (n : ℕ) (x : ScalePrefix Level n) :
    Kernel.partialTraj step n (n + 1) x = (step n x).map (extendPrefix n x) := by
  have measurableSingleton := (MeasurableEquiv.piSingleton (X := Level) n).measurable
  letI := Kernel.IsMarkovKernel.map (step n) measurableSingleton
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ measurable_IicProdIoc, Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Kernel.map_apply _ measurableSingleton,
    Measure.map_map measurable_IicProdIoc measurable_prodMk_left,
    Measure.map_map (measurable_IicProdIoc.comp measurable_prodMk_left) measurableSingleton]
  rfl

variable [∀ n, DiscreteMeasurableSpace (Level n)] [∀ n, Fintype (Level n)]

private theorem measurableSet_link (n : ℕ) (project : Level (n + 1) → Level n) :
    MeasurableSet {x : ScalePrefix Level (n + 1) |
      project (last (n + 1) x) = x ⟨n, mem_Iic.2 n.le_succ⟩} :=
  measurableSet_eq_fun_of_countable (Measurable.of_discrete.comp (measurable_last _))
    (measurable_pi_apply _)

/-- Consistent probability marginals on a tower of finite scales give a probability
law on the product that satisfies every adjacent projection almost surely. -/
theorem exists_ambientLaw (project : (n : ℕ) → Level (n + 1) → Level n)
    (surjective : ∀ n, Function.Surjective (project n))
    (marginal : (n : ℕ) → Measure (Level n)) [∀ n, IsProbabilityMeasure (marginal n)]
    (agrees : ∀ n, (marginal (n + 1)).map (project n) = marginal n) :
    ∃ law : Measure (∀ n, Level n), IsProbabilityMeasure law ∧
      (∀ n, law.map (fun x => x n) = marginal n) ∧
      ∀ᵐ x ∂law, ∀ n, project n (x (n + 1)) = x n := by
  let row (n : ℕ) := fiberKernel (project n) (surjective n) (marginal (n + 1))
  let step (n : ℕ) := (row n).comap (last n) (measurable_last n)
  haveI (n : ℕ) : IsMarkovKernel (step n) := by
    dsimp only [step, row]
    infer_instance
  let initial := (marginal 0).map firstPrefix
  have hInitial : Measurable (firstPrefix (Level := Level)) := Measurable.of_discrete
  haveI : IsProbabilityMeasure initial := isProbabilityMeasure_map hInitial.aemeasurable
  let law := Kernel.traj step 0 ∘ₘ initial
  let prefixLaw (n : ℕ) := law.map (frestrictLe n)
  have hprefix (n : ℕ) : prefixLaw n = Kernel.partialTraj step 0 n ∘ₘ initial := by
    change (Kernel.traj step 0 ∘ₘ initial).map (frestrictLe n) = _
    rw [Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe]
  have hstep (n : ℕ) :
      prefixLaw (n + 1) = Kernel.partialTraj step n (n + 1) ∘ₘ prefixLaw n := by
    rw [hprefix, hprefix, Measure.comp_assoc, Kernel.partialTraj_comp_partialTraj
      (Nat.zero_le n) n.le_succ]
  have hlast (n : ℕ) : (prefixLaw n).map (last n) = marginal n := by
    induction n with
    | zero =>
        rw [hprefix, Kernel.partialTraj_self, Measure.id_comp, Measure.map_map (measurable_last _) hInitial]
        simpa only [Function.comp_def, last_firstPrefix] using
          (Measure.map_id (μ := marginal 0))
    | succ n ih =>
        have hkernel : (Kernel.partialTraj step n (n + 1)).map (last (n + 1)) = step n := by
          ext1 x
          rw [Kernel.map_apply _ (measurable_last _), partialTraj_succ_apply,
            Measure.map_map (measurable_last _) (measurable_extendPrefix _ _)]
          simpa only [Function.comp_def, last_extendPrefix] using
            (Measure.map_id (μ := step n x))
        rw [hstep, Measure.map_comp _ _ (measurable_last _), hkernel]
        change (row n).comap (last n) (measurable_last n) ∘ₘ prefixLaw n = _
        rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
          Measure.deterministic_comp_eq_map, ih, ← agrees n]
        exact fiberKernel_comp (project n) (surjective n) (marginal (n + 1))
  refine ⟨law, inferInstance, fun n ↦ ?_, ae_all_iff.mpr fun n ↦ ?_⟩
  · rw [← hlast n]
    exact (Measure.map_map (measurable_last n) (measurable_frestrictLe n)).symm
  · have hmeas := measurableSet_link n (project n)
    apply (ae_map_iff (measurable_frestrictLe (n + 1)).aemeasurable hmeas).mp
    change ∀ᵐ x ∂prefixLaw (n + 1), project n (last (n + 1) x) = x ⟨n, mem_Iic.2 n.le_succ⟩
    rw [hstep, Measure.comp_eq_comp_const_apply]
    apply Kernel.ae_comp_of_ae_ae hmeas
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [partialTraj_succ_apply]
    apply (ae_map_iff (measurable_extendPrefix n x).aemeasurable hmeas).mpr
    simp only [last_extendPrefix, prev_extendPrefix]
    exact ae_fiberKernel (project n) (surjective n) (marginal (n + 1)) (last n x)

end Tower

end VerifiedIdent.Branching.ProjectiveLaw
