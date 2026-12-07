import VerifiedIdent.Branching.InfiniteTrace
import VerifiedIdent.Branching.ProjectiveInitialLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace VerifiedIdent.Examples.ProjectiveInitialLaw

open Filter Finset VerifiedIdent.Branching MeasureTheory Topology
open scoped ENNReal

/-- Binary words through position `n` with no adjacent true entries. -/
def LegalPrefix (n : ℕ) :=
  {word : PathPrefix Bool n // ∀ (i : ℕ) (h : i + 1 ≤ n),
    ¬ (word ⟨i, mem_Iic.mpr (Nat.le_trans (Nat.le_succ i) h)⟩ = true ∧
      word ⟨i + 1, mem_Iic.mpr h⟩ = true)}

noncomputable instance (n : ℕ) : Fintype (LegalPrefix n) := by
  classical
  unfold LegalPrefix
  infer_instance

instance (n : ℕ) : MeasurableSpace (LegalPrefix n) := by
  unfold LegalPrefix
  infer_instance

instance (n : ℕ) : DiscreteMeasurableSpace (LegalPrefix n) := by
  unfold LegalPrefix
  infer_instance

instance (n : ℕ) : TopologicalSpace (LegalPrefix n) := by
  unfold LegalPrefix
  infer_instance

instance (n : ℕ) : DiscreteTopology (LegalPrefix n) := by
  unfold LegalPrefix
  infer_instance

noncomputable def zeroWord (n : ℕ) : LegalPrefix n :=
  ⟨fun _ => false, by simp⟩

instance (n : ℕ) : Nonempty (LegalPrefix n) := ⟨zeroWord n⟩

noncomputable def oneAt (n position : ℕ) : LegalPrefix n where
  val j := decide (j.val = position)
  property := by
    intro i _ both
    have first : i = position := of_decide_eq_true both.1
    have second : i + 1 = position := of_decide_eq_true both.2
    exact Nat.succ_ne_self i (second.trans first.symm)

noncomputable def truncate (n : ℕ) (word : LegalPrefix (n + 1)) : LegalPrefix n where
  val j := word.val ⟨j.val, mem_Iic.mpr ((mem_Iic.mp j.property).trans (Nat.le_succ n))⟩
  property i h := word.property i (h.trans (Nat.le_succ n))

private noncomputable def appendFalse (n : ℕ) (word : LegalPrefix n) : LegalPrefix (n + 1) where
  val j := if h : j.val ≤ n then word.val ⟨j.val, mem_Iic.mpr h⟩ else false
  property := by
    intro i _ both
    by_cases ih : i + 1 ≤ n
    · have earlier : i ≤ n := (Nat.le_succ i).trans ih
      exact word.property i ih ⟨by simpa [earlier] using both.1, by simpa [ih] using both.2⟩
    · simpa [ih] using both.2

theorem truncate_surjective (n : ℕ) : Function.Surjective (truncate n) := by
  intro word
  refine ⟨appendFalse n word, Subtype.ext ?_⟩
  funext j
  change (if h : j.val ≤ n then word.val ⟨j.val, mem_Iic.mpr h⟩ else false) = word.val j
  simp [mem_Iic.mp j.property]

@[simp] theorem truncate_zeroWord (n : ℕ) : truncate n (zeroWord (n + 1)) = zeroWord n := rfl

@[simp] theorem truncate_oneAt (n position : ℕ) :
    truncate n (oneAt (n + 1) position) = oneAt n position := rfl

noncomputable def marginal (n : ℕ) : Measure (LegalPrefix n) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (zeroWord n) + (1 / 2 : ℝ≥0∞) • Measure.dirac (oneAt n 0)

instance (n : ℕ) : IsProbabilityMeasure (marginal n) := by
  constructor
  simpa [marginal, Measure.add_apply, Measure.smul_apply] using ENNReal.add_halves 1

theorem marginal_consistent (n : ℕ) :
    (marginal (n + 1)).map (truncate n) = marginal n := by
  have measurableTruncate : Measurable (truncate n) := Measurable.of_discrete
  simp [marginal, Measure.map_add _ _ measurableTruncate, Measure.map_smul,
    Measure.map_dirac measurableTruncate]

private theorem zero_ne_first (n : ℕ) : zeroWord n ≠ oneAt n 0 := by
  intro equal
  have e := congrArg (fun word : LegalPrefix n => word.val ⟨0, mem_Iic.mpr (Nat.zero_le n)⟩) equal
  exact Bool.noConfusion e

theorem two_distinct_atoms (n : ℕ) :
    marginal n {zeroWord n} = 1 / 2 ∧ marginal n {oneAt n 0} = 1 / 2 := by
  simp [marginal, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.indicator_apply, zero_ne_first n, (zero_ne_first n).symm]

theorem third_prefix_zero_mass : marginal 1 {oneAt 1 1} = 0 := by
  have zero_ne_second : zeroWord 1 ≠ oneAt 1 1 := by
    intro equal
    have e := congrArg (fun word : LegalPrefix 1 => word.val ⟨1, mem_Iic.mpr le_rfl⟩) equal
    exact Bool.noConfusion e
  have first_ne_second : oneAt 1 0 ≠ oneAt 1 1 := by
    intro equal
    have e := congrArg (fun word : LegalPrefix 1 => word.val ⟨0, mem_Iic.mpr (Nat.zero_le 1)⟩) equal
    exact Bool.noConfusion e
  simp [marginal, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.indicator_apply, zero_ne_second, first_ne_second]

/-- The coarse zero-mass word still has legal lifts, and the entire finer fiber has zero mass. -/
theorem third_prefix_zero_fiber :
    (∃ word, truncate 1 word = oneAt 1 1) ∧
      marginal 2 (truncate 1 ⁻¹' {oneAt 1 1}) = 0 := by
  refine ⟨truncate_surjective 1 (oneAt 1 1), ?_⟩
  rw [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    marginal_consistent, third_prefix_zero_mass]

section CommonLaw

open VerifiedIdent.Branching.ProjectiveLaw

noncomputable def zeroPath : Compatible truncate :=
  ⟨zeroWord, truncate_zeroWord⟩

noncomputable def firstPath : Compatible truncate :=
  ⟨fun n => oneAt n 0, fun n => truncate_oneAt n 0⟩

noncomputable def legalPaths : Set (Compatible truncate) := {zeroPath, firstPath}

theorem legalPaths_closed : IsClosed legalPaths := by
  exact isClosed_singleton.union isClosed_singleton

theorem legal_prefix_projection (n : ℕ) :
    coordinate truncate n '' legalPaths = {zeroWord n, oneAt n 0} := by
  simp [legalPaths, zeroPath, firstPath, coordinate, Set.image_insert_eq]

theorem legal_prefix_mass (n : ℕ) : marginal n (coordinate truncate n '' legalPaths) = 1 := by
  rw [legal_prefix_projection]
  simpa [marginal, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem] using
    ENNReal.add_halves 1

theorem two_path_common_law :
    ∃! law : Measure (Compatible truncate), IsProbabilityMeasure law ∧
      (∀ n, law.map (coordinate truncate n) = marginal n) ∧ law legalPaths = 1 := by
  obtain ⟨law, ⟨probability, allMarginals⟩, unique⟩ :=
    exists_unique_initial_law truncate truncate_surjective marginal marginal_consistent
  letI := probability
  refine ⟨law, ⟨probability, allMarginals, ?_⟩, fun candidate h => unique candidate ⟨h.1, h.2.1⟩⟩
  apply (closed_support_iff (project := truncate) (law := law) legalPaths_closed).2
  intro n
  rw [allMarginals n]
  exact legal_prefix_mass n

end CommonLaw

def eventuallyZero : Set (ℕ → Bool) :=
  {x | ∃ N : ℕ, ∀ i ≥ N, x i = false}

def cutoff (N i : ℕ) : Bool := decide (i ≤ N)

theorem cutoff_mem (N : ℕ) : cutoff N ∈ eventuallyZero := by
  refine ⟨N + 1, fun i hi => ?_⟩
  simp [cutoff, Nat.not_le.mpr (Nat.lt_of_succ_le hi)]

theorem prefix_in_image (N : ℕ) :
    (fun _ => true) ∈ (Iic N).restrict (π := fun _ => Bool) '' eventuallyZero := by
  refine ⟨cutoff N, cutoff_mem N, ?_⟩
  funext i
  change cutoff N i = true
  simp [cutoff, mem_Iic.mp i.property]

theorem cutoff_tendsto_all_true : Tendsto cutoff atTop (𝓝 (fun _ => true)) := by
  apply tendsto_pi_nhds.2
  intro i
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop i] with n hin
  simp [cutoff, hin]

theorem eventuallyZero_not_closed : ¬ IsClosed eventuallyZero := by
  intro closed
  obtain ⟨n, laterFalse⟩ := closed.mem_of_tendsto cutoff_tendsto_all_true
    (Eventually.of_forall cutoff_mem)
  exact Bool.noConfusion (laterFalse n le_rfl)

noncomputable def localLaw (N : ℕ) : Measure (PathPrefix Bool N) :=
  Measure.dirac (fun _ => true)

theorem local_probability (N : ℕ) : IsProbabilityMeasure (localLaw N) := by
  unfold localLaw
  infer_instance

theorem local_support (N : ℕ) :
    localLaw N ((Iic N).restrict (π := fun _ => Bool) '' eventuallyZero) = 1 :=
  Measure.dirac_apply_of_mem (prefix_in_image N)

theorem local_consistency (N : ℕ) :
    (localLaw (N + 1)).map
      (restrict₂ (π := fun _ => Bool) (Iic_subset_Iic.mpr (Nat.le_succ N))) = localLaw N := by
  rw [localLaw, Measure.map_dirac (measurable_restrict₂ _)]
  rfl

noncomputable def prefixOf (N : ℕ) (x : eventuallyZero) : PathPrefix Bool N := (Iic N).restrict x.val

theorem no_probability_on_eventually_zero :
    ¬ ∃ μ : Measure eventuallyZero, IsProbabilityMeasure μ ∧
      ∀ N, μ.map (prefixOf N) = localLaw N := by
  rintro ⟨μ, normalized, marginal⟩
  have allTrue : ∀ᵐ x ∂μ, ∀ i : ℕ, x.val i = true := by
    apply ae_all_iff.2
    intro i
    rw [ae_iff]
    let index : Iic i := ⟨i, mem_Iic.mpr le_rfl⟩
    let bad : Set (PathPrefix Bool i) := (fun row => row index) ⁻¹' {true}ᶜ
    have measurableBad : MeasurableSet bad :=
      (measurableSet_singleton true).compl.preimage (measurable_pi_apply index)
    have measurablePrefix : Measurable (prefixOf i) :=
      (measurable_restrict _).comp measurable_subtype_coe
    change μ (prefixOf i ⁻¹' bad) = 0
    rw [← Measure.map_apply measurablePrefix measurableBad, marginal i, localLaw,
      Measure.dirac_apply' _ measurableBad]
    simp [bad]
  rw [ae_iff] at allTrue
  have badIsUniv : {x : eventuallyZero | ¬ ∀ i : ℕ, x.val i = true} = Set.univ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro everyTrue
    obtain ⟨n, laterFalse⟩ := x.property
    exact Bool.noConfusion ((everyTrue n).symm.trans (laterFalse n le_rfl))
  letI := normalized
  rw [badIsUniv, measure_univ] at allTrue
  exact one_ne_zero allTrue

end VerifiedIdent.Examples.ProjectiveInitialLaw
