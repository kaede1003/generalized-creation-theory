import VerifiedIdent.Entropy.Categorical

namespace VerifiedIdent.Entropy.ConditionalBrier

open scoped BigOperators

/-- A finite normalized joint law of a context, a signal, and a binary outcome. -/
abbrev JointLaw (C Z : Type*) [Fintype C] [Fintype Z] :=
  Distribution (Finset.univ : Finset (C × Z × Bool))

variable {C Z : Type*} [Fintype C] [Fintype Z]

noncomputable def positiveMass (law : JointLaw C Z) (c : C) (z : Z) : ℝ :=
  law.mass (c, z, true)

noncomputable def cellMass (law : JointLaw C Z) (c : C) (z : Z) : ℝ :=
  law.mass (c, z, false) + positiveMass law c z

noncomputable def contextMass (law : JointLaw C Z) (c : C) : ℝ :=
  ∑ z, cellMass law c z

noncomputable def contextPositiveMass (law : JointLaw C Z) (c : C) : ℝ :=
  ∑ z, positiveMass law c z

/-- The conditional probability of a true outcome, with value zero on null cells. -/
noncomputable def finePosterior (law : JointLaw C Z) (c : C) (z : Z) : ℝ :=
  positiveMass law c z / cellMass law c z

/-- The conditional probability of a true outcome, with value zero on null contexts. -/
noncomputable def coarsePosterior (law : JointLaw C Z) (c : C) : ℝ :=
  contextPositiveMass law c / contextMass law c

/-- The expected squared error for scores of the event that the binary outcome is true. -/
noncomputable def expectedLoss (law : JointLaw C Z) (score : C → Z → ℝ) : ℝ :=
  ∑ c, ∑ z, (law.mass (c, z, false) * (score c z) ^ 2 +
    positiveMass law c z * (score c z - 1) ^ 2)

noncomputable def fineRisk (law : JointLaw C Z) : ℝ :=
  expectedLoss law (finePosterior law)

noncomputable def coarseRisk (law : JointLaw C Z) : ℝ :=
  expectedLoss law fun c _ => coarsePosterior law c

variable (law : JointLaw C Z)

theorem positiveMass_nonneg (c : C) (z : Z) : 0 ≤ positiveMass law c z :=
  law.nonnegative _ (Finset.mem_univ _)

theorem positiveMass_le_cellMass (c : C) (z : Z) : positiveMass law c z ≤ cellMass law c z := by
  unfold cellMass
  exact le_add_of_nonneg_left (law.nonnegative _ (Finset.mem_univ _))

theorem cellMass_nonneg (c : C) (z : Z) : 0 ≤ cellMass law c z :=
  (positiveMass_nonneg law c z).trans (positiveMass_le_cellMass law c z)

theorem contextPositiveMass_nonneg (c : C) : 0 ≤ contextPositiveMass law c :=
  Finset.sum_nonneg fun z _ => positiveMass_nonneg law c z

theorem contextPositiveMass_le_contextMass (c : C) :
    contextPositiveMass law c ≤ contextMass law c :=
  Finset.sum_le_sum fun z _ => positiveMass_le_cellMass law c z

theorem cellMass_le_contextMass (c : C) (z : Z) : cellMass law c z ≤ contextMass law c :=
  Finset.single_le_sum (fun z _ => cellMass_nonneg law c z) (Finset.mem_univ z)

private theorem fraction_bounds {positive mass : ℝ} (nonnegative : 0 ≤ positive)
    (le_mass : positive ≤ mass) : 0 ≤ positive / mass ∧ positive / mass ≤ 1 := by
  have mass_nonnegative := nonnegative.trans le_mass
  refine ⟨div_nonneg nonnegative mass_nonnegative, ?_⟩
  rcases mass_nonnegative.eq_or_lt with zero | active
  · simp [← zero]
  · exact (div_le_one active).2 le_mass

theorem finePosterior_bounds (c : C) (z : Z) :
    0 ≤ finePosterior law c z ∧ finePosterior law c z ≤ 1 :=
  fraction_bounds (positiveMass_nonneg law c z) (positiveMass_le_cellMass law c z)

theorem coarsePosterior_bounds (c : C) :
    0 ≤ coarsePosterior law c ∧ coarsePosterior law c ≤ 1 :=
  fraction_bounds (contextPositiveMass_nonneg law c) (contextPositiveMass_le_contextMass law c)

/-- Binary Brier loss for a cell with given total mass and true-outcome mass. -/
private noncomputable def binaryLoss (mass positive score : ℝ) : ℝ :=
  (mass - positive) * score ^ 2 + positive * (score - 1) ^ 2

private theorem binaryLoss_sub (mass positive score : ℝ)
    (nonnegative : 0 ≤ positive) (le_mass : positive ≤ mass) :
    binaryLoss mass positive score - binaryLoss mass positive (positive / mass) =
      mass * (score - positive / mass) ^ 2 := by
  have weighted : mass * (positive / mass) = positive := by
    by_cases zero : mass = 0
    · have positive_zero : positive = 0 := le_antisymm (zero ▸ le_mass) nonnegative
      simp [positive_zero]
    · rw [mul_comm, div_mul_cancel₀ _ zero]
  unfold binaryLoss
  linear_combination 2 * (score - positive / mass) * weighted

private theorem expectedLoss_eq_sum (score : C → Z → ℝ) :
    expectedLoss law score = ∑ c, ∑ z, binaryLoss (cellMass law c z) (positiveMass law c z)
      (score c z) := by
  simp [expectedLoss, binaryLoss, cellMass]

private theorem binaryLoss_sum (c : C) (score : ℝ) :
    (∑ z, binaryLoss (cellMass law c z) (positiveMass law c z) score) =
      binaryLoss (contextMass law c) (contextPositiveMass law c) score := by
  simp only [binaryLoss, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    contextMass, contextPositiveMass]

private theorem expectedLoss_coarse_eq_sum (score : C → ℝ) :
    expectedLoss law (fun c _ => score c) =
      ∑ c, binaryLoss (contextMass law c) (contextPositiveMass law c) (score c) := by
  rw [expectedLoss_eq_sum]
  exact Finset.sum_congr rfl fun c _ => binaryLoss_sum law c (score c)

/-- The excess risk of any fine score over its conditional posterior. -/
theorem expectedLoss_sub_fineRisk (score : C → Z → ℝ) :
    expectedLoss law score - fineRisk law =
      ∑ c, ∑ z, cellMass law c z * (score c z - finePosterior law c z) ^ 2 := by
  simp only [fineRisk, expectedLoss_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => ?_
  exact binaryLoss_sub _ _ _ (positiveMass_nonneg law c z) (positiveMass_le_cellMass law c z)

/-- The excess risk of any coarse score over its conditional posterior. -/
theorem expectedLoss_sub_coarseRisk (score : C → ℝ) :
    expectedLoss law (fun c _ => score c) - coarseRisk law =
      ∑ c, contextMass law c * (score c - coarsePosterior law c) ^ 2 := by
  simp only [coarseRisk, expectedLoss_coarse_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact binaryLoss_sub _ _ _ (contextPositiveMass_nonneg law c)
    (contextPositiveMass_le_contextMass law c)

theorem fineRisk_optimal (score : C → Z → ℝ) : fineRisk law ≤ expectedLoss law score := by
  apply sub_nonneg.mp
  rw [expectedLoss_sub_fineRisk]
  exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (cellMass_nonneg law c z) (sq_nonneg _)

theorem coarseRisk_optimal (score : C → ℝ) :
    coarseRisk law ≤ expectedLoss law (fun c _ => score c) := by
  apply sub_nonneg.mp
  rw [expectedLoss_sub_coarseRisk]
  exact Finset.sum_nonneg fun c _ => mul_nonneg
    ((contextPositiveMass_nonneg law c).trans (contextPositiveMass_le_contextMass law c))
    (sq_nonneg _)

/-- The Brier gain is the weighted squared change in the posterior. -/
theorem gain_eq_sum :
    coarseRisk law - fineRisk law =
      ∑ c, ∑ z, cellMass law c z * (finePosterior law c z - coarsePosterior law c) ^ 2 := by
  rw [coarseRisk, expectedLoss_sub_fineRisk]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => by
    ring

/-- Zero gain means that the posterior agrees on every cell of positive mass. -/
theorem gain_eq_zero_iff :
    coarseRisk law - fineRisk law = 0 ↔
      ∀ c z, 0 < cellMass law c z → finePosterior law c z = coarsePosterior law c := by
  rw [gain_eq_sum]
  have nonnegative (c : C) (z : Z) :
      0 ≤ cellMass law c z * (finePosterior law c z - coarsePosterior law c) ^ 2 :=
    mul_nonneg (cellMass_nonneg law c z) (sq_nonneg _)
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
    Finset.sum_nonneg fun z _ => nonnegative c z),
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ => nonnegative _ z),
    Finset.mem_univ, true_implies]
  constructor
  · intro zero c z active
    simpa [active.ne', sq_eq_zero_iff, sub_eq_zero] using zero c z
  · intro same c z
    rcases (cellMass_nonneg law c z).eq_or_lt with zero | active
    · simp [← zero]
    · simp [same c z active]

theorem gain_eq_zero_of_deterministic (encode : C → Z)
    (outside : ∀ c z, z ≠ encode c → cellMass law c z = 0) :
    coarseRisk law - fineRisk law = 0 := by
  classical
  apply (gain_eq_zero_iff law).2
  intro c z active
  have encoded : z = encode c := by
    by_contra differs
    exact active.ne' (outside c z differs)
  subst z
  have context_eq : contextMass law c = cellMass law c (encode c) := by
    unfold contextMass
    exact Finset.sum_eq_single_of_mem (encode c) (Finset.mem_univ _) fun z _ differs =>
      outside c z differs
  have positive_eq : contextPositiveMass law c = positiveMass law c (encode c) := by
    unfold contextPositiveMass
    apply Finset.sum_eq_single_of_mem (encode c) (Finset.mem_univ _)
    intro z _ differs
    exact le_antisymm (outside c z differs ▸ positiveMass_le_cellMass law c z)
      (positiveMass_nonneg law c z)
  rw [finePosterior, coarsePosterior, context_eq, positive_eq]

section Recoding

variable {R : Type*} [Fintype R]

private noncomputable def recodeSum (encode : R → Z) (z : Z) (weight : R → ℝ) : ℝ := by
  classical
  exact ∑ r ∈ Finset.univ with encode r = z, weight r

private theorem sum_recodeSum (encode : R → Z) (weight : R → ℝ) :
    (∑ z, recodeSum encode z weight) = ∑ r, weight r := by
  classical
  unfold recodeSum
  exact Finset.sum_fiberwise_of_maps_to (fun r _ => Finset.mem_univ (encode r)) weight

/-- Push the joint law forward along the context-dependent signal map, preserving the outcome. -/
noncomputable def recodeLaw (source : JointLaw C R) (encode : C → R → Z) : JointLaw C Z where
  mass triple := recodeSum (encode triple.1) triple.2.1
    fun r => source.mass (triple.1, r, triple.2.2)
  nonnegative triple _ :=
    Finset.sum_nonneg fun r _ => source.nonnegative (triple.1, r, triple.2.2) (Finset.mem_univ _)
  normalized := by
    simp only [Fintype.sum_prod_type]
    calc
      (∑ c, ∑ z, ∑ y : Bool, recodeSum (encode c) z (fun r => source.mass (c, r, y))) =
          ∑ c, ∑ y : Bool, ∑ z, recodeSum (encode c) z (fun r => source.mass (c, r, y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c, ∑ y : Bool, ∑ r, source.mass (c, r, y) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ =>
          sum_recodeSum (encode c) _
      _ = ∑ c, ∑ r, ∑ y : Bool, source.mass (c, r, y) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = 1 := by simpa only [Fintype.sum_prod_type] using source.normalized

private theorem cellMass_recodeLaw (source : JointLaw C R) (encode : C → R → Z) (c : C) (z : Z) :
    cellMass (recodeLaw source encode) c z = recodeSum (encode c) z (cellMass source c) := by
  simp [cellMass, positiveMass, recodeLaw, recodeSum, Finset.sum_add_distrib]

@[simp] theorem contextMass_recodeLaw (source : JointLaw C R) (encode : C → R → Z) (c : C) :
    contextMass (recodeLaw source encode) c = contextMass source c := by
  simp only [contextMass, cellMass_recodeLaw, sum_recodeSum]

@[simp] theorem contextPositiveMass_recodeLaw (source : JointLaw C R) (encode : C → R → Z) (c : C) :
    contextPositiveMass (recodeLaw source encode) c = contextPositiveMass source c :=
  sum_recodeSum (encode c) (positiveMass source c)

/-- Recoding a conditionally independent input cannot improve prediction over the context alone. -/
theorem gain_eq_zero_of_conditional_independence (source : JointLaw C R) (encode : C → R → Z)
    (independent : ∀ c r, positiveMass source c r * contextMass source c =
      contextPositiveMass source c * cellMass source c r) :
    coarseRisk (recodeLaw source encode) - fineRisk (recodeLaw source encode) = 0 := by
  apply (gain_eq_zero_iff _).2
  intro c z active
  have context_active := active.trans_le (cellMass_le_contextMass (recodeLaw source encode) c z)
  rw [finePosterior, coarsePosterior, div_eq_div_iff active.ne' context_active.ne',
    contextMass_recodeLaw, contextPositiveMass_recodeLaw, cellMass_recodeLaw]
  change recodeSum (encode c) z (positiveMass source c) * contextMass source c =
    contextPositiveMass source c * recodeSum (encode c) z (cellMass source c)
  rw [recodeSum, recodeSum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => independent c r

end Recoding

end VerifiedIdent.Entropy.ConditionalBrier
