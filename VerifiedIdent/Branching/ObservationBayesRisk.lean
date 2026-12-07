import VerifiedIdent.Causality.ProbabilisticFeedback
import VerifiedIdent.Entropy.TotalVariationOverlap

namespace VerifiedIdent.Branching

open VerifiedIdent.Causality (pointDistribution)
open VerifiedIdent.Entropy
open scoped BigOperators

variable {Outcome : Type u} {outcomes : Finset Outcome}

/-- Equal-prior error for a shared decision rule, with `true` selecting the second law. -/
noncomputable def averageDecisionError (first second : Distribution outcomes)
    (decision : Outcome → Distribution (Finset.univ : Finset Bool)) : ℝ :=
  ((mixture first decision).mass true + (mixture second decision).mass false) / 2

theorem average_decision_error_eq_sum (first second : Distribution outcomes)
    (decision : Outcome → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError first second decision =
      (∑ outcome ∈ outcomes, (first.mass outcome * (decision outcome).mass true +
        second.mass outcome * (decision outcome).mass false)) / 2 := by
  rw [averageDecisionError, Finset.sum_add_distrib]
  rfl

private theorem max_sub_mul_eq_zero_iff (first second factor : ℝ) :
    max (first - second) 0 * factor = 0 ↔ second < first → factor = 0 := by
  by_cases strict : second < first
  · rw [max_eq_left (sub_nonneg.mpr strict.le), mul_eq_zero, or_iff_right (sub_ne_zero.mpr strict.ne')]
    simp [strict]
  · simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt strict)), strict]

private theorem decision_error_component (first second : ℝ)
    (decision : Distribution (Finset.univ : Finset Bool)) :
    let cost := first * decision.mass true + second * decision.mass false
    min first second ≤ cost ∧ (min first second = cost ↔
      (first < second → decision.mass false = 0) ∧ (second < first → decision.mass true = 0)) := by
  dsimp only
  let trueExcess := max (first - second) 0 * decision.mass true
  let falseExcess := max (second - first) 0 * decision.mass false
  have trueNonnegative : 0 ≤ trueExcess :=
    mul_nonneg (le_max_right _ _) (decision.nonnegative true (Finset.mem_univ true))
  have falseNonnegative : 0 ≤ falseExcess :=
    mul_nonneg (le_max_right _ _) (decision.nonnegative false (Finset.mem_univ false))
  have normalized : decision.mass true + decision.mass false = 1 := by
    simpa only [Fintype.sum_bool] using decision.normalized
  have expansion : first * decision.mass true + second * decision.mass false =
      min first second + trueExcess + falseExcess := by
    dsimp only [trueExcess, falseExcess]
    rcases le_total first second with ordered | ordered
    · rw [min_eq_left ordered, max_eq_right (sub_nonpos.mpr ordered),
        max_eq_left (sub_nonneg.mpr ordered), zero_mul, add_zero]
      linear_combination first * normalized
    · rw [min_eq_right ordered, max_eq_left (sub_nonneg.mpr ordered),
        max_eq_right (sub_nonpos.mpr ordered), zero_mul, add_zero]
      linear_combination second * normalized
  rw [expansion]
  refine ⟨(le_add_of_nonneg_right trueNonnegative).trans (le_add_of_nonneg_right falseNonnegative), ?_⟩
  have zero : min first second = min first second + trueExcess + falseExcess ↔ trueExcess + falseExcess = 0 := by
    constructor <;> intro equal <;> linarith only [equal]
  rw [zero, add_eq_zero_iff_of_nonneg trueNonnegative falseNonnegative]
  simp only [trueExcess, falseExcess, max_sub_mul_eq_zero_iff, and_comm]

/-- Every randomized rule pays at least half the overlap mass. -/
theorem average_decision_error_ge_total_variation (first second : Distribution outcomes)
    (decision : Outcome → Distribution (Finset.univ : Finset Bool)) :
    (1 - totalVariation first second) / 2 ≤ averageDecisionError first second decision := by
  rw [average_decision_error_eq_sum, total_variation_eq_one_sub_sum_min_mass, sub_sub_cancel]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun outcome _ => (decision_error_component (first.mass outcome) (second.mass outcome)
      (decision outcome)).1) (by norm_num)

/-- Equality holds precisely when each strict likelihood comparison is respected. -/
theorem average_decision_error_eq_optimal_iff (first second : Distribution outcomes)
    (decision : Outcome → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError first second decision = (1 - totalVariation first second) / 2 ↔
      ∀ outcome ∈ outcomes,
        (first.mass outcome < second.mass outcome → (decision outcome).mass false = 0) ∧
        (second.mass outcome < first.mass outcome → (decision outcome).mass true = 0) := by
  rw [average_decision_error_eq_sum, total_variation_eq_one_sub_sum_min_mass, sub_sub_cancel,
    div_left_inj' (by norm_num : (2 : ℝ) ≠ 0), eq_comm,
    Finset.sum_eq_sum_iff_of_le (fun outcome _ =>
      (decision_error_component (first.mass outcome) (second.mass outcome) (decision outcome)).1)]
  exact ⟨fun equal outcome included => (decision_error_component _ _ _).2.mp (equal outcome included),
    fun respects outcome included => (decision_error_component _ _ _).2.mpr (respects outcome included)⟩

/-- Compare the masses of the complete record and choose the second candidate at ties. -/
noncomputable def likelihoodDecision (first second : Distribution outcomes) (outcome : Outcome) :
    Distribution (Finset.univ : Finset Bool) :=
  pointDistribution (if first.mass outcome ≤ second.mass outcome then true else false)

theorem optimal_likelihood_decision_error_eq (first second : Distribution outcomes) :
    averageDecisionError first second (likelihoodDecision first second) = (1 - totalVariation first second) / 2 := by
  apply (average_decision_error_eq_optimal_iff first second _).mpr
  intro outcome _
  constructor
  · intro strict
    simp [likelihoodDecision, strict.le]
  · intro strict
    simp [likelihoodDecision, not_le.mpr strict]

theorem average_decision_error_same_law (law : Distribution outcomes)
    (decision : Outcome → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError law law decision = 1 / 2 := by
  have normalized : (mixture law decision).mass true + (mixture law decision).mass false = 1 := by
    simpa only [Fintype.sum_bool] using (mixture law decision).normalized
  rw [averageDecisionError, normalized]

/-- Zero optimal error is possible exactly when the two laws have disjoint positive supports. -/
theorem optimal_likelihood_decision_error_eq_zero_iff (first second : Distribution outcomes) :
    averageDecisionError first second (likelihoodDecision first second) = 0 ↔
      ∀ outcome ∈ outcomes, first.mass outcome = 0 ∨ second.mass outcome = 0 := by
  rw [optimal_likelihood_decision_error_eq, total_variation_eq_one_sub_sum_min_mass, sub_sub_cancel,
    div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun outcome included =>
      le_min (first.nonnegative outcome included) (second.nonnegative outcome included))]
  constructor
  · intro zero outcome included
    rcases le_total (first.mass outcome) (second.mass outcome) with ordered | ordered
    · exact Or.inl (min_eq_left ordered ▸ zero outcome included)
    · exact Or.inr (min_eq_right ordered ▸ zero outcome included)
  · intro disjoint outcome included
    rcases disjoint outcome included with firstZero | secondZero
    · rw [firstZero, min_eq_left (second.nonnegative outcome included)]
    · rw [secondZero, min_eq_right (first.nonnegative outcome included)]

end VerifiedIdent.Branching
