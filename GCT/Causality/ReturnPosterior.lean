import GCT.Causality.ReturnConditioning
import GCT.Causality.ReturnScore

namespace GCT.Causality

open GCT.Entropy

variable {High : Type u} {Low : Type v} [Fintype High] [Fintype Low]

theorem expectation_return_posterior_eq_score_div
    (channel : High → Distribution (Finset.univ : Finset Low))
    (prior : Distribution (Finset.univ : Finset High)) (reading : Low)
    (positive : 0 < (mixture prior channel).mass reading) (quantity : High → ℝ) (score : Low → ℝ)
    (rows : ∀ state, expectation (channel state) score = (channel state).mass reading * quantity state) :
    expectation (returnPosterior channel prior reading positive) quantity =
      expectation (mixture prior channel) score / (mixture prior channel).mass reading := by
  rw [return_posterior_expectation_eq_div, expectation_return_score channel prior _ score rows]

theorem return_posterior_expectation_eq_iff_score
    (channel : High → Distribution (Finset.univ : Finset Low)) (reading : Low) (quantity : High → ℝ) :
    (∀ (first second : Distribution (Finset.univ : Finset High)),
      mixture first channel = mixture second channel →
      ∀ (firstPositive : 0 < (mixture first channel).mass reading)
        (secondPositive : 0 < (mixture second channel).mass reading),
        expectation (returnPosterior channel first reading firstPositive) quantity =
          expectation (returnPosterior channel second reading secondPositive) quantity) ↔
      ∃ score : Low → ℝ, ∀ state,
        expectation (channel state) score = (channel state).mass reading * quantity state := by
  rw [← finite_return_expectation_eq_iff_score channel (fun state => (channel state).mass reading * quantity state)]
  constructor
  · intro identifies first second same
    by_cases firstPositive : 0 < (mixture first channel).mass reading
    · have secondPositive : 0 < (mixture second channel).mass reading := by
        rw [← same]
        exact firstPositive
      have equal := identifies first second same firstPositive secondPositive
      rw [return_posterior_expectation_eq_div channel first reading firstPositive quantity,
        return_posterior_expectation_eq_div channel second reading secondPositive quantity, same] at equal
      have scaled := congrArg (fun value : ℝ => value * (mixture second channel).mass reading) equal
      simpa only [div_mul_cancel₀ _ (ne_of_gt secondPositive)] using scaled
    · have firstZero : (mixture first channel).mass reading = 0 :=
        le_antisymm (le_of_not_gt firstPositive) ((mixture first channel).nonnegative reading (Finset.mem_univ reading))
      have secondZero : (mixture second channel).mass reading = 0 := by
        rw [← same]
        exact firstZero
      rw [return_weighted_expectation_eq_zero_of_mass_zero channel first reading quantity firstZero,
        return_weighted_expectation_eq_zero_of_mass_zero channel second reading quantity secondZero]
  · intro weightedIdentifies first second same firstPositive secondPositive
    rw [return_posterior_expectation_eq_div channel first reading firstPositive quantity,
      return_posterior_expectation_eq_div channel second reading secondPositive quantity,
      weightedIdentifies first second same, same]

end GCT.Causality
