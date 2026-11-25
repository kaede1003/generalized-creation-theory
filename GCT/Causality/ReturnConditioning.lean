import GCT.Entropy.Expectation

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

variable {High : Type u} {Low : Type v} [Fintype High] [Fintype Low]

/-- The high-state distribution conditioned on a positive-probability return reading. -/
noncomputable def returnPosterior (channel : High → Distribution (Finset.univ : Finset Low))
    (prior : Distribution (Finset.univ : Finset High)) (reading : Low)
    (positive : 0 < (mixture prior channel).mass reading) : Distribution (Finset.univ : Finset High) where
  mass state := prior.mass state * (channel state).mass reading / (mixture prior channel).mass reading
  nonnegative state listed := div_nonneg
    (mul_nonneg (prior.nonnegative state listed) ((channel state).nonnegative reading (Finset.mem_univ reading)))
    positive.le
  normalized := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt positive)

theorem return_posterior_expectation_eq_div (channel : High → Distribution (Finset.univ : Finset Low))
    (prior : Distribution (Finset.univ : Finset High)) (reading : Low)
    (positive : 0 < (mixture prior channel).mass reading) (quantity : High → ℝ) :
    expectation (returnPosterior channel prior reading positive) quantity =
      expectation prior (fun state => (channel state).mass reading * quantity state) / (mixture prior channel).mass reading := by
  simp only [expectation, returnPosterior, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro state _
  ac_rfl

theorem return_weighted_expectation_eq_zero_of_mass_zero
    (channel : High → Distribution (Finset.univ : Finset Low))
    (prior : Distribution (Finset.univ : Finset High)) (reading : Low) (quantity : High → ℝ)
    (zero : (mixture prior channel).mass reading = 0) :
    expectation prior (fun state => (channel state).mass reading * quantity state) = 0 := by
  change (∑ state : High, prior.mass state * (channel state).mass reading) = 0 at zero
  unfold expectation
  apply Finset.sum_eq_zero
  intro state listed
  have each := (Finset.sum_eq_zero_iff_of_nonneg
    (fun high included => mul_nonneg (prior.nonnegative high included)
      ((channel high).nonnegative reading (Finset.mem_univ reading)))).mp zero state listed
  rw [← mul_assoc, each, zero_mul]

end GCT.Causality
