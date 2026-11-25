import Examples.ReturnExpectationBoundary
import GCT.Causality.ReturnPosterior

namespace GCT.Examples.ReturnPosteriorBoundary

open GCT.Causality GCT.Entropy
open GCT.Examples.ReturnExpectation (mergedChannel)
open GCT.Examples.ReturnExpectationBoundary (firstIndicator point_priors_same_return)

private abbrev Prior := Distribution (Finset.univ : Finset (Fin 3))

private theorem expectation_at_point (point : Fin 3) (quantity : Fin 3 → ℝ) :
    expectation (pointDistribution point) quantity = quantity point := by
  unfold expectation
  rw [Finset.sum_eq_single_of_mem point (Finset.mem_univ point)]
  · simp
  · intro state _ different
    simp [point_distribution_mass_of_ne point state different]

theorem point_return_true_masses :
    (mixture (pointDistribution (0 : Fin 3)) mergedChannel).mass true = 1 / 4 ∧
    (mixture (pointDistribution (1 : Fin 3)) mergedChannel).mass true = 1 / 4 := by
  have first : (mixture (pointDistribution (0 : Fin 3)) mergedChannel).mass true = 1 / 4 :=
    expectation_at_point 0 (fun state => (mergedChannel state).mass true)
  exact ⟨first, by rw [← point_priors_same_return, first]⟩

theorem first_return_true_positive :
    0 < (mixture (pointDistribution (0 : Fin 3)) mergedChannel).mass true := by
  rw [point_return_true_masses.1]
  norm_num

theorem second_return_true_positive :
    0 < (mixture (pointDistribution (1 : Fin 3)) mergedChannel).mass true := by
  rw [point_return_true_masses.2]
  norm_num

theorem first_indicator_posterior_expectations :
    expectation (returnPosterior mergedChannel (pointDistribution (0 : Fin 3)) true first_return_true_positive)
      firstIndicator = 1 ∧
    expectation (returnPosterior mergedChannel (pointDistribution (1 : Fin 3)) true second_return_true_positive)
      firstIndicator = 0 := by
  simp only [return_posterior_expectation_eq_div, expectation_at_point, point_return_true_masses.1,
    point_return_true_masses.2]
  have firstNotTail : (0 : Fin 3) ≠ 2 := by decide
  norm_num [mergedChannel, binaryDistribution, firstIndicator, Fin.coe_ofNat_eq_mod, firstNotTail]

theorem first_state_posterior_masses :
    (returnPosterior mergedChannel (pointDistribution (0 : Fin 3)) true first_return_true_positive).mass 0 = 1 ∧
    (returnPosterior mergedChannel (pointDistribution (1 : Fin 3)) true second_return_true_positive).mass 0 = 0 := by
  have indicator_eq_first_mass (prior : Prior) : expectation prior firstIndicator = prior.mass 0 := by
    have atZero (state : Fin 3) : state.val = 0 ↔ state = 0 :=
      ⟨fun equal => Fin.ext equal, fun equal => congrArg Fin.val equal⟩
    simp [expectation, firstIndicator, atZero, mul_ite]
  simpa only [indicator_eq_first_mass] using first_indicator_posterior_expectations

theorem first_indicator_not_identified_after_true :
    ¬ (∀ first second : Prior, mixture first mergedChannel = mixture second mergedChannel →
      ∀ (firstPositive : 0 < (mixture first mergedChannel).mass true)
        (secondPositive : 0 < (mixture second mergedChannel).mass true),
      expectation (returnPosterior mergedChannel first true firstPositive) firstIndicator =
        expectation (returnPosterior mergedChannel second true secondPositive) firstIndicator) := by
  intro agrees
  have same := agrees (pointDistribution (0 : Fin 3)) (pointDistribution (1 : Fin 3))
    point_priors_same_return first_return_true_positive second_return_true_positive
  rw [first_indicator_posterior_expectations.1, first_indicator_posterior_expectations.2] at same
  norm_num at same

theorem no_likelihood_weighted_first_indicator_score :
    ¬ ∃ score : Bool → ℝ, ∀ state, expectation (mergedChannel state) score =
      (mergedChannel state).mass true * firstIndicator state := by
  intro score
  exact first_indicator_not_identified_after_true
    ((return_posterior_expectation_eq_iff_score mergedChannel true firstIndicator).mpr score)

end GCT.Examples.ReturnPosteriorBoundary
