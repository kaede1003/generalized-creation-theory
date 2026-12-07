import VerifiedIdent.Branching.ObservationBayesRisk
import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Outcome : Type u} {Reading : Type v} {outcomes : Finset Outcome} [DecidableEq Reading]

/-- The total positive difference of the two masses within one observation fiber. -/
noncomputable def fiberLikelihoodExcess (first second : Distribution outcomes)
    (observe : Outcome → Reading) (reading : Reading) : ℝ :=
  ∑ outcome ∈ outcomes.filter (fun outcome => observe outcome = reading), max (first.mass outcome - second.mass outcome) 0

private theorem reading_probability_eq_fiber_overlap_add_excess (first second : Distribution outcomes)
    (observe : Outcome → Reading) (reading : Reading) :
    readingProbability first observe reading =
      (∑ outcome ∈ outcomes.filter (fun outcome => observe outcome = reading), min (first.mass outcome) (second.mass outcome)) +
        fiberLikelihoodExcess first second observe reading := by
  unfold readingProbability fiberLikelihoodExcess
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro outcome _
  rcases le_total (first.mass outcome) (second.mass outcome) with ordered | ordered
  · rw [min_eq_left ordered, max_eq_right (sub_nonpos.mpr ordered), add_zero]
  · rw [min_eq_right ordered, max_eq_left (sub_nonneg.mpr ordered), add_sub_cancel]

/-- The loss in total variation is the sum of opposing mass that cancels within each fiber. -/
theorem total_variation_sub_pushforward_eq_fiber_excess (first second : Distribution outcomes)
    (observe : Outcome → Reading) (readings : Finset Reading) (covers : ∀ outcome ∈ outcomes, observe outcome ∈ readings) :
    totalVariation first second -
      totalVariation (pushforwardDistribution first observe readings covers)
        (pushforwardDistribution second observe readings covers) =
      ∑ reading ∈ readings, min (fiberLikelihoodExcess first second observe reading)
        (fiberLikelihoodExcess second first observe reading) := by
  have coarseOverlap (reading : Reading) :
      min ((pushforwardDistribution first observe readings covers).mass reading)
          ((pushforwardDistribution second observe readings covers).mass reading) =
        (∑ outcome ∈ outcomes.filter (fun outcome => observe outcome = reading), min (first.mass outcome) (second.mass outcome)) +
          min (fiberLikelihoodExcess first second observe reading) (fiberLikelihoodExcess second first observe reading) := by
    change min (readingProbability first observe reading) (readingProbability second observe reading) = _
    have secondParts := reading_probability_eq_fiber_overlap_add_excess second first observe reading
    simp_rw [min_comm (second.mass _) (first.mass _)] at secondParts
    rw [reading_probability_eq_fiber_overlap_add_excess first second, secondParts, min_add_add_left]
  simp_rw [total_variation_eq_one_sub_sum_min_mass, coarseOverlap]
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to covers]
  ring

/-- The increase in optimal equal-prior error is half of the total mass cancelled by coarsening. -/
theorem optimal_likelihood_decision_error_pushforward_sub_eq_fiber_excess (first second : Distribution outcomes)
    (observe : Outcome → Reading) (readings : Finset Reading) (covers : ∀ outcome ∈ outcomes, observe outcome ∈ readings) :
    averageDecisionError (pushforwardDistribution first observe readings covers)
        (pushforwardDistribution second observe readings covers)
        (likelihoodDecision (pushforwardDistribution first observe readings covers)
          (pushforwardDistribution second observe readings covers)) -
      averageDecisionError first second (likelihoodDecision first second) =
      (∑ reading ∈ readings, min (fiberLikelihoodExcess first second observe reading)
        (fiberLikelihoodExcess second first observe reading)) / 2 := by
  simp_rw [optimal_likelihood_decision_error_eq]
  rw [← total_variation_sub_pushforward_eq_fiber_excess first second observe readings covers]
  ring

end VerifiedIdent.Branching
