import GCT.Branching.ObservationBayesRiskCoarsening
import GCT.Causality.BinaryWordCalibrationRow
import Examples.ObservationBayesRiskBoundary

namespace GCT.Examples.ObservationBayesRiskCoarsening

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ObservationBayesRiskBoundary (lowerLaw higherLaw midpoint_rule_can_be_suboptimal)
open scoped BigOperators

noncomputable def tiedHigher : Distribution (Finset.univ : Finset (Fin 3)) where
  mass outcome := if outcome.val = 0 then 0 else 1 / 2
  nonnegative _ _ := by split <;> norm_num
  normalized := by
    rw [Fin.sum_univ_three]
    change (0 : ℝ) + 1 / 2 + 1 / 2 = 1
    norm_num

def signReadout (outcome : Fin 3) : Bool := decide (outcome.val = 2)

private theorem same_sign_in_fiber :
    NoOppositeLikelihoodInFiber lowerLaw tiedHigher signReadout := by
  intro first _ second _ same firstFavorsSecond secondFavorsFirst
  have firstIsTwo : first.val = 2 := by
    by_contra different
    have below : first.val < 2 := by omega
    have nonStrict : tiedHigher.mass first ≤ lowerLaw.mass first := by
      simp only [tiedHigher, lowerLaw, if_pos below]
      split <;> norm_num
    exact (not_lt_of_ge nonStrict) firstFavorsSecond
  have firstReadsTrue : signReadout first = true := by simp [signReadout, firstIsTwo]
  have secondIsTwo : second.val = 2 := decide_eq_true_eq.mp (same.symm.trans firstReadsTrue)
  have secondIndex : second = 2 := Fin.ext secondIsTwo
  rw [secondIndex] at secondFavorsFirst
  change (1 / 2 : ℝ) < 0 at secondFavorsFirst
  norm_num at secondFavorsFirst

private theorem tied_fine_error :
    averageDecisionError lowerLaw tiedHigher (likelihoodDecision lowerLaw tiedHigher) = 1 / 4 := by
  rw [optimal_likelihood_decision_error_eq, total_variation_eq_one_sub_sum_min_mass, Fin.sum_univ_three]
  change (1 - (1 - (min (1 / 2 : ℝ) 0 + min (1 / 2) (1 / 2) + min 0 (1 / 2)))) / 2 = 1 / 4
  norm_num [min_eq_left, min_eq_right]

theorem sign_preserving_noninjective_coarsening :
    ¬ Function.Injective signReadout ∧ lowerLaw.mass 1 = tiedHigher.mass 1 ∧
      averageDecisionError lowerLaw tiedHigher (likelihoodDecision lowerLaw tiedHigher) = 1 / 4 ∧
      averageDecisionError (observedLaw lowerLaw signReadout) (observedLaw tiedHigher signReadout)
        (likelihoodDecision (observedLaw lowerLaw signReadout) (observedLaw tiedHigher signReadout)) = 1 / 4 := by
  refine ⟨?_, rfl, tied_fine_error, ?_⟩
  · intro injective
    exact (by decide : (0 : Fin 3) ≠ 1) (injective rfl)
  · exact ((optimal_likelihood_decision_error_pushforward_eq_iff_no_opposite_likelihood lowerLaw tiedHigher
      signReadout Finset.univ (fun _ _ => Finset.mem_univ _)).mpr same_sign_in_fiber).trans tied_fine_error

theorem chosen_tie_rule_need_not_factor :
    ¬ ∃ decision : Bool → Distribution (Finset.univ : Finset Bool),
      ∀ outcome, decision (signReadout outcome) = likelihoodDecision lowerLaw tiedHigher outcome := by
  rintro ⟨decision, factors⟩
  have distinct : ¬ lowerLaw.mass 0 ≤ tiedHigher.mass 0 := by
    change ¬ (1 / 2 : ℝ) ≤ 0
    norm_num
  have tied : lowerLaw.mass 1 ≤ tiedHigher.mass 1 := le_rfl
  have same : likelihoodDecision lowerLaw tiedHigher 0 = likelihoodDecision lowerLaw tiedHigher 1 :=
    (factors 0).symm.trans (factors 1)
  have impossible := congrArg (fun law : Distribution (Finset.univ : Finset Bool) => law.mass true) same
  simp [likelihoodDecision, distinct, tied] at impossible

def mixedReadout (outcome : Fin 3) : Bool := decide (outcome.val ≠ 0)

private theorem mixed_lower_true : (observedLaw lowerLaw mixedReadout).mass true = 1 / 2 := by
  change readingProbability lowerLaw mixedReadout true = 1 / 2
  rw [readingProbability, Finset.sum_filter, Fin.sum_univ_three]
  change (0 : ℝ) + 1 / 2 + 0 = 1 / 2
  norm_num

private theorem mixed_higher_true : (observedLaw higherLaw mixedReadout).mass true = 1 := by
  change readingProbability higherLaw mixedReadout true = 1
  rw [readingProbability, Finset.sum_filter, Fin.sum_univ_three]
  change (0 : ℝ) + 1 / 4 + 3 / 4 = 1
  norm_num

theorem mixed_likelihood_fiber_raises_optimal_error :
    ¬ NoOppositeLikelihoodInFiber lowerLaw higherLaw mixedReadout ∧
      averageDecisionError lowerLaw higherLaw (likelihoodDecision lowerLaw higherLaw) = 1 / 8 ∧
      averageDecisionError (observedLaw lowerLaw mixedReadout) (observedLaw higherLaw mixedReadout)
        (likelihoodDecision (observedLaw lowerLaw mixedReadout) (observedLaw higherLaw mixedReadout)) = 1 / 4 := by
  refine ⟨?_, midpoint_rule_can_be_suboptimal.1, ?_⟩
  · intro noOpposite
    refine noOpposite 2 (Finset.mem_univ 2) 1 (Finset.mem_univ 1) rfl ?_ ?_
    · change (0 : ℝ) < 3 / 4
      norm_num
    · change (1 / 4 : ℝ) < 1 / 2
      norm_num
  · rw [optimal_likelihood_decision_error_eq, binary_law_total_variation_eq_abs_true_mass_sub,
      mixed_lower_true, mixed_higher_true, abs_of_nonpos (by norm_num : (1 / 2 : ℝ) - 1 ≤ 0)]
    norm_num

end GCT.Examples.ObservationBayesRiskCoarsening
