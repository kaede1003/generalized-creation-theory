import GCT.Branching.ObservationBayesRiskChannel
import GCT.Causality.BinaryWordCalibrationRow
import Examples.ObservationBayesRiskBoundary

namespace GCT.Examples.ObservationBayesRiskChannelBoundary

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ObservationBayesRiskBoundary (disjoint_point_likelihood_error_zero)

private theorem mixture_at_bit (channel : Bool → BinaryLaw) (state : Bool) :
    mixture (pointDistribution state) channel = channel state := by
  apply distribution_eq_of_mass
  funext output
  cases state <;> simp [mixture, Fintype.sum_bool]

noncomputable def symmetricFlip (epsilon : ℝ) (positive : 0 < epsilon)
    (atMostHalf : epsilon ≤ 1 / 2) (input : Bool) : BinaryLaw :=
  if input then binaryDistribution (1 - epsilon) (by linarith) (by linarith)
  else binaryDistribution epsilon positive.le (by linarith)

theorem symmetric_flip_exact_error_and_opposite_paths (epsilon : ℝ) (positive : 0 < epsilon)
    (atMostHalf : epsilon ≤ 1 / 2) :
    let first := pointDistribution false
    let second := pointDistribution true
    let channel := symmetricFlip epsilon positive atMostHalf
    let observedFirst := mixture first channel
    let observedSecond := mixture second channel
    averageDecisionError first second (likelihoodDecision first second) = 0 ∧
      averageDecisionError observedFirst observedSecond (likelihoodDecision observedFirst observedSecond) = epsilon ∧
      ¬ NoOppositeLikelihoodInChannel first second channel := by
  dsimp only
  refine ⟨disjoint_point_likelihood_error_zero, ?_, ?_⟩
  · rw [mixture_at_bit _ false, mixture_at_bit _ true, optimal_likelihood_decision_error_eq,
      binary_law_total_variation_eq_abs_true_mass_sub]
    change (1 - |epsilon - (1 - epsilon)|) / 2 = epsilon
    rw [abs_of_nonpos (by linarith : epsilon - (1 - epsilon) ≤ 0)]
    ring
  · intro noOpposite
    refine noOpposite true (Finset.mem_univ true) true (Finset.mem_univ true) false (Finset.mem_univ false)
      (by simp) (by simp) ?_ ?_
    · change 0 < 1 - epsilon
      linarith
    · exact positive

noncomputable def constantReadout (output _input : Bool) : BinaryLaw := pointDistribution output

theorem different_channels_can_reduce_optimal_error :
    let law := pointDistribution false
    let observedFirst := mixture law (constantReadout false)
    let observedSecond := mixture law (constantReadout true)
    averageDecisionError law law (likelihoodDecision law law) = 1 / 2 ∧
      averageDecisionError observedFirst observedSecond (likelihoodDecision observedFirst observedSecond) = 0 := by
  dsimp only
  refine ⟨average_decision_error_same_law _ _, ?_⟩
  rw [mixture_at_bit (constantReadout false) false, mixture_at_bit (constantReadout true) false]
  exact disjoint_point_likelihood_error_zero

end GCT.Examples.ObservationBayesRiskChannelBoundary
