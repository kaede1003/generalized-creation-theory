import GCT.Causality.BinaryPairReturn
import GCT.Causality.ProbabilisticFeedback
import Mathlib.Tactic.LinearCombination

namespace GCT.Causality

open GCT.Branching GCT.Entropy
open scoped BigOperators

private theorem mixture_point_distribution {State : Type u} {Outcome : Type v} [Fintype State]
    {outcomes : Finset Outcome} (channel : State → Distribution outcomes) (state : State) :
    mixture (pointDistribution state) channel = channel state := by
  classical
  apply distribution_eq_of_mass
  funext outcome
  change (∑ entry, (pointDistribution state).mass entry * (channel entry).mass outcome) =
    (channel state).mass outcome
  rw [Finset.sum_eq_single_of_mem state (Finset.mem_univ _)]
  · simp
  · intro other _ different
    simp [different]

private theorem three_moments_determine_zero (variation bias : Fin 3 → ℝ)
    (distinct : Function.Injective bias)
    (total : (∑ state, variation state) = 0)
    (linear : (∑ state, variation state * bias state) = 0)
    (quadratic : (∑ state, variation state * bias state ^ 2) = 0) :
    ∀ state, variation state = 0 := by
  simp only [Fin.sum_univ_three] at total linear quadratic
  have firstDifferent : bias 0 ≠ bias 1 := fun same => (by decide : (0 : Fin 3) ≠ 1) (distinct same)
  have endpointDifferent : bias 0 ≠ bias 2 := fun same => (by decide : (0 : Fin 3) ≠ 2) (distinct same)
  have lastDifferent : bias 1 ≠ bias 2 := fun same => (by decide : (1 : Fin 3) ≠ 2) (distinct same)
  have firstProduct : (bias 0 - bias 1) * (bias 0 - bias 2) * variation 0 = 0 := by
    linear_combination quadratic - (bias 1 + bias 2) * linear + (bias 1 * bias 2) * total
  have secondProduct : (bias 1 - bias 0) * (bias 1 - bias 2) * variation 1 = 0 := by
    linear_combination quadratic - (bias 0 + bias 2) * linear + (bias 0 * bias 2) * total
  have firstZero := (mul_eq_zero.mp firstProduct).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr firstDifferent) (sub_ne_zero.mpr endpointDifferent))
  have secondZero := (mul_eq_zero.mp secondProduct).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm firstDifferent)) (sub_ne_zero.mpr lastDifferent))
  have thirdZero : variation 2 = 0 := by simpa [firstZero, secondZero] using total
  intro state
  fin_cases state <;> assumption

theorem paired_binary_return_injective_iff (channel : Fin 3 → BinaryLaw) :
    Function.Injective
      (fun prior : Distribution (Finset.univ : Finset (Fin 3)) => mixture prior (pairedBinaryChannel channel)) ↔
    Function.Injective (fun state => (channel state).mass true) := by
  constructor
  · intro identifies first second sameBias
    have sameRow := (binary_law_eq_iff_true_mass (channel first) (channel second)).mpr sameBias
    have sameReturn : mixture (pointDistribution first) (pairedBinaryChannel channel) =
        mixture (pointDistribution second) (pairedBinaryChannel channel) := by
      rw [mixture_point_distribution, mixture_point_distribution, pairedBinaryChannel, pairedBinaryChannel, sameRow]
    have samePrior := identifies sameReturn
    by_contra different
    have massZero := point_distribution_mass_of_ne second first different
    rw [← samePrior, point_distribution_mass_self] at massZero
    exact one_ne_zero massZero
  · intro distinct first second sameReturn
    change mixture first (pairedBinaryChannel channel) = mixture second (pairedBinaryChannel channel) at sameReturn
    let bias (state : Fin 3) := (channel state).mass true
    have equalFirst : expectation first bias = expectation second bias := by
      rw [← paired_binary_return_first_true first channel, ← paired_binary_return_first_true second channel, sameReturn]
    have equalSecond : expectation first (fun state => bias state ^ 2) =
        expectation second (fun state => bias state ^ 2) := by
      rw [← paired_binary_return_both_true first channel, ← paired_binary_return_both_true second channel, sameReturn]
    have total : (∑ state, (first.mass state - second.mass state)) = 0 := by
      rw [Finset.sum_sub_distrib, first.normalized, second.normalized, sub_self]
    have linear := (sum_weighted_mass_difference first second bias).trans (sub_eq_zero.mpr equalFirst)
    have quadratic := (sum_weighted_mass_difference first second (fun state => bias state ^ 2)).trans
      (sub_eq_zero.mpr equalSecond)
    apply distribution_eq_of_mass
    funext state
    exact sub_eq_zero.mp (three_moments_determine_zero _ bias distinct total linear quadratic state)

end GCT.Causality
