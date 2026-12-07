import VerifiedIdent.Entropy.ConditionalBrier
import VerifiedIdent.Branching.ObservationLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VerifiedIdent.Examples.ConditionalBrier

open VerifiedIdent.Branching VerifiedIdent.Entropy.ConditionalBrier
open scoped BigOperators

private noncomputable def targetMass (probability : ℝ) (target : Bool) : ℝ :=
  if target then probability else 1 - probability

private noncomputable def withPosterior (weight probability : Bool → Bool → ℝ)
    (weightNonnegative : ∀ context signal, 0 ≤ weight context signal)
    (weightSum : (∑ context, ∑ signal, weight context signal) = 1)
    (probabilityBounds : ∀ context signal, probability context signal ∈ Set.Icc (0 : ℝ) 1) :
    JointLaw Bool Bool where
  mass cell := weight cell.1 cell.2.1 * targetMass (probability cell.1 cell.2.1) cell.2.2
  nonnegative := by
    rintro ⟨context, signal, target⟩ _
    apply mul_nonneg (weightNonnegative context signal)
    cases target
    · simpa [targetMass] using sub_nonneg.mpr (probabilityBounds context signal).2
    · simpa [targetMass] using (probabilityBounds context signal).1
  normalized := by
    rw [Fintype.sum_prod_type, ← weightSum]
    apply Finset.sum_congr rfl
    intro context _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro signal _
    simp only [Fintype.sum_bool, targetMass, Bool.false_eq_true, if_false, if_true]
    ring

private noncomputable def uniformWeight (_ _ : Bool) : ℝ := 1 / 4

private theorem uniform_weight_sum : (∑ context, ∑ signal, uniformWeight context signal) = 1 := by
  norm_num [uniformWeight, Fintype.sum_bool]

private noncomputable def proxyWeight (context signal : Bool) : ℝ :=
  if context = signal then 3 / 8 else 1 / 8

private noncomputable def proxyProbability (context _ : Bool) : ℝ :=
  if context then 3 / 4 else 1 / 4

noncomputable def proxyLaw : JointLaw Bool Bool :=
  withPosterior proxyWeight proxyProbability
    (fun context signal => by cases context <;> cases signal <;> norm_num [proxyWeight])
    (by norm_num [Fintype.sum_bool, proxyWeight])
    (fun context _ => by cases context <;> norm_num [proxyProbability, Set.mem_Icc])

private noncomputable def signalOnly (law : JointLaw Bool Bool) : JointLaw Unit Bool :=
  pushforwardDistribution law (fun cell => ((), cell.2)) Finset.univ (fun _ _ => Finset.mem_univ _)

theorem proxy_has_only_marginal_gain :
    coarseRisk proxyLaw = 3 / 16 ∧ fineRisk proxyLaw = 3 / 16 ∧
    coarseRisk (signalOnly proxyLaw) = 1 / 4 ∧ fineRisk (signalOnly proxyLaw) = 15 / 64 := by
  norm_num [coarseRisk, fineRisk, expectedLoss, coarsePosterior, finePosterior,
    contextMass, contextPositiveMass, cellMass, positiveMass, signalOnly,
    pushforwardDistribution, readingProbability, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, proxyLaw, withPosterior, proxyWeight, proxyProbability, targetMass]

private noncomputable def xorProbability (context signal : Bool) : ℝ :=
  if context = signal then 1 / 4 else 3 / 4

noncomputable def xorLaw : JointLaw Bool Bool :=
  withPosterior uniformWeight xorProbability (by intro; intro; norm_num [uniformWeight])
    uniform_weight_sum
    (fun context signal => by cases context <;> cases signal <;> norm_num [xorProbability, Set.mem_Icc])

theorem xor_requires_both_reads :
    coarseRisk xorLaw = 1 / 4 ∧ fineRisk (signalOnly xorLaw) = 1 / 4 ∧
    coarseRisk xorLaw - fineRisk xorLaw = 1 / 16 := by
  norm_num [coarseRisk, fineRisk, expectedLoss, coarsePosterior, finePosterior,
    contextMass, contextPositiveMass, cellMass, positiveMass, signalOnly,
    pushforwardDistribution, readingProbability, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, xorLaw, withPosterior, uniformWeight, xorProbability, targetMass]

theorem xor_reads_are_marginally_independent :
    (∀ context signal, cellMass xorLaw context signal = 1 / 4) ∧
      ∀ signal, finePosterior (signalOnly xorLaw) () signal = 1 / 2 := by
  constructor
  · intro context signal
    cases context <;> cases signal <;>
      norm_num [cellMass, positiveMass, xorLaw, withPosterior, uniformWeight, xorProbability, targetMass]
  · intro signal
    cases signal <;> norm_num [finePosterior, cellMass, positiveMass, signalOnly,
      pushforwardDistribution, readingProbability, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool, xorLaw, withPosterior, uniformWeight, xorProbability, targetMass]

theorem xor_fails_conditional_independence :
    ¬ ∀ context signal, positiveMass xorLaw context signal * contextMass xorLaw context =
      contextPositiveMass xorLaw context * cellMass xorLaw context signal := by
  intro independent
  have mismatch := independent false false
  norm_num [contextPositiveMass, contextMass, positiveMass, cellMass, xorLaw, withPosterior,
    uniformWeight, xorProbability, targetMass, Fintype.sum_bool] at mismatch

private noncomputable def confidenceProbability : Bool → Bool → ℝ
  | false, false => 1 / 8
  | false, true => 3 / 8
  | true, false => 5 / 8
  | true, true => 7 / 8

noncomputable def confidenceLaw : JointLaw Bool Bool :=
  withPosterior uniformWeight confidenceProbability (by intro; intro; norm_num [uniformWeight])
    uniform_weight_sum
    (fun context signal => by cases context <;> cases signal <;>
      norm_num [confidenceProbability, Set.mem_Icc])

theorem confidence_improves_brier_risk :
    coarseRisk confidenceLaw = 3 / 16 ∧ fineRisk confidenceLaw = 11 / 64 := by
  norm_num [coarseRisk, fineRisk, expectedLoss, coarsePosterior, finePosterior,
    contextMass, contextPositiveMass, cellMass, positiveMass, confidenceLaw,
    withPosterior, uniformWeight, confidenceProbability, targetMass, Fintype.sum_bool]

noncomputable def classificationError (guess : Bool → Bool → Bool) : ℝ :=
  ∑ context, ∑ signal, confidenceLaw.mass (context, signal, !guess context signal)

theorem confidence_keeps_optimal_classification_error :
    classificationError (fun context _ => context) = 1 / 4 ∧
      ∀ guess, 1 / 4 ≤ classificationError guess := by
  have achieved : classificationError (fun context _ => context) = 1 / 4 := by
    norm_num [classificationError, confidenceLaw, withPosterior, uniformWeight, confidenceProbability,
      targetMass, Fintype.sum_bool]
  refine ⟨achieved, fun guess => ?_⟩
  rw [← achieved, classificationError, classificationError]
  apply Finset.sum_le_sum
  intro context _
  apply Finset.sum_le_sum
  intro signal _
  generalize guess context signal = decision
  cases context <;> cases signal <;> cases decision <;>
    norm_num [confidenceLaw, withPosterior, uniformWeight, confidenceProbability, targetMass]

private noncomputable def nullCellLaw : JointLaw Unit Bool where
  mass cell := if cell.2.1 = false ∧ cell.2.2 = true then 1 else 0
  nonnegative := by intro cell _; split <;> norm_num
  normalized := by
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [Fintype.sum_bool]

theorem null_cell_allows_a_different_posterior :
    coarsePosterior nullCellLaw () = 1 ∧ finePosterior nullCellLaw () true = 0 ∧
    coarseRisk nullCellLaw - fineRisk nullCellLaw = 0 := by
  refine ⟨?_, ?_, gain_eq_zero_of_deterministic nullCellLaw (fun _ => false) ?_⟩
  · norm_num [coarsePosterior, contextPositiveMass, contextMass, positiveMass,
      cellMass, nullCellLaw, Fintype.sum_bool]
  · norm_num [finePosterior, positiveMass, cellMass, nullCellLaw]
  · intro context signal outside
    cases signal
    · exact (outside rfl).elim
    · norm_num [cellMass, positiveMass, nullCellLaw]

theorem independent_input_can_be_recoded_without_gain :
    coarseRisk (recodeLaw proxyLaw (fun context random => if context then false else random)) -
      fineRisk (recodeLaw proxyLaw (fun context random => if context then false else random)) = 0 := by
  apply gain_eq_zero_of_conditional_independence
  intro context random
  cases context <;> cases random <;>
    norm_num [contextPositiveMass, contextMass, positiveMass, cellMass, proxyLaw, withPosterior,
      proxyWeight, proxyProbability, targetMass, Fintype.sum_bool]

end VerifiedIdent.Examples.ConditionalBrier
