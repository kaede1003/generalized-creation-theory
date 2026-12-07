import VerifiedIdent.Causality.BinaryBiasClasses
import VerifiedIdent.Entropy.Expectation
import VerifiedIdent.Entropy.TotalVariation
import Examples.FiniteReturnBoundary

namespace VerifiedIdent.Examples.BinaryBiasGapSharpness

open VerifiedIdent.Causality VerifiedIdent.Entropy
open VerifiedIdent.Examples.FiniteReturnBoundary (endpointPrior middlePrior)
open scoped BigOperators

noncomputable def channel (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2) (state : Fin 3) : BinaryLaw :=
  binaryDistribution ((state.val : ℝ) * gap) (by positivity) (by
    have bound : (state.val : ℝ) ≤ 2 := by exact_mod_cast (show state.val ≤ 2 by omega)
    calc
      (state.val : ℝ) * gap ≤ 2 * gap := mul_le_mul_of_nonneg_right bound positive.le
      _ ≤ 1 := by linarith)

private theorem biases_injective (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2) :
    Function.Injective (fun state => (channel gap positive inside state).mass true) := by
  intro first second same
  change (first.val : ℝ) * gap = (second.val : ℝ) * gap at same
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ (ne_of_gt positive) same

theorem three_bias_classes (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2) :
    (binaryBiases (channel gap positive inside)).card = 3 := by
  classical
  unfold binaryBiases
  rw [Finset.card_image_of_injective _ (biases_injective gap positive inside), Finset.card_univ, Fintype.card_fin]

theorem grid_biases_separated (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2)
    (first second : ↥(binaryBiases (channel gap positive inside))) (different : first ≠ second) :
    gap ≤ |first.val - second.val| := by
  obtain ⟨left, rfl⟩ := binary_bias_class_surjective (channel gap positive inside) first
  obtain ⟨right, rfl⟩ := binary_bias_class_surjective (channel gap positive inside) second
  have differentStates : left ≠ right := fun equal => different (congrArg (binaryBiasClass _) equal)
  change gap ≤ |(left.val : ℝ) * gap - (right.val : ℝ) * gap|
  rw [← sub_mul, abs_mul, abs_of_pos positive]
  have indicesApart : (1 : ℝ) ≤ |(left.val : ℝ) - (right.val : ℝ)| := by
    fin_cases left <;> fin_cases right <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] at differentStates ⊢
  simpa only [one_mul] using mul_le_mul_of_nonneg_right indicesApart positive.le

theorem first_moment_agrees (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2) :
    expectation endpointPrior (fun state => (channel gap positive inside state).mass true) =
      expectation middlePrior (fun state => (channel gap positive inside state).mass true) := by
  norm_num [expectation, endpointPrior, middlePrior, pointDistribution, channel, binaryDistribution,
    Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  ring

theorem second_moment_sub (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2) :
    expectation endpointPrior (fun state => (channel gap positive inside state).mass true ^ 2) -
      expectation middlePrior (fun state => (channel gap positive inside state).mass true ^ 2) = gap ^ 2 := by
  norm_num [expectation, endpointPrior, middlePrior, pointDistribution, channel, binaryDistribution,
    Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  ring

theorem two_read_total_variation (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2) :
    totalVariation (mixture endpointPrior (binaryWordChannel (channel gap positive inside) 2))
        (mixture middlePrior (binaryWordChannel (channel gap positive inside) 2)) = 2 * gap ^ 2 := by
  let first := mixture endpointPrior (binaryWordChannel (channel gap positive inside) 2)
  let second := mixture middlePrior (binaryWordChannel (channel gap positive inside) 2)
  have atomDifference (word : Fin 2 → Bool) :
      first.mass word - second.mass word = if word 0 = word 1 then gap ^ 2 else -(gap ^ 2) := by
    cases left : word 0 <;> cases right : word 1 <;>
      norm_num [first, second, mixture, binaryWordChannel, Fin.prod_univ_two, endpointPrior,
        middlePrior, pointDistribution, channel, binaryDistribution, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, left, right]
    all_goals ring
  have absolute (word : Fin 2 → Bool) : |first.mass word - second.mass word| = gap ^ 2 := by
    rw [atomDifference]
    split <;> simp [abs_of_nonneg (sq_nonneg gap)]
  change totalVariation first second = _
  simp only [totalVariation, absolute, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  ring

theorem endpoint_class_error_eq_half (gap : ℝ) (positive : 0 < gap) (inside : gap ≤ 1 / 2) :
    let law := channel gap positive inside
    |(binaryBiasPrior law endpointPrior).mass (binaryBiasClass law 0) -
      (binaryBiasPrior law middlePrior).mass (binaryBiasClass law 0)| = 1 / 2 := by
  let law := channel gap positive inside
  have select (state : Fin 3) : binaryBiasClass law state = binaryBiasClass law 0 ↔ state = 0 :=
    ⟨fun equal => biases_injective gap positive inside (congrArg Subtype.val equal),
      fun equal => congrArg (binaryBiasClass law) equal⟩
  have massAtEndpoint (prior : Distribution (Finset.univ : Finset (Fin 3))) :
      (binaryBiasPrior law prior).mass (binaryBiasClass law 0) = prior.mass 0 := by
    rw [binary_bias_prior_mass]
    simp [select]
  change |(binaryBiasPrior law endpointPrior).mass (binaryBiasClass law 0) -
    (binaryBiasPrior law middlePrior).mass (binaryBiasClass law 0)| = _
  rw [massAtEndpoint, massAtEndpoint]
  norm_num [endpointPrior, middlePrior, pointDistribution, Fin.coe_ofNat_eq_mod,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

noncomputable def quarterChannel := channel (1 / 4) (by norm_num) (by norm_num)

theorem quarter_gap_total_variation :
    totalVariation (mixture endpointPrior (binaryWordChannel quarterChannel 2))
      (mixture middlePrior (binaryWordChannel quarterChannel 2)) = 1 / 8 := by
  rw [quarterChannel, two_read_total_variation]
  norm_num

theorem quarter_gap_ratio :
    (|(binaryBiasPrior quarterChannel endpointPrior).mass (binaryBiasClass quarterChannel 0) -
      (binaryBiasPrior quarterChannel middlePrior).mass (binaryBiasClass quarterChannel 0)|) /
      totalVariation (mixture endpointPrior (binaryWordChannel quarterChannel 2))
        (mixture middlePrior (binaryWordChannel quarterChannel 2)) = 4 := by
  rw [quarter_gap_total_variation, quarterChannel, endpoint_class_error_eq_half]
  norm_num

end VerifiedIdent.Examples.BinaryBiasGapSharpness
