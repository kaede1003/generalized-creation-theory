import VerifiedIdent.Causality.FiniteReturn
import VerifiedIdent.Entropy.TotalVariation
import VerifiedIdent.Realization.LinearFactorization

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy VerifiedIdent.Realization
open scoped BigOperators

variable {High : Type u} {Low : Type v} [Fintype High] [Fintype Low]

/-- An upper bound on the absolute column sums of a left inverse bounds amplification. -/
theorem finite_return_total_variation_le_of_left_inverse [DecidableEq Low]
    (channel : High → Distribution (Finset.univ : Finset Low))
    (decode : (Low → ℝ) →ₗ[ℝ] (High → ℝ))
    (inverse : decode.comp (finiteChannelLinearMap channel) = LinearMap.id)
    (bound : ℝ) (columns : ∀ outcome, (∑ state, |decode (Pi.single outcome 1) state|) ≤ bound)
    (first second : Distribution (Finset.univ : Finset High)) :
    totalVariation first second ≤ bound * totalVariation (mixture first channel) (mixture second channel) := by
  let difference (state : High) := first.mass state - second.mass state
  let observedDifference (outcome : Low) := (mixture first channel).mass outcome - (mixture second channel).mass outcome
  have observed : finiteChannelLinearMap channel difference = observedDifference :=
    funext (finite_channel_effect_mass_difference channel first second)
  have recovered : decode observedDifference = difference := by
    rw [← observed]
    exact LinearMap.congr_fun inverse difference
  have boundOnSums := sum_abs_linear_map_apply_le_of_column_sum_le decode observedDifference bound columns
  rw [recovered] at boundOnSums
  change (∑ state, |difference state|) / 2 ≤ bound * ((∑ outcome, |observedDifference outcome|) / 2)
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right boundOnSums (by norm_num : (0 : ℝ) ≤ 2)

/-- A finite return channel has a uniform inverse bound exactly when it identifies the prior. -/
theorem finite_return_total_variation_inverse_bound_iff
    (channel : High → Distribution (Finset.univ : Finset Low)) :
    (∃ bound : ℝ, 0 < bound ∧ ∀ first second : Distribution (Finset.univ : Finset High),
      totalVariation first second ≤ bound * totalVariation (mixture first channel) (mixture second channel)) ↔
      Function.Injective (fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel) := by
  constructor
  · rintro ⟨bound, _, stable⟩ first second sameReturn
    change mixture first channel = mixture second channel at sameReturn
    have upper := stable first second
    rw [sameReturn, total_variation_self, mul_zero] at upper
    have zero := le_antisymm upper (total_variation_nonnegative first second)
    have sumZero : (∑ state, |first.mass state - second.mass state|) = 0 := by
      unfold totalVariation at zero
      linarith only [zero]
    have entryZero := (Finset.sum_eq_zero_iff_of_nonneg (fun state _ =>
      abs_nonneg (first.mass state - second.mass state))).mp sumZero
    apply distribution_eq_of_mass
    funext state
    exact sub_eq_zero.mp (abs_eq_zero.mp (entryZero state (Finset.mem_univ state)))
  · intro identifies
    classical
    have noKernel := (finite_channel_linear_map_ker_eq_bot_iff channel).mpr identifies
    obtain ⟨decode, inverse⟩ := (finiteChannelLinearMap channel).exists_leftInverse_of_injective noKernel
    let columnSize (outcome : Low) : ℝ := ∑ state, |decode (Pi.single outcome 1) state|
    have columnNonnegative (outcome : Low) : 0 ≤ columnSize outcome :=
      Finset.sum_nonneg fun state _ => abs_nonneg _
    have totalNonnegative : 0 ≤ ∑ outcome, columnSize outcome :=
      Finset.sum_nonneg fun outcome _ => columnNonnegative outcome
    refine ⟨1 + ∑ outcome, columnSize outcome, by linarith only [totalNonnegative], fun first second => ?_⟩
    apply finite_return_total_variation_le_of_left_inverse channel decode inverse _ _ first second
    intro outcome
    exact (Finset.single_le_sum (fun other _ => columnNonnegative other) (Finset.mem_univ outcome)).trans (by linarith)

theorem finite_return_total_variation_positive_lower_bound_iff
    (channel : High → Distribution (Finset.univ : Finset Low)) :
    (∃ gain : ℝ, 0 < gain ∧ ∀ first second : Distribution (Finset.univ : Finset High),
      gain * totalVariation first second ≤ totalVariation (mixture first channel) (mixture second channel)) ↔
      Function.Injective (fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel) := by
  rw [← finite_return_total_variation_inverse_bound_iff channel]
  constructor
  · rintro ⟨gain, positive, lower⟩
    refine ⟨gain⁻¹, inv_pos.mpr positive, fun first second => ?_⟩
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ positive).mpr (by simpa only [mul_comm] using lower first second)
  · rintro ⟨bound, positive, upper⟩
    refine ⟨bound⁻¹, inv_pos.mpr positive, fun first second => ?_⟩
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ positive).mpr (by simpa only [mul_comm] using upper first second)

/-- An invisible nonzero zero-sum direction gives priors at unit distance with identical readouts. -/
theorem exists_finite_return_total_variation_one_of_effect_zero
    (channel : High → Distribution (Finset.univ : Finset Low)) (variation : High → ℝ)
    (zeroTotal : ∑ state, variation state = 0) (nonzero : ∃ state, variation state ≠ 0)
    (invisible : ∀ outcome, finiteChannelEffect channel variation outcome = 0) :
    ∃ first second : Distribution (Finset.univ : Finset High), totalVariation first second = 1 ∧
      mixture first channel = mixture second channel := by
  obtain ⟨state, differs⟩ := nonzero
  obtain ⟨first, second, positive, difference⟩ := exists_distributions_difference_on_finset_of_sum_eq_zero
    Finset.univ variation zeroTotal ⟨state, Finset.mem_univ state, differs⟩
  let scale := (∑ state, |variation state|) / 2
  have decomposed (state : High) : variation state = scale * (first.mass state - second.mass state) :=
    difference state (Finset.mem_univ state)
  refine ⟨first, second, ?_, ?_⟩
  · have totalAbs : (∑ state, |variation state|) = scale * ∑ state, |first.mass state - second.mass state| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun state _ => by rw [decomposed state, abs_mul, abs_of_nonneg positive.le]
    have scaled : scale = scale * totalVariation first second := by
      change (∑ state, |variation state|) / 2 = scale * ((∑ state, |first.mass state - second.mass state|) / 2)
      rw [totalAbs, mul_div_assoc]
    apply mul_left_cancel₀ (ne_of_gt (show 0 < scale from positive))
    rw [mul_one, ← scaled]
  · apply (finite_return_eq_iff_effect_zero channel first second).mpr
    have zeroEffect : finiteChannelLinearMap channel variation = 0 := funext invisible
    have rewrite : variation = scale • (fun state => first.mass state - second.mass state) := funext decomposed
    rw [rewrite, map_smul] at zeroEffect
    intro outcome
    have scaledZero : scale * finiteChannelEffect channel (fun state => first.mass state - second.mass state) outcome = 0 :=
      congrFun zeroEffect outcome
    exact (mul_eq_zero.mp scaledZero).resolve_left (ne_of_gt (show 0 < scale from positive))

end VerifiedIdent.Causality
