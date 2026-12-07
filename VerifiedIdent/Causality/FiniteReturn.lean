import VerifiedIdent.Branching.ObservationLaw
import VerifiedIdent.Entropy.SignedDifference
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

variable {High : Type u} {Low : Type v} [Fintype High] [Fintype Low]

/-- Propagate signed changes in the high-state weights through a fixed return channel. -/
noncomputable def finiteChannelEffect (channel : High → Distribution (Finset.univ : Finset Low))
    (variation : High → ℝ) (outcome : Low) : ℝ :=
  ∑ state, variation state * (channel state).mass outcome

/-- The linear map that propagates signed weights through the return channel. -/
noncomputable def finiteChannelLinearMap (channel : High → Distribution (Finset.univ : Finset Low)) :
    (High → ℝ) →ₗ[ℝ] (Low → ℝ) where
  toFun := finiteChannelEffect channel
  map_add' first second := by
    funext outcome
    change (∑ state, (first state + second state) * (channel state).mass outcome) =
      (∑ state, first state * (channel state).mass outcome) + ∑ state, second state * (channel state).mass outcome
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' scale variation := by
    funext outcome
    change (∑ state, (scale * variation state) * (channel state).mass outcome) =
      scale * ∑ state, variation state * (channel state).mass outcome
    simp only [mul_assoc, Finset.mul_sum]

theorem finite_channel_effect_total (channel : High → Distribution (Finset.univ : Finset Low))
    (variation : High → ℝ) :
    (∑ outcome, finiteChannelEffect channel variation outcome) = ∑ state, variation state := by
  unfold finiteChannelEffect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro state _
  rw [← Finset.mul_sum, (channel state).normalized, mul_one]

theorem finite_channel_effect_mass_difference (channel : High → Distribution (Finset.univ : Finset Low))
    (first second : Distribution (Finset.univ : Finset High)) (outcome : Low) :
    finiteChannelEffect channel (fun state => first.mass state - second.mass state) outcome =
      (mixture first channel).mass outcome - (mixture second channel).mass outcome := by
  simp only [finiteChannelEffect, mixture, sub_mul, Finset.sum_sub_distrib]

theorem finite_return_eq_iff_effect_zero (channel : High → Distribution (Finset.univ : Finset Low))
    (first second : Distribution (Finset.univ : Finset High)) :
    mixture first channel = mixture second channel ↔
      ∀ outcome, finiteChannelEffect channel (fun state => first.mass state - second.mass state) outcome = 0 := by
  constructor
  · intro same outcome
    rw [finite_channel_effect_mass_difference, same, sub_self]
  · intro vanishes
    apply distribution_eq_of_mass
    funext outcome
    exact sub_eq_zero.mp ((finite_channel_effect_mass_difference channel first second outcome).symm.trans (vanishes outcome))

theorem exists_same_return_difference_of_effect_zero
    (channel : High → Distribution (Finset.univ : Finset Low)) (variation : High → ℝ)
    (zeroTotal : ∑ state, variation state = 0) (nonzero : ∃ state, variation state ≠ 0)
    (vanishes : ∀ outcome, finiteChannelEffect channel variation outcome = 0) :
    ∃ (first second : Distribution (Finset.univ : Finset High)) (scale : ℝ),
      0 < scale ∧ mixture first channel = mixture second channel ∧
        ∀ state, variation state = scale * (first.mass state - second.mass state) := by
  obtain ⟨first, second, scale, positive, difference⟩ :=
    exists_distributions_difference_of_sum_eq_zero variation zeroTotal nonzero
  refine ⟨first, second, scale, positive, (finite_return_eq_iff_effect_zero channel first second).mpr ?_, difference⟩
  intro outcome
  have scaled : finiteChannelEffect channel variation outcome =
      scale * finiteChannelEffect channel (fun state => first.mass state - second.mass state) outcome := by
    unfold finiteChannelEffect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro state _
    rw [difference state, mul_assoc]
  exact (mul_eq_zero.mp (scaled.symm.trans (vanishes outcome))).resolve_left (ne_of_gt positive)

theorem finite_return_injective_iff (channel : High → Distribution (Finset.univ : Finset Low)) :
    Function.Injective (fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel) ↔
      ∀ variation : High → ℝ, (∑ state, variation state) = 0 →
        (∀ outcome, finiteChannelEffect channel variation outcome = 0) → ∀ state, variation state = 0 := by
  constructor
  · intro identifies variation zeroTotal vanishes
    by_contra! nonzero
    obtain ⟨first, second, scale, _, sameReturn, difference⟩ :=
      exists_same_return_difference_of_effect_zero channel variation zeroTotal nonzero vanishes
    have samePrior := identifies sameReturn
    obtain ⟨state, differs⟩ := nonzero
    rw [difference state, samePrior, sub_self, mul_zero] at differs
    exact differs rfl
  · intro separates first second sameReturn
    have zeroTotal : (∑ state, (first.mass state - second.mass state)) = 0 := by
      rw [Finset.sum_sub_distrib, first.normalized, second.normalized, sub_self]
    apply distribution_eq_of_mass
    funext state
    exact sub_eq_zero.mp (separates _ zeroTotal ((finite_return_eq_iff_effect_zero channel first second).mp sameReturn) state)

/-- Identifying all priors is equivalent to separating every signed input variation. -/
theorem finite_channel_linear_map_ker_eq_bot_iff (channel : High → Distribution (Finset.univ : Finset Low)) :
    LinearMap.ker (finiteChannelLinearMap channel) = ⊥ ↔
      Function.Injective (fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel) := by
  rw [LinearMap.ker_eq_bot', finite_return_injective_iff]
  constructor
  · intro separates variation _ vanishes state
    exact congrFun (separates variation (funext vanishes)) state
  · intro separates variation vanishes
    have zeroEffect (outcome : Low) : finiteChannelEffect channel variation outcome = 0 := congrFun vanishes outcome
    have zeroTotal : (∑ state, variation state) = 0 := by
      rw [← finite_channel_effect_total channel variation]
      simp only [zeroEffect, Finset.sum_const_zero]
    exact funext (separates variation zeroTotal zeroEffect)

end VerifiedIdent.Causality
