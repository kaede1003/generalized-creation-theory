import GCT.Causality.ReturnExpectation
import GCT.Realization.LinearFactorization

namespace GCT.Causality

open GCT.Entropy GCT.Realization
open scoped BigOperators

variable {High : Type u} {Low : Type v} [Fintype High] [Fintype Low]

private noncomputable def channelLinearMap (channel : High → Distribution (Finset.univ : Finset Low)) :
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

private noncomputable def quantityLinearMap (quantity : High → ℝ) : (High → ℝ) →ₗ[ℝ] ℝ where
  toFun variation := ∑ state, variation state * quantity state
  map_add' first second := by
    change (∑ state, (first state + second state) * quantity state) =
      (∑ state, first state * quantity state) + ∑ state, second state * quantity state
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' scale variation := by
    change (∑ state, (scale * variation state) * quantity state) = scale * ∑ state, variation state * quantity state
    simp only [mul_assoc, Finset.mul_sum]

theorem expectation_return_score
    (channel : High → Distribution (Finset.univ : Finset Low))
    (prior : Distribution (Finset.univ : Finset High))
    (quantity : High → ℝ) (score : Low → ℝ)
    (rows : ∀ state, expectation (channel state) score = quantity state) :
    expectation (mixture prior channel) score = expectation prior quantity := by
  rw [expectation_mixture, funext rows]

theorem finite_return_expectation_eq_iff_score
    (channel : High → Distribution (Finset.univ : Finset Low)) (quantity : High → ℝ) :
    (∀ first second : Distribution (Finset.univ : Finset High),
      mixture first channel = mixture second channel → expectation first quantity = expectation second quantity) ↔
    ∃ score : Low → ℝ, ∀ state, expectation (channel state) score = quantity state := by
  constructor
  · intro agrees
    let observe := channelLinearMap channel
    let target := quantityLinearMap quantity
    have compatible : LinearMap.ker observe ≤ LinearMap.ker target := by
      intro variation invisible
      have zeroEffect : ∀ outcome, finiteChannelEffect channel variation outcome = 0 :=
        fun outcome => congrFun (LinearMap.mem_ker.mp invisible) outcome
      have zeroTotal : (∑ state, variation state) = 0 := by
        rw [← finite_channel_effect_total channel variation]
        simp only [zeroEffect, Finset.sum_const_zero]
      exact LinearMap.mem_ker.mpr
        ((finite_return_expectation_eq_iff channel quantity).mp agrees variation zeroTotal zeroEffect)
    obtain ⟨linearScore, factors⟩ := exists_linear_factor_of_ker_le observe target compatible
    classical
    refine ⟨fun outcome => linearScore (Pi.single outcome 1), ?_⟩
    intro state
    have rowImage : observe (Pi.single state 1) = (channel state).mass := by
      funext outcome
      change (∑ entry, (Pi.single state 1 : High → ℝ) entry * (channel entry).mass outcome) =
        (channel state).mass outcome
      simp [Pi.single_apply, ite_mul]
    calc
      _ = linearScore (channel state).mass :=
        (linear_functional_eq_weighted_sum linearScore (channel state).mass).symm
      _ = linearScore (observe (Pi.single state 1)) := congrArg linearScore rowImage.symm
      _ = target (Pi.single state 1) := DFunLike.congr_fun factors _
      _ = quantity state := by
        change (∑ entry, (Pi.single state 1 : High → ℝ) entry * quantity entry) = quantity state
        simp [Pi.single_apply, ite_mul]
  · rintro ⟨score, rows⟩ first second sameReturn
    rw [← expectation_return_score channel first quantity score rows,
      ← expectation_return_score channel second quantity score rows, sameReturn]

theorem finite_return_expectation_decode_iff_score
    (channel : High → Distribution (Finset.univ : Finset Low)) (quantity : High → ℝ) :
    let returnLaw := fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel
    (∃ decode : Clock.Reading returnLaw → ℝ,
      (∀ prior, decode (Clock.read returnLaw prior) = expectation prior quantity) ∧
      ∀ other : Clock.Reading returnLaw → ℝ,
        (∀ prior, other (Clock.read returnLaw prior) = expectation prior quantity) → other = decode) ↔
    ∃ score : Low → ℝ, ∀ state, expectation (channel state) score = quantity state :=
  (Clock.decode_iff (fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel)
    (fun prior => expectation prior quantity)).trans (finite_return_expectation_eq_iff_score channel quantity)

end GCT.Causality
