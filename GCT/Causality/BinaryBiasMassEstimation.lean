import GCT.Causality.BinaryBiasClasses
import GCT.Causality.BinaryMomentReconstruction
import GCT.Causality.BinaryPrefixMomentConfidence

namespace GCT.Causality

open GCT.Branching GCT.Entropy Polynomial
open scoped BigOperators

/-- The constant term is excluded because a normalized zeroth moment has no sampling error. -/
noncomputable def biasSelectorNonconstantCoefficientSum {State : Type u} [Fintype State]
    (bias : State → ℝ) (target : State) : ℝ :=
  ∑ k ∈ (Finset.range (Fintype.card State)).erase 0, |(biasSelectorPolynomial bias target).coeff k|

theorem sum_moment_mass_estimate {State : Type u} [Fintype State] [Nonempty State]
    (bias : State → ℝ) (distinct : Function.Injective bias) (moments : ℕ → ℝ) :
    (∑ target, momentMassEstimate bias moments target) = moments 0 := by
  unfold momentMassEstimate
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← finset_sum_coeff, sum_bias_selector_polynomial_eq_one bias distinct]
  have zeroIncluded : 0 ∈ Finset.range (Fintype.card State) := Finset.mem_range.mpr Fintype.card_pos
  simp [coeff_one, zeroIncluded]

theorem abs_moment_mass_estimate_sub_le {State : Type u} [Fintype State]
    (bias : State → ℝ) (distinct : Function.Injective bias)
    (prior : Distribution (Finset.univ : Finset State)) (moments : ℕ → ℝ) (zero : moments 0 = 1)
    (target : State) (tolerance : ℝ)
    (errors : ∀ k : ℕ, 0 < k → k < Fintype.card State →
      |moments k - expectation prior (fun state => bias state ^ k)| ≤ tolerance) :
    |momentMassEstimate bias moments target - prior.mass target| ≤
      tolerance * biasSelectorNonconstantCoefficientSum bias target := by
  haveI : Nonempty State := ⟨target⟩
  let coefficient := (biasSelectorPolynomial bias target).coeff
  let difference (k : ℕ) := moments k - expectation prior (fun state => bias state ^ k)
  have zeroDifference : difference 0 = 0 := by
    simp [difference, zero, expectation, prior.normalized]
  have zeroIncluded : 0 ∈ Finset.range (Fintype.card State) := Finset.mem_range.mpr Fintype.card_pos
  rw [mass_eq_moment_mass_estimate bias distinct prior target]
  simp only [momentMassEstimate, ← Finset.sum_sub_distrib, ← mul_sub]
  change |∑ k ∈ Finset.range (Fintype.card State), coefficient k * difference k| ≤ _
  have eraseZero : (∑ k ∈ (Finset.range (Fintype.card State)).erase 0, coefficient k * difference k) =
      ∑ k ∈ Finset.range (Fintype.card State), coefficient k * difference k := by
    simpa only [zeroDifference, mul_zero, add_zero] using
      Finset.sum_erase_add (Finset.range (Fintype.card State)) (fun k => coefficient k * difference k) zeroIncluded
  rw [← eraseZero]
  calc
    _ ≤ ∑ k ∈ (Finset.range (Fintype.card State)).erase 0, |coefficient k * difference k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Finset.range (Fintype.card State)).erase 0, |coefficient k| * tolerance := by
      apply Finset.sum_le_sum
      intro k included
      obtain ⟨nonzero, inRange⟩ := Finset.mem_erase.mp included
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (errors k (Nat.pos_of_ne_zero nonzero) (Finset.mem_range.mp inRange)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, biasSelectorNonconstantCoefficientSum, mul_comm]

/-- Fix the zeroth moment to one and use prefix frequencies for observed orders.
Higher orders are set to zero and are unused when the reading length reaches the identification threshold. -/
noncomputable def empiricalBinaryPrefixMoment {reads count : ℕ}
    (sample : Fin count → (Fin reads → Bool)) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if within : k + 1 ≤ reads then binaryPrefixFrequency within sample else 0

variable {High : Type u} [Fintype High]

/-- A real-valued linear estimate of the total prior mass at an attained bias. -/
noncomputable def empiricalBinaryBiasMass (channel : High → BinaryLaw) {reads count : ℕ}
    (sample : Fin count → (Fin reads → Bool)) (target : ↥(binaryBiases channel)) : ℝ :=
  momentMassEstimate Subtype.val (empiricalBinaryPrefixMoment sample) target

theorem sum_empirical_binary_bias_mass [Nonempty High] (channel : High → BinaryLaw) {reads count : ℕ}
    (sample : Fin count → (Fin reads → Bool)) : (∑ target, empiricalBinaryBiasMass channel sample target) = 1 := by
  letI : Nonempty ↥(binaryBiases channel) := ⟨binaryBiasClass channel (Classical.choice inferInstance)⟩
  exact sum_moment_mass_estimate Subtype.val Subtype.val_injective (empiricalBinaryPrefixMoment sample)

theorem abs_empirical_binary_bias_mass_sub_le_of_prefix_moments
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads count : ℕ} (enough : (binaryBiases channel).card - 1 ≤ reads) (tolerance : ℝ)
    {sample : Fin count → (Fin reads → Bool)}
    (good : allBinaryPrefixMomentsWithin prior channel ((binaryBiases channel).card - 1) enough tolerance sample)
    (target : ↥(binaryBiases channel)) :
    |empiricalBinaryBiasMass channel sample target - (binaryBiasPrior channel prior).mass target| ≤
      tolerance * biasSelectorNonconstantCoefficientSum Subtype.val target := by
  classical
  have grouped (k : ℕ) : expectation (binaryBiasPrior channel prior) (fun bias => bias.val ^ k) =
      expectation prior (fun state => (channel state).mass true ^ k) :=
    (sum_weighted_by_reading prior (binaryBiasClass channel) (fun bias => bias.val ^ k) Finset.univ
      (fun _ _ => Finset.mem_univ _)).symm
  apply abs_moment_mass_estimate_sub_le Subtype.val Subtype.val_injective _ _ rfl
  intro k positive inRange
  rw [Fintype.card_coe] at inRange
  obtain ⟨degree, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have indexInRange : degree < (binaryBiases channel).card - 1 := by omega
  have within : degree + 1 ≤ reads := (Nat.succ_le_of_lt indexInRange).trans enough
  rw [grouped, empiricalBinaryPrefixMoment, dif_pos within]
  exact good ⟨degree, indexInRange⟩

/-- The joint moment event yields one simultaneous confidence bound for all attained classes. -/
theorem predicate_probability_all_binary_bias_masses_within_ge
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads : ℕ} (enough : (binaryBiases channel).card - 1 ≤ reads) (count : ℕ) (positive : 0 < count)
    (tolerance : ℝ) (tolerancePositive : 0 < tolerance) :
    1 - (((binaryBiases channel).card - 1 : ℕ) : ℝ) / (4 * (count : ℝ) * tolerance ^ 2) ≤
      predicateProbability (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
        (fun sample => ∀ target,
          |empiricalBinaryBiasMass channel sample target - (binaryBiasPrior channel prior).mass target| ≤
            tolerance * biasSelectorNonconstantCoefficientSum Subtype.val target) := by
  refine (predicate_probability_all_binary_prefix_moments_within_ge prior channel _ enough count positive
    tolerance tolerancePositive).trans (predicate_probability_mono _ _ _ ?_)
  intro _ good target
  exact abs_empirical_binary_bias_mass_sub_le_of_prefix_moments prior channel enough tolerance good target

end GCT.Causality
