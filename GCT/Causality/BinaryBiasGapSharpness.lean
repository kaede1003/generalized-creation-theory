import GCT.Causality.BinaryBiasClasses
import GCT.Causality.BinaryWordMomentTotalVariation
import GCT.Causality.ScaledGridBinaryPriors

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

/-- A calibrated grid of `n + 1` biases, from zero through `n * gap`. -/
noncomputable def scaledGridBinaryChannel (n : ℕ) (gap : ℝ) (positive : 0 < gap)
    (inside : (n : ℝ) * gap ≤ 1) (state : Fin (n + 1)) : BinaryLaw :=
  binaryDistribution ((state.val : ℝ) * gap) (by positivity) (by
    have index : (state.val : ℝ) ≤ n := by exact_mod_cast (show state.val ≤ n by omega)
    exact (mul_le_mul_of_nonneg_right index positive.le).trans inside)

theorem scaled_grid_binary_bias_separated (n : ℕ) (gap : ℝ) (positive : 0 < gap)
    (inside : (n : ℝ) * gap ≤ 1) (first second : Fin (n + 1)) (different : first ≠ second) :
    gap ≤ |(scaledGridBinaryChannel n gap positive inside first).mass true -
      (scaledGridBinaryChannel n gap positive inside second).mass true| := by
  have distance : 1 ≤ |(first.val : ℝ) - (second.val : ℝ)| := by
    rcases lt_or_gt_of_ne (fun same => different (Fin.ext same)) with order | order
    · have next : (first.val : ℝ) + 1 ≤ second.val := by
        exact_mod_cast (show first.val + 1 ≤ second.val by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have next : (second.val : ℝ) + 1 ≤ first.val := by
        exact_mod_cast (show second.val + 1 ≤ first.val by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  change gap ≤ |(first.val : ℝ) * gap - (second.val : ℝ) * gap|
  rw [← sub_mul, abs_mul, abs_of_pos positive]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right distance positive.le

theorem scaled_grid_binary_bias_card (n : ℕ) (gap : ℝ) (positive : 0 < gap)
    (inside : (n : ℝ) * gap ≤ 1) : (binaryBiases (scaledGridBinaryChannel n gap positive inside)).card = n + 1 := by
  classical
  have distinct : Function.Injective (fun state => (scaledGridBinaryChannel n gap positive inside state).mass true) := by
    intro first second same
    by_contra different
    have distance := scaled_grid_binary_bias_separated n gap positive inside first second different
    change (scaledGridBinaryChannel n gap positive inside first).mass true =
      (scaledGridBinaryChannel n gap positive inside second).mass true at same
    rw [same, sub_self, abs_zero] at distance
    exact (not_le_of_gt positive) distance
  unfold binaryBiases
  rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin]

theorem scaled_grid_binary_adjacent_gap (n : ℕ) (nonzero : 0 < n) (gap : ℝ) (positive : 0 < gap)
    (inside : (n : ℝ) * gap ≤ 1) :
    |(scaledGridBinaryChannel n gap positive inside (⟨1, by omega⟩ : Fin (n + 1))).mass true -
      (scaledGridBinaryChannel n gap positive inside 0).mass true| = gap := by
  change |(↑(1 : ℕ) : ℝ) * gap - (↑(0 : ℕ) : ℝ) * gap| = gap
  simp [abs_of_pos positive]

private theorem scaled_grid_binary_class_mass_at_zero (n : ℕ) (gap : ℝ) (positive : 0 < gap)
    (inside : (n : ℝ) * gap ≤ 1) (prior : Distribution (Finset.univ : Finset (Fin (n + 1)))) :
    let channel := scaledGridBinaryChannel n gap positive inside
    (binaryBiasPrior channel prior).mass (binaryBiasClass channel 0) = prior.mass 0 := by
  classical
  let channel := scaledGridBinaryChannel n gap positive inside
  have sameClass (state : Fin (n + 1)) :
      binaryBiasClass channel state = binaryBiasClass channel 0 ↔ state = 0 := by
    constructor
    · intro same
      by_contra differs
      have distance := scaled_grid_binary_bias_separated n gap positive inside state 0 differs
      have equal : (channel state).mass true = (channel 0).mass true := congrArg Subtype.val same
      change gap ≤ |(channel state).mass true - (channel 0).mass true| at distance
      rw [equal, sub_self, abs_zero] at distance
      exact (not_le_of_gt positive) distance
    · rintro rfl
      rfl
  change (binaryBiasPrior channel prior).mass (binaryBiasClass channel 0) = prior.mass 0
  rw [binary_bias_prior_mass]
  simp [sameClass]

theorem scaled_grid_bias_class_mass_gap (n : ℕ) (nonzero : 0 < n) (gap : ℝ) (positive : 0 < gap)
    (inside : (n : ℝ) * gap ≤ 1) :
    let channel := scaledGridBinaryChannel n gap positive inside
    let target := binaryBiasClass channel 0
    |(binaryBiasPrior channel (scaledGridFirstPrior n nonzero)).mass target -
      (binaryBiasPrior channel (scaledGridSecondPrior n nonzero)).mass target| = 2 / (2 : ℝ) ^ n := by
  dsimp only
  rw [scaled_grid_binary_class_mass_at_zero, scaled_grid_binary_class_mass_at_zero]
  exact scaled_grid_priors_mass_gap n nonzero

/-- At the identifying word length, the two grid priors still return distributions
with total variation at most a constant times the `n`th power of the gap. -/
theorem scaled_grid_binary_word_total_variation_le (n : ℕ) (nonzero : 0 < n) (gap : ℝ) (positive : 0 < gap)
    (inside : (n : ℝ) * gap ≤ 1) :
    let channel := scaledGridBinaryChannel n gap positive inside
    totalVariation (mixture (scaledGridFirstPrior n nonzero) (binaryWordChannel channel n))
        (mixture (scaledGridSecondPrior n nonzero) (binaryWordChannel channel n)) ≤ (2 * (n : ℝ)) ^ n * gap ^ n := by
  let channel := scaledGridBinaryChannel n gap positive inside
  let quantity (state : Fin (n + 1)) := ((state.val : ℝ) * gap) ^ n
  have valueNonnegative (state : Fin (n + 1)) : 0 ≤ quantity state := by
    dsimp [quantity]
    positivity
  have valueBound (state : Fin (n + 1)) : quantity state ≤ ((n : ℝ) * gap) ^ n := by
    have index : (state.val : ℝ) ≤ n := by exact_mod_cast (show state.val ≤ n by omega)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right index positive.le) _
  have momentRange (prior : Distribution (Finset.univ : Finset (Fin (n + 1)))) :
      0 ≤ expectation prior quantity ∧ expectation prior quantity ≤ ((n : ℝ) * gap) ^ n := by
    refine ⟨Finset.sum_nonneg (fun state present =>
      mul_nonneg (prior.nonnegative state present) (valueNonnegative state)), ?_⟩
    calc
      expectation prior quantity ≤ ∑ state, prior.mass state * ((n : ℝ) * gap) ^ n := by
        apply Finset.sum_le_sum
        intro state present
        exact mul_le_mul_of_nonneg_left (valueBound state) (prior.nonnegative state present)
      _ = _ := by rw [← Finset.sum_mul, prior.normalized, one_mul]
  have leftRange := momentRange (scaledGridFirstPrior n nonzero)
  have rightRange := momentRange (scaledGridSecondPrior n nonzero)
  have differenceBound : |expectation (scaledGridFirstPrior n nonzero) quantity -
      expectation (scaledGridSecondPrior n nonzero) quantity| ≤ ((n : ℝ) * gap) ^ n :=
    abs_le.mpr ⟨by linarith [leftRange.1, rightRange.2], by linarith [leftRange.2, rightRange.1]⟩
  change totalVariation (mixture (scaledGridFirstPrior n nonzero) (binaryWordChannel channel n))
    (mixture (scaledGridSecondPrior n nonzero) (binaryWordChannel channel n)) ≤ _
  rw [binary_word_total_variation_eq_top_moment_of_lower_eq _ _ channel n
    (fun k lower => scaled_grid_priors_same_lower_moments n nonzero gap k lower)]
  change (2 : ℝ) ^ n / 2 * |expectation (scaledGridFirstPrior n nonzero) quantity -
      expectation (scaledGridSecondPrior n nonzero) quantity| ≤ _
  calc
    _ ≤ (2 : ℝ) ^ n / 2 * ((n : ℝ) * gap) ^ n := mul_le_mul_of_nonneg_left differenceBound (by positivity)
    _ ≤ (2 : ℝ) ^ n * ((n : ℝ) * gap) ^ n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have nonnegative : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      linarith
    _ = _ := by rw [mul_pow, mul_pow, mul_assoc]

/-- For every exponent below `n`, even a fixed multiple of that inverse power of
the separation fails to control all class mass errors on grids of `n + 1` biases. -/
theorem no_smaller_inverse_bias_gap_power (n power : ℕ) (lower : power < n) (scale : ℝ) (nonnegative : 0 ≤ scale) :
    ∃ (gap : ℝ) (positive : 0 < gap) (inside : (n : ℝ) * gap ≤ 1),
      let channel := scaledGridBinaryChannel n gap positive inside
      let first := scaledGridFirstPrior n (Nat.zero_lt_of_lt lower)
      let second := scaledGridSecondPrior n (Nat.zero_lt_of_lt lower)
      let target := binaryBiasClass channel 0
      scale / gap ^ power * totalVariation (mixture first (binaryWordChannel channel n))
          (mixture second (binaryWordChannel channel n)) <
        |(binaryBiasPrior channel first).mass target - (binaryBiasPrior channel second).mass target| := by
  have nonzero : 0 < n := Nat.zero_lt_of_lt lower
  have realPositive : 0 < (n : ℝ) := by exact_mod_cast nonzero
  let massGap : ℝ := 2 / (2 : ℝ) ^ n
  let tvFactor : ℝ := (2 * (n : ℝ)) ^ n
  have massPositive : 0 < massGap := by dsimp [massGap]; positivity
  have factorNonnegative : 0 ≤ tvFactor := by dsimp [tvFactor]; positivity
  have scaledNonnegative : 0 ≤ scale * tvFactor := mul_nonneg nonnegative factorNonnegative
  let gap := min (1 / (n : ℝ)) (massGap / (scale * tvFactor + 1))
  have positive : 0 < gap := lt_min (div_pos zero_lt_one realPositive) (div_pos massPositive (by linarith))
  have gapSmall : gap ≤ 1 / (n : ℝ) := min_le_left _ _
  have inside : (n : ℝ) * gap ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ realPositive).mp gapSmall
  have gapBound : gap ≤ 1 := by
    have index : (1 : ℝ) ≤ n := by exact_mod_cast nonzero
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right index positive.le : gap ≤ (n : ℝ) * gap).trans inside
  have small : gap ≤ massGap / (scale * tvFactor + 1) := min_le_right _ _
  have scaledSmall := (le_div_iff₀ (show 0 < scale * tvFactor + 1 by linarith)).mp small
  have strict : scale * tvFactor * gap < massGap := by nlinarith only [scaledSmall, positive]
  have expPositive : 0 < n - power := Nat.sub_pos_of_lt lower
  obtain ⟨extra, exponent⟩ : ∃ extra, n - power = extra + 1 := ⟨n - power - 1, by omega⟩
  have powerBound : gap ^ (n - power) ≤ gap := by
    rw [exponent, pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ positive.le gapBound) positive.le).trans_eq (one_mul gap)
  refine ⟨gap, positive, inside, ?_⟩
  dsimp only
  rw [scaled_grid_bias_class_mass_gap]
  have wordBound := scaled_grid_binary_word_total_variation_le n nonzero gap positive inside
  have quotient : gap ^ n / gap ^ power = gap ^ (n - power) := by
    have addPower : n = (n - power) + power := by omega
    rw [show gap ^ n = gap ^ (n - power) * gap ^ power by rw [← pow_add, ← addPower]]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ positive.ne')
  calc
    _ ≤ scale / gap ^ power * (tvFactor * gap ^ n) :=
      mul_le_mul_of_nonneg_left wordBound (div_nonneg nonnegative (by positivity))
    _ = scale * tvFactor * gap ^ (n - power) := by
      rw [← quotient]
      ring
    _ ≤ scale * tvFactor * gap := mul_le_mul_of_nonneg_left powerBound scaledNonnegative
    _ < _ := strict

end GCT.Causality
