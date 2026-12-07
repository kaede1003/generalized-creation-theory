import VerifiedIdent.Causality.TwoStageFeedback
import VerifiedIdent.Causality.BinaryPairReturn

namespace VerifiedIdent.Causality.TwoStageFeedback

open VerifiedIdent.Entropy
open scoped BigOperators

/-- The responder flags of the two stages, followed by their constant fallback outputs. -/
abbrev TrialBits := (Bool × Bool) × (Bool × Bool)

private noncomputable def responders (p q r : ℝ)
    (low : max 0 (p + q - 1) ≤ r) (high : r ≤ min p q) : BinaryPairLaw where
  mass
    | (false, false) => 1 - p - q + r
    | (false, true) => q - r
    | (true, false) => p - r
    | (true, true) => r
  nonnegative := by
    obtain ⟨hr, hboth⟩ := max_le_iff.mp low
    obtain ⟨hp, hq⟩ := le_min_iff.mp high
    rintro ⟨i, j⟩ _
    cases i <;> cases j <;> dsimp <;> linarith
  normalized := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    ring

private noncomputable def trialLaw (flags fallbacks : BinaryPairLaw) : Law TrialBits where
  mass t := flags.mass t.1 * fallbacks.mass t.2
  nonnegative t _ := mul_nonneg (flags.nonnegative _ (Finset.mem_univ _))
    (fallbacks.nonnegative _ (Finset.mem_univ _))
  normalized := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fallbacks.normalized, mul_one]
    exact flags.normalized

private def firstStage (t : TrialBits) (input : Bool) : Bool := if t.1.1 then input else t.2.1

private def secondStage (t : TrialBits) (input : Bool) : Bool := if t.1.2 then input else t.2.2

/-- The conditional probability of a true constant output realizes the baseline on nonresponders. -/
private theorem exists_fallback (base gap : ℝ) (hbase : 0 ≤ base) (hroom : base ≤ 1 - gap) :
    ∃ law : BinaryLaw, (1 - gap) * law.mass true = base := by
  by_cases hall : 1 - gap = 0
  · have zeroBase : base = 0 := by linarith
    exact ⟨binaryDistribution 0 (by norm_num) (by norm_num), by rw [hall, zero_mul, zeroBase]⟩
  · have room : 0 < 1 - gap := lt_of_le_of_ne (hbase.trans hroom) (Ne.symm hall)
    refine ⟨binaryDistribution (base / (1 - gap)) (div_nonneg hbase room.le)
      ((div_le_one room).mpr hroom), ?_⟩
    change (1 - gap) * (base / (1 - gap)) = base
    field_simp

private theorem realized_rates (p q r : ℝ) (low : max 0 (p + q - 1) ≤ r)
    (high : r ≤ min p q) (left right : BinaryLaw) :
    let law := trialLaw (responders p q r low high) (independentBinaryPair left right)
    armRate law firstStage false = (1 - p) * left.mass true ∧
    armRate law firstStage true = (1 - p) * left.mass true + p ∧
    armRate law secondStage false = (1 - q) * right.mass true ∧
    armRate law secondStage true = (1 - q) * right.mass true + q ∧
    riskGap law (composeStages firstStage secondStage) = r := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [riskGap, armRate, expectation, composeStages, firstStage, secondStage, bitValue,
      trialLaw, responders, independentBinaryPair, Fintype.sum_prod_type, Fintype.sum_bool,
      binary_law_false_mass] <;> ring

/-- Every feasible overlap is attained on a common finite population with all four arms fixed. -/
theorem exists_exact_arm_rates (a₀ a₁ b₀ b₁ r : ℝ)
    (ha₀ : 0 ≤ a₀) (_ha : a₀ ≤ a₁) (ha₁ : a₁ ≤ 1)
    (hb₀ : 0 ≤ b₀) (_hb : b₀ ≤ b₁) (hb₁ : b₁ ≤ 1)
    (low : max 0 ((a₁ - a₀) + (b₁ - b₀) - 1) ≤ r)
    (high : r ≤ min (a₁ - a₀) (b₁ - b₀)) :
    ∃ law : Law TrialBits, ∃ first second : TrialBits → Bool → Bool,
      ResponseMonotone first ∧ ResponseMonotone second ∧
      armRate law first false = a₀ ∧ armRate law first true = a₁ ∧
      armRate law second false = b₀ ∧ armRate law second true = b₁ ∧
      riskGap law (composeStages first second) = r := by
  obtain ⟨left, hleft⟩ := exists_fallback a₀ (a₁ - a₀) ha₀ (by linarith)
  obtain ⟨right, hright⟩ := exists_fallback b₀ (b₁ - b₀) hb₀ (by linarith)
  refine ⟨trialLaw (responders _ _ r low high) (independentBinaryPair left right),
    firstStage, secondStage, ?_, ?_, ?_⟩
  · intro t
    cases h : t.1.1 <;> simp [firstStage, h]
  · intro t
    cases h : t.1.2 <;> simp [secondStage, h]
  · obtain ⟨hf₀, hf₁, hg₀, hg₁, hr⟩ := realized_rates _ _ r low high left right
    rw [hleft] at hf₀ hf₁
    rw [hright] at hg₀ hg₁
    exact ⟨hf₀, by simpa using hf₁, hg₀, by simpa using hg₁, hr⟩

end VerifiedIdent.Causality.TwoStageFeedback
