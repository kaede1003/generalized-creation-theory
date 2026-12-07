import VerifiedIdent.Entropy.Expectation

namespace VerifiedIdent.Causality.TwoStageFeedback

open VerifiedIdent.Entropy
open scoped BigOperators

abbrev Law (Trial : Type u) [Fintype Trial] :=
  Distribution (Finset.univ : Finset Trial)

noncomputable def bitValue : Bool → ℝ
  | false => 0
  | true => 1

noncomputable def armRate {Trial : Type u} [Fintype Trial] (law : Law Trial)
    (response : Trial → Bool → Bool) (input : Bool) : ℝ :=
  expectation law (fun trial => bitValue (response trial input))

noncomputable def riskGap {Trial : Type u} [Fintype Trial] (law : Law Trial)
    (response : Trial → Bool → Bool) : ℝ :=
  armRate law response true - armRate law response false

noncomputable def composeStages {Trial : Type u}
    (first second : Trial → Bool → Bool) (trial : Trial) (input : Bool) : Bool :=
  second trial (first trial input)

def ResponseMonotone {Trial : Type u} (response : Trial → Bool → Bool) : Prop :=
  ∀ trial, response trial false = true → response trial true = true

variable {Trial : Type u}

private noncomputable def trialGap (response : Trial → Bool → Bool) (trial : Trial) : ℝ :=
  bitValue (response trial true) - bitValue (response trial false)

private theorem riskGap_eq_expectation [Fintype Trial] (law : Law Trial)
    (response : Trial → Bool → Bool) :
    riskGap law response = expectation law (trialGap response) := by
  simp only [riskGap, armRate, expectation, trialGap, mul_sub, Finset.sum_sub_distrib]

theorem compose_gap_eq_expectation [Fintype Trial] (law : Law Trial)
    (first second : Trial → Bool → Bool) :
    riskGap law (composeStages first second) = expectation law (fun trial =>
      (bitValue (first trial true) - bitValue (first trial false)) *
      (bitValue (second trial true) - bitValue (second trial false))) := by
  rw [riskGap_eq_expectation]
  unfold expectation
  refine Finset.sum_congr rfl (fun trial _ => congrArg (law.mass trial * ·) ?_)
  simp only [trialGap, composeStages]
  cases first trial true <;> cases first trial false <;> simp [bitValue, neg_sub]

private theorem trialGap_eq_zero_or_one {response : Trial → Bool → Bool}
    (monotone : ResponseMonotone response) (trial : Trial) :
    trialGap response trial = 0 ∨ trialGap response trial = 1 := by
  cases h : response trial false
  · cases h' : response trial true <;> simp [trialGap, h, h', bitValue]
  · simp [trialGap, h, monotone trial h, bitValue]

private theorem expectation_le_of_pointwise [Fintype Trial] (law : Law Trial)
    {f g : Trial → ℝ} (bound : ∀ trial, f trial ≤ g trial) :
    expectation law f ≤ expectation law g :=
  Finset.sum_le_sum fun trial included =>
    mul_le_mul_of_nonneg_left (bound trial) (law.nonnegative trial included)

theorem riskGap_bounds [Fintype Trial] (law : Law Trial) (first second : Trial → Bool → Bool)
    (firstMono : ResponseMonotone first) (secondMono : ResponseMonotone second) :
    max 0 (riskGap law first + riskGap law second - 1) ≤ riskGap law (composeStages first second) ∧
      riskGap law (composeStages first second) ≤ min (riskGap law first) (riskGap law second) := by
  rw [compose_gap_eq_expectation, riskGap_eq_expectation law first,
    riskGap_eq_expectation law second]
  change
    max 0 (expectation law (trialGap first) + expectation law (trialGap second) - 1) ≤
      expectation law (fun trial => trialGap first trial * trialGap second trial) ∧
    expectation law (fun trial => trialGap first trial * trialGap second trial) ≤
      min (expectation law (trialGap first)) (expectation law (trialGap second))
  have overlap (trial : Trial) :
      0 ≤ trialGap first trial * trialGap second trial ∧
      trialGap first trial + trialGap second trial - 1 ≤
        trialGap first trial * trialGap second trial ∧
      trialGap first trial * trialGap second trial ≤ trialGap first trial ∧
      trialGap first trial * trialGap second trial ≤ trialGap second trial := by
    rcases trialGap_eq_zero_or_one firstMono trial with hFirst | hFirst <;>
      rcases trialGap_eq_zero_or_one secondMono trial with hSecond | hSecond <;>
      norm_num [hFirst, hSecond]
  have zeroExpectation : expectation law (fun _ => 0) = 0 := by
    simp [expectation]
  have jointLowerExpectation :
      expectation law (fun trial => trialGap first trial + trialGap second trial - 1) =
        expectation law (trialGap first) + expectation law (trialGap second) - 1 := by
    simp only [expectation, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, law.normalized]
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · rw [← zeroExpectation]
    exact expectation_le_of_pointwise law (fun trial => (overlap trial).1)
  · rw [← jointLowerExpectation]
    exact expectation_le_of_pointwise law (fun trial => (overlap trial).2.1)
  · exact expectation_le_of_pointwise law (fun trial => (overlap trial).2.2.1)
  · exact expectation_le_of_pointwise law (fun trial => (overlap trial).2.2.2)

end VerifiedIdent.Causality.TwoStageFeedback
