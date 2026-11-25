import GCT.Causality.BinaryPrefixMomentConfidence
import Examples.BinaryPrefixMomentSamplingBoundary

namespace GCT.Examples.BinaryPrefixMomentConfidenceBoundary

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.BinaryPrefixMomentSamplingBoundary
  (Sample fair deterministicChannel repeatWord sharedDrawSamples bias_moment_eq_half)
open scoped BigOperators

private theorem repeated_frequency (count : ℕ) (positive : 0 < count) (state : Bool) :
    binaryPrefixFrequency (show 1 ≤ 1 by decide) (repeatWord count state) = if state then 1 else 0 := by
  have nonzero : (count : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  cases state <;>
    simp [binaryPrefixFrequency, sampleMean, binaryPrefixIndicator, repeatWord, Fin.forall_fin_one, nonzero]

private theorem shared_repeat_fails (state : Bool) :
    ¬ allBinaryPrefixMomentsWithin fair deterministicChannel 1 (show 1 ≤ 1 by decide) (1 / 4)
      (repeatWord 16 state) := by
  intro succeeds
  have first : |binaryPrefixFrequency (show 1 ≤ 1 by decide) (repeatWord 16 state) -
      expectation fair (fun s => (deterministicChannel s).mass true ^ 1)| ≤ 1 / 4 :=
    succeeds ⟨0, Nat.zero_lt_one⟩
  have error : |binaryPrefixFrequency (show 1 ≤ 1 by decide) (repeatWord 16 state) -
      expectation fair (fun s => (deterministicChannel s).mass true ^ 1)| = 1 / 2 := by
    rw [repeated_frequency 16 (by decide),
      show expectation fair (fun s => (deterministicChannel s).mass true ^ 1) = 1 / 2 by
        simpa only [pow_one] using bias_moment_eq_half]
    cases state <;> norm_num [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (by norm_num : ¬ (1 / 2 : ℝ) ≤ 1 / 4) (error ▸ first)

theorem shared_draw_joint_confidence_zero :
    predicateProbability (sharedDrawSamples 16)
      (allBinaryPrefixMomentsWithin fair deterministicChannel 1 (show 1 ≤ 1 by decide) (1 / 4)) = 0 := by
  classical
  let event : Sample 16 → Prop :=
    allBinaryPrefixMomentsWithin fair deterministicChannel 1 (show 1 ≤ 1 by decide) (1 / 4)
  let score (sample : Sample 16) : ℝ := if event sample then 1 else 0
  change predicateProbability (sharedDrawSamples 16) event = 0
  calc
    _ = expectation (sharedDrawSamples 16) score := by
      rw [predicate_probability_eq_sum_ite, expectation]
      apply Finset.sum_congr rfl
      intro sample _
      by_cases succeeds : event sample <;> simp [score, succeeds]
    _ = ∑ state, fair.mass state * score (repeatWord 16 state) :=
      (sum_weighted_by_reading fair (repeatWord 16) score Finset.univ (fun _ _ => Finset.mem_univ _)).symm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro state _
      have fails : ¬ event (repeatWord 16 state) := shared_repeat_fails state
      simp [score, fails]

theorem independent_joint_confidence_at_least_three_quarters :
    (3 / 4 : ℝ) ≤ predicateProbability (independentSamples (mixture fair (binaryWordChannel deterministicChannel 1)) 16)
      (allBinaryPrefixMomentsWithin fair deterministicChannel 1 (show 1 ≤ 1 by decide) (1 / 4)) := by
  have confidence := predicate_probability_all_binary_prefix_moments_within_ge fair deterministicChannel
    1 (show 1 ≤ 1 by decide) 16 (by decide) (1 / 4) (by norm_num)
  have scalar : (1 : ℝ) - ((1 : ℕ) : ℝ) / (4 * ((16 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ 2)) = 3 / 4 := by norm_num
  rwa [scalar] at confidence

end GCT.Examples.BinaryPrefixMomentConfidenceBoundary
