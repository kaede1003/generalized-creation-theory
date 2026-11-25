import GCT.Causality.BinaryPrefixMomentSampling
import GCT.Entropy.FiniteChebyshev

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

variable {High : Type u} [Fintype High]

/-- The nonconstant prefix moments through `degrees` all meet the error tolerance. -/
def allBinaryPrefixMomentsWithin (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads count : ℕ} (degrees : ℕ) (within : degrees ≤ reads) (tolerance : ℝ)
    (sample : Fin count → (Fin reads → Bool)) : Prop :=
  ∀ index : Fin degrees,
    |binaryPrefixFrequency (k := index.val + 1) (Nat.le_trans (Nat.succ_le_of_lt index.isLt) within) sample -
      expectation prior (fun state => (channel state).mass true ^ (index.val + 1))| ≤ tolerance

theorem predicate_probability_binary_prefix_moment_error_le
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads k : ℕ} (within : k ≤ reads) (count : ℕ) (positive : 0 < count)
    (tolerance : ℝ) (tolerancePositive : 0 < tolerance) :
    predicateProbability (independentSamples (mixture prior (binaryWordChannel channel reads)) count) (fun sample =>
      tolerance < |binaryPrefixFrequency within sample - expectation prior (fun state => (channel state).mass true ^ k)|) ≤
      1 / (4 * (count : ℝ) * tolerance ^ 2) := by
  let sampling := independentSamples (mixture prior (binaryWordChannel channel reads)) count
  let moment := expectation prior (fun state => (channel state).mass true ^ k)
  calc
    _ ≤ expectation sampling (fun sample => (binaryPrefixFrequency within sample - moment) ^ 2) / tolerance ^ 2 :=
      predicate_probability_abs_gt_le_centered_square_div sampling (binaryPrefixFrequency within) moment tolerance
        tolerancePositive
    _ ≤ (1 / (4 * (count : ℝ))) / tolerance ^ 2 :=
      div_le_div_of_nonneg_right
        (expectation_binary_prefix_frequency_centered_square_le prior channel within count positive) (sq_nonneg _)
    _ = _ := by rw [div_div]

/-- A single event controls all the requested prefix moments of the same batch.
No independence between estimates of different orders is needed for the union bound. -/
theorem predicate_probability_all_binary_prefix_moments_within_ge
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads : ℕ} (degrees : ℕ) (within : degrees ≤ reads) (count : ℕ) (positive : 0 < count)
    (tolerance : ℝ) (tolerancePositive : 0 < tolerance) :
    1 - (degrees : ℝ) / (4 * (count : ℝ) * tolerance ^ 2) ≤
      predicateProbability (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
        (allBinaryPrefixMomentsWithin prior channel degrees within tolerance) := by
  let sampling := independentSamples (mixture prior (binaryWordChannel channel reads)) count
  let good (index : Fin degrees) (sample : Fin count → (Fin reads → Bool)) : Prop :=
    |binaryPrefixFrequency (k := index.val + 1) (Nat.le_trans (Nat.succ_le_of_lt index.isLt) within) sample -
      expectation prior (fun state => (channel state).mass true ^ (index.val + 1))| ≤ tolerance
  have tail (index : Fin degrees) : predicateProbability sampling (fun sample => ¬ good index sample) ≤
      1 / (4 * (count : ℝ) * tolerance ^ 2) := by
    simpa only [good, not_le] using predicate_probability_binary_prefix_moment_error_le prior channel
      (Nat.le_trans (Nat.succ_le_of_lt index.isLt) within) count positive tolerance tolerancePositive
  have unionBound : (∑ index : Fin degrees, predicateProbability sampling (fun sample => ¬ good index sample)) ≤
      (degrees : ℝ) / (4 * (count : ℝ) * tolerance ^ 2) := by
    calc
      _ ≤ ∑ _ : Fin degrees, (1 / (4 * (count : ℝ) * tolerance ^ 2) : ℝ) :=
        Finset.sum_le_sum (fun index _ => tail index)
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  exact (sub_le_sub_left unionBound 1).trans (predicate_probability_forall_ge_one_sub_sum_complement sampling good)

end GCT.Causality
