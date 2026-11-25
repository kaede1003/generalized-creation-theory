import GCT.Causality.BinaryWordLaw
import GCT.Entropy.SampleMean

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

noncomputable def binaryPrefixIndicator {reads k : ℕ} (within : k ≤ reads) (word : Fin reads → Bool) : ℝ :=
  if ∀ i : Fin k, word (Fin.castLE within i) = true then 1 else 0

/-- The fraction of sampled words whose first `k` readings are all true. -/
noncomputable def binaryPrefixFrequency {reads k count : ℕ} (within : k ≤ reads)
    (sample : Fin count → (Fin reads → Bool)) : ℝ :=
  sampleMean (binaryPrefixIndicator within) sample

theorem expectation_binary_prefix_indicator_eq_moment {High : Type u} [Fintype High]
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads k : ℕ} (within : k ≤ reads) :
    expectation (mixture prior (binaryWordChannel channel reads)) (binaryPrefixIndicator within) =
      expectation prior (fun state => (channel state).mass true ^ k) := by
  rw [← binary_word_return_all_true_prefix prior channel within]
  unfold expectation binaryPrefixIndicator
  apply Finset.sum_congr rfl
  intro word _
  split <;> simp_all

private theorem indicator_centered_square {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (score : Outcome → ℝ)
    (indicator : ∀ outcome, score outcome = 0 ∨ score outcome = 1) :
    let mean := expectation population score
    expectation population (fun outcome => (score outcome - mean) ^ 2) = mean * (1 - mean) := by
  let mean := expectation population score
  have weighted (outcome : Outcome) :
      population.mass outcome * (score outcome - mean) ^ 2 =
        (1 - 2 * mean) * (population.mass outcome * score outcome) + population.mass outcome * mean ^ 2 := by
    rcases indicator outcome with value | value <;> rw [value] <;> ring
  change (∑ outcome, population.mass outcome * (score outcome - mean) ^ 2) = mean * (1 - mean)
  simp_rw [weighted]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, population.normalized, one_mul]
  change (1 - 2 * mean) * mean + mean ^ 2 = _
  ring

/-- Independent full-word samples give an unbiased estimate of the prefix moment. -/
theorem expectation_binary_prefix_frequency_eq_moment {High : Type u} [Fintype High]
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads k : ℕ} (within : k ≤ reads) (count : ℕ) (positive : 0 < count) :
    expectation (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
      (binaryPrefixFrequency within) = expectation prior (fun state => (channel state).mass true ^ k) := by
  exact (expectation_independent_sample_mean _ count positive (binaryPrefixIndicator within)).trans
    (expectation_binary_prefix_indicator_eq_moment prior channel within)

/-- The variance of the prefix frequency is the one-word indicator variance divided by the sample count. -/
theorem expectation_binary_prefix_frequency_centered_square_eq {High : Type u} [Fintype High]
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads k : ℕ} (within : k ≤ reads) (count : ℕ) (positive : 0 < count) :
    let moment := expectation prior (fun state => (channel state).mass true ^ k)
    expectation (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
      (fun sample => (binaryPrefixFrequency within sample - moment) ^ 2) = moment * (1 - moment) / (count : ℝ) := by
  let population := mixture prior (binaryWordChannel channel reads)
  have bernoulli := indicator_centered_square population (binaryPrefixIndicator within) (by
    intro word
    unfold binaryPrefixIndicator
    split
    · exact Or.inr rfl
    · exact Or.inl rfl)
  have variance := expectation_independent_sample_mean_centered_square population count positive
    (binaryPrefixIndicator within)
  dsimp only at bernoulli
  rw [bernoulli] at variance
  have mean := expectation_binary_prefix_indicator_eq_moment prior channel within
  change expectation population (binaryPrefixIndicator within) = _ at mean
  rw [mean] at variance
  exact variance

theorem expectation_binary_prefix_frequency_centered_square_le {High : Type u} [Fintype High]
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads k : ℕ} (within : k ≤ reads) (count : ℕ) (positive : 0 < count) :
    let moment := expectation prior (fun state => (channel state).mass true ^ k)
    expectation (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
      (fun sample => (binaryPrefixFrequency within sample - moment) ^ 2) ≤ 1 / (4 * (count : ℝ)) := by
  let moment := expectation prior (fun state => (channel state).mass true ^ k)
  change expectation (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
    (fun sample => (binaryPrefixFrequency within sample - moment) ^ 2) ≤ _
  rw [show expectation (independentSamples (mixture prior (binaryWordChannel channel reads)) count)
      (fun sample => (binaryPrefixFrequency within sample - moment) ^ 2) = moment * (1 - moment) / (count : ℝ) from
    expectation_binary_prefix_frequency_centered_square_eq prior channel within count positive]
  have size : (0 : ℝ) < count := by exact_mod_cast positive
  calc
    _ ≤ (1 / 4) / (count : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (moment - 1 / 2)]) size.le
    _ = _ := by rw [div_div]

end GCT.Causality
