import GCT.Causality.BinaryPrefixMomentSampling
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.BinaryPrefixMomentSamplingBoundary

open GCT.Branching GCT.Causality GCT.Entropy
open scoped BigOperators

abbrev Sample (count : ℕ) := Fin count → (Fin 1 → Bool)

noncomputable def fair : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

noncomputable def deterministicChannel (state : Bool) : BinaryLaw := pointDistribution state

def repeatWord (count : ℕ) (state : Bool) : Sample count := fun _ _ => state

noncomputable def sharedDrawSamples (count : ℕ) : Distribution (Finset.univ : Finset (Sample count)) :=
  pushforwardDistribution fair (repeatWord count) Finset.univ (fun _ _ => Finset.mem_univ _)

private theorem expectation_shared_draw {count : ℕ} (payoff : Sample count → ℝ) :
    expectation (sharedDrawSamples count) payoff = expectation fair (fun state => payoff (repeatWord count state)) :=
  (sum_weighted_by_reading fair (repeatWord count) payoff Finset.univ (fun _ _ => Finset.mem_univ _)).symm

private theorem deterministic_word_mass (state : Bool) (word : Fin 1 → Bool) :
    (binaryWordChannel deterministicChannel 1 state).mass word = if (fun _ => state) = word then 1 else 0 := by
  have atFirst : (fun _ : Fin 1 => state) = word ↔ word 0 = state := by
    refine ⟨fun same => (congrFun same 0).symm, ?_⟩
    intro same
    funext i
    rw [Subsingleton.elim i 0]
    exact same.symm
  change (∏ i, (pointDistribution state).mass (word i)) = _
  rw [Fin.prod_univ_one]
  simp [pointDistribution, atFirst]

theorem shared_draw_word_marginal {count : ℕ} (index : Fin count) :
    pushforwardDistribution (sharedDrawSamples count) (fun sample => sample index) Finset.univ
      (fun _ _ => Finset.mem_univ _) = mixture fair (binaryWordChannel deterministicChannel 1) := by
  apply distribution_eq_of_mass
  funext word
  change readingProbability (sharedDrawSamples count) (fun sample => sample index) word = _
  rw [sharedDrawSamples, reading_probability_pushforward]
  simp only [readingProbability, Finset.sum_filter, mixture, deterministic_word_mass, Function.comp_apply,
    mul_ite, mul_one, mul_zero]
  rfl

theorem bias_moment_eq_half : expectation fair (fun state => (deterministicChannel state).mass true) = 1 / 2 := by
  norm_num [expectation, Fintype.sum_bool, fair, deterministicChannel, binaryDistribution]

private theorem frequency_on_repeated_state (count : ℕ) (positive : 0 < count) (state : Bool) :
    binaryPrefixFrequency (show 1 ≤ 1 by decide) (repeatWord count state) = if state then 1 else 0 := by
  have nonzero : (count : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  cases state <;>
    simp [binaryPrefixFrequency, sampleMean, binaryPrefixIndicator, repeatWord, Fin.forall_fin_one, nonzero]

theorem shared_draw_prefix_mean (count : ℕ) (positive : 0 < count) :
    expectation (sharedDrawSamples count) (binaryPrefixFrequency (show 1 ≤ 1 by decide)) = 1 / 2 := by
  rw [expectation_shared_draw]
  norm_num [frequency_on_repeated_state count positive, expectation, Fintype.sum_bool, fair, binaryDistribution]

theorem shared_draw_prefix_squared_error (count : ℕ) (positive : 0 < count) :
    expectation (sharedDrawSamples count) (fun sample =>
      (binaryPrefixFrequency (show 1 ≤ 1 by decide) sample - 1 / 2) ^ 2) = 1 / 4 := by
  rw [expectation_shared_draw]
  norm_num [frequency_on_repeated_state count positive, expectation, Fintype.sum_bool, fair, binaryDistribution]

theorem shared_draw_error_exceeds_independent_formula (count : ℕ) (multiple : 2 ≤ count) :
    (1 / 4 : ℝ) / (count : ℝ) < expectation (sharedDrawSamples count) (fun sample =>
      (binaryPrefixFrequency (show 1 ≤ 1 by decide) sample - 1 / 2) ^ 2) := by
  rw [shared_draw_prefix_squared_error count (by omega)]
  have lower : (2 : ℝ) ≤ count := by exact_mod_cast multiple
  apply (div_lt_iff₀ (by linarith : (0 : ℝ) < count)).mpr
  linarith

theorem shared_draw_error_exceeds_independent_samples (count : ℕ) (multiple : 2 ≤ count) :
    expectation (independentSamples (mixture fair (binaryWordChannel deterministicChannel 1)) count)
        (fun sample => (binaryPrefixFrequency (show 1 ≤ 1 by decide) sample - 1 / 2) ^ 2) <
      expectation (sharedDrawSamples count)
        (fun sample => (binaryPrefixFrequency (show 1 ≤ 1 by decide) sample - 1 / 2) ^ 2) := by
  have independent := expectation_binary_prefix_frequency_centered_square_eq fair deterministicChannel
    (show 1 ≤ 1 by decide) count (by omega)
  dsimp only at independent
  rw [show expectation fair (fun state => (deterministicChannel state).mass true ^ 1) = 1 / 2 by
    simpa only [pow_one] using bias_moment_eq_half] at independent
  norm_num at independent
  rw [independent]
  exact shared_draw_error_exceeds_independent_formula count multiple

end GCT.Examples.BinaryPrefixMomentSamplingBoundary
