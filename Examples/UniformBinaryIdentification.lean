import VerifiedIdent.Causality.UniformBinaryIdentification

namespace VerifiedIdent.Examples.UniformBinaryIdentification

open VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

private def IdentifiesBiasPriors (cap reads : ℕ) : Prop :=
  ∀ {Left Right : Type} [Fintype Left] [Fintype Right]
    (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (leftPrior : Distribution (Finset.univ : Finset Left)) (rightPrior : Distribution (Finset.univ : Finset Right)),
    (binaryBiases first).card ≤ cap → (binaryBiases second).card ≤ cap →
    mixture leftPrior (binaryWordChannel first reads) = mixture rightPrior (binaryWordChannel second reads) →
    binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second) leftPrior =
      binaryBiasPriorOn second (commonBinaryBiases first second)
        (right_binary_biases_subset_common first second) rightPrior

theorem singleton_uniform_threshold (reads : ℕ) : IdentifiesBiasPriors 1 reads ↔ 1 ≤ reads := by
  unfold IdentifiesBiasPriors
  rw [uniform_binary_bias_identification_iff]
  omega

theorem three_bias_uniform_threshold (reads : ℕ) : IdentifiesBiasPriors 3 reads ↔ 5 ≤ reads := by
  unfold IdentifiesBiasPriors
  rw [uniform_binary_bias_identification_iff]
  omega

theorem singleton_models_agree_at_zero_reads :
    mixture (evenBinaryPrior 0) (binaryWordChannel (evenBinaryChannel 0) 0) =
      mixture (oddBinaryPrior 0) (binaryWordChannel (oddBinaryChannel 0) 0) :=
  interleaved_binary_word_returns_agree 0 0 (by decide)

theorem singleton_models_differ_at_one_read :
    mixture (evenBinaryPrior 0) (binaryWordChannel (evenBinaryChannel 0) 1) ≠
      mixture (oddBinaryPrior 0) (binaryWordChannel (oddBinaryChannel 0) 1) :=
  interleaved_binary_word_returns_differ 0

theorem three_bias_models_agree_through_four_reads (reads : ℕ) (within : reads ≤ 4) :
    mixture (evenBinaryPrior 2) (binaryWordChannel (evenBinaryChannel 2) reads) =
      mixture (oddBinaryPrior 2) (binaryWordChannel (oddBinaryChannel 2) reads) :=
  interleaved_binary_word_returns_agree 2 reads (by omega)

theorem three_bias_models_differ_at_five_reads :
    mixture (evenBinaryPrior 2) (binaryWordChannel (evenBinaryChannel 2) 5) ≠
      mixture (oddBinaryPrior 2) (binaryWordChannel (oddBinaryChannel 2) 5) :=
  interleaved_binary_word_returns_differ 2

theorem three_bias_fifth_moments :
    expectation (evenBinaryPrior 2) (fun state => (evenBinaryChannel 2 state).mass true ^ 5) = 68 / 625 ∧
      expectation (oddBinaryPrior 2) (fun state => (oddBinaryChannel 2 state).mass true ^ 5) = 139 / 1250 := by
  change (∑ state : Fin 3, (evenBinaryPrior 2).mass state * (evenBinaryChannel 2 state).mass true ^ 5) = _ ∧
    (∑ state : Fin 3, (oddBinaryPrior 2).mass state * (oddBinaryChannel 2 state).mass true ^ 5) = _
  have normalizer : interleavedBinaryNormalizer 2 = 16 := by
    change (∑ state : Fin 3, (Nat.choose 5 (2 * state.val) : ℝ)) = 16
    norm_num [Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, Nat.choose]
  norm_num [Fin.sum_univ_three, evenBinaryPrior, oddBinaryPrior, normalizer, evenBinaryChannel,
    oddBinaryChannel, binaryDistribution, Fin.coe_ofNat_eq_mod, Nat.choose]

theorem three_bias_five_true_probabilities :
    (mixture (evenBinaryPrior 2) (binaryWordChannel (evenBinaryChannel 2) 5)).mass (fun _ => true) = 68 / 625 ∧
      (mixture (oddBinaryPrior 2) (binaryWordChannel (oddBinaryChannel 2) 5)).mass (fun _ => true) = 139 / 1250 := by
  simpa only [mixture, expectation, binary_word_channel_all_true] using three_bias_fifth_moments

theorem three_bias_five_true_gap :
    (mixture (oddBinaryPrior 2) (binaryWordChannel (oddBinaryChannel 2) 5)).mass (fun _ => true) -
      (mixture (evenBinaryPrior 2) (binaryWordChannel (evenBinaryChannel 2) 5)).mass (fun _ => true) = 3 / 1250 := by
  rw [three_bias_five_true_probabilities.2, three_bias_five_true_probabilities.1]
  norm_num

end VerifiedIdent.Examples.UniformBinaryIdentification
