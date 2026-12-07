import VerifiedIdent.Causality.BinaryBiasClasses
import VerifiedIdent.Causality.BinaryWordIdentification
import VerifiedIdent.Branching.SurjectivePushforward

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy

variable {High : Type u} [Fintype High]

theorem binary_word_return_eq_of_same_bias_prior (channel : High → BinaryLaw) (reads : ℕ)
    (first second : Distribution (Finset.univ : Finset High))
    (same : binaryBiasPrior channel first = binaryBiasPrior channel second) :
    mixture first (binaryWordChannel channel reads) = mixture second (binaryWordChannel channel reads) := by
  rw [binary_word_return_eq_bias_class_return channel first reads,
    binary_word_return_eq_bias_class_return channel second reads, same]

/-- The full word law identifies the distribution of the attained biases exactly at the
same read threshold as an injective Bernoulli channel on the bias classes. -/
theorem binary_word_return_identifies_bias_prior_iff (channel : High → BinaryLaw) (reads : ℕ) :
    (∀ first second : Distribution (Finset.univ : Finset High),
      mixture first (binaryWordChannel channel reads) = mixture second (binaryWordChannel channel reads) →
        binaryBiasPrior channel first = binaryBiasPrior channel second) ↔
      (binaryBiases channel).card ≤ reads + 1 := by
  classical
  have classBiasesDistinct : Function.Injective (fun bias => (binaryBiasChannel channel bias).mass true) := by
    intro first second same
    apply Subtype.ext
    simpa only [binary_bias_channel_true_mass] using same
  have classThreshold := binary_word_return_injective_iff (binaryBiasChannel channel) reads
  rw [Fintype.card_coe] at classThreshold
  constructor
  · intro identifies
    have onto : Function.Surjective (binaryBiasPrior channel) :=
      pushforward_distribution_surjective _ (binary_bias_class_surjective channel)
    apply (classThreshold.mp ?_).2
    intro firstClass secondClass sameReturn
    obtain ⟨first, rfl⟩ := onto firstClass
    obtain ⟨second, rfl⟩ := onto secondClass
    apply identifies first second
    rw [binary_word_return_eq_bias_class_return channel first reads,
      binary_word_return_eq_bias_class_return channel second reads]
    exact sameReturn
  · intro enough first second sameReturn
    have classIdentifies := classThreshold.mpr ⟨classBiasesDistinct, enough⟩
    exact classIdentifies ((binary_word_return_eq_bias_class_return channel first reads).symm.trans
      (sameReturn.trans (binary_word_return_eq_bias_class_return channel second reads)))

theorem binary_word_return_eq_iff_bias_prior (channel : High → BinaryLaw) (reads : ℕ)
    (enough : (binaryBiases channel).card ≤ reads + 1)
    (first second : Distribution (Finset.univ : Finset High)) :
    mixture first (binaryWordChannel channel reads) = mixture second (binaryWordChannel channel reads) ↔
      binaryBiasPrior channel first = binaryBiasPrior channel second :=
  ⟨(binary_word_return_identifies_bias_prior_iff channel reads).mpr enough first second,
    binary_word_return_eq_of_same_bias_prior channel reads first second⟩

end VerifiedIdent.Causality
