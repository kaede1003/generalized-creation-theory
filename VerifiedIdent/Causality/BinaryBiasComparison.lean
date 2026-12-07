import VerifiedIdent.Causality.CommonBinaryBias
import VerifiedIdent.Causality.BinaryWordIdentification

namespace VerifiedIdent.Causality

open VerifiedIdent.Entropy

variable {Left : Type u} [Fintype Left] {Right : Type v} [Fintype Right]

theorem common_binary_biases_card_le (first : Left → BinaryLaw) (second : Right → BinaryLaw) :
    (commonBinaryBiases first second).card ≤ (binaryBiases first).card + (binaryBiases second).card := by
  classical
  exact Finset.card_union_le _ _

/-- Equality of the pooled bias priors on a common support preserves every finite word law. -/
theorem binary_word_return_eq_of_same_common_bias_prior (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (leftPrior : Distribution (Finset.univ : Finset Left)) (rightPrior : Distribution (Finset.univ : Finset Right))
    (reads : ℕ)
    (same : binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second)
        leftPrior =
      binaryBiasPriorOn second (commonBinaryBiases first second) (right_binary_biases_subset_common first second)
        rightPrior) :
    mixture leftPrior (binaryWordChannel first reads) = mixture rightPrior (binaryWordChannel second reads) := by
  rw [left_binary_word_return_eq_common first second leftPrior reads,
    right_binary_word_return_eq_common first second rightPrior reads, same]

/-- A word law recovers the pooled bias prior once it supplies as many moments as
there are distinct available biases across the two channels. -/
theorem binary_word_return_eq_iff_common_bias_prior (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (leftPrior : Distribution (Finset.univ : Finset Left)) (rightPrior : Distribution (Finset.univ : Finset Right))
    (reads : ℕ) (enough : (commonBinaryBiases first second).card ≤ reads + 1) :
    mixture leftPrior (binaryWordChannel first reads) = mixture rightPrior (binaryWordChannel second reads) ↔
      binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second)
          leftPrior =
        binaryBiasPriorOn second (commonBinaryBiases first second) (right_binary_biases_subset_common first second)
          rightPrior := by
  have distinct : Function.Injective (fun bias => (commonBinaryBiasChannel first second bias).mass true) := by
    intro leftBias rightBias same
    apply Subtype.ext
    simpa only [common_binary_bias_channel_true_mass] using same
  have identifies := (binary_word_return_injective_iff (commonBinaryBiasChannel first second) reads).mpr
    ⟨distinct, by simpa only [Fintype.card_coe] using enough⟩
  refine ⟨?_, binary_word_return_eq_of_same_common_bias_prior first second leftPrior rightPrior reads⟩
  intro sameReturn
  exact identifies ((left_binary_word_return_eq_common first second leftPrior reads).symm.trans
    (sameReturn.trans (right_binary_word_return_eq_common first second rightPrior reads)))

end VerifiedIdent.Causality
