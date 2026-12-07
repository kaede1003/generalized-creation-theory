import VerifiedIdent.Causality.BinaryWordLaw
import VerifiedIdent.Causality.BinaryWordPolynomial
import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

/-- For a fixed binary channel, the law of a word of conditionally independent reads
of one hidden state and the corresponding initial sequence of bias moments determine
each other. The zeroth moment is the total mass, including for the empty word. -/
theorem binary_word_return_eq_iff_moments {High : Type u} [Fintype High]
    (first second : Distribution (Finset.univ : Finset High))
    (channel : High → BinaryLaw) (reads : ℕ) :
    mixture first (binaryWordChannel channel reads) = mixture second (binaryWordChannel channel reads) ↔
      ∀ k : ℕ, k ≤ reads → expectation first (fun state => (channel state).mass true ^ k) =
        expectation second (fun state => (channel state).mass true ^ k) := by
  classical
  constructor
  · intro same k bounded
    rw [← binary_word_return_all_true_prefix first channel bounded,
      ← binary_word_return_all_true_prefix second channel bounded, same]
  · intro moments
    apply distribution_eq_of_mass
    funext word
    obtain ⟨coefficient, rowMass⟩ := binary_word_mass_eq_sum_powers word
    have massInMoments (prior : Distribution (Finset.univ : Finset High)) :
        (mixture prior (binaryWordChannel channel reads)).mass word =
          ∑ k ∈ Finset.range (reads + 1), coefficient k *
            expectation prior (fun state => (channel state).mass true ^ k) := by
      change (∑ state, prior.mass state * (binaryWordChannel channel reads state).mass word) = _
      simp_rw [binary_word_channel_mass, rowMass, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [expectation, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro state _
      ring
    rw [massInMoments first, massInMoments second]
    apply Finset.sum_congr rfl
    intro k inRange
    rw [moments k (Nat.lt_succ_iff.mp (Finset.mem_range.mp inRange))]

end VerifiedIdent.Causality
