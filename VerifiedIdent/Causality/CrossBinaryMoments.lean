import VerifiedIdent.Causality.BinaryWordReturn
import VerifiedIdent.Causality.CommonBinaryBias

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy

private theorem expectation_binary_bias_prior_on {State : Type u} [Fintype State]
    (channel : State → BinaryLaw) (biases : Finset ℝ) (included : binaryBiases channel ⊆ biases)
    (prior : Distribution (Finset.univ : Finset State)) (payoff : ↥biases → ℝ) :
    expectation (binaryBiasPriorOn channel biases included prior) payoff =
      expectation prior (payoff ∘ binaryBiasOn channel biases included) := by
  classical
  exact (sum_weighted_by_reading prior (binaryBiasOn channel biases included) payoff Finset.univ
    (fun _ _ => Finset.mem_univ _)).symm

/-- Two binary channels give the same word law exactly when their prior-weighted bias
moments agree through the word length. -/
theorem binary_word_return_eq_iff_cross_moments {Left : Type u} [Fintype Left] {Right : Type v} [Fintype Right]
    (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (leftPrior : Distribution (Finset.univ : Finset Left)) (rightPrior : Distribution (Finset.univ : Finset Right))
    (reads : ℕ) :
    mixture leftPrior (binaryWordChannel first reads) = mixture rightPrior (binaryWordChannel second reads) ↔
      ∀ k : ℕ, k ≤ reads → expectation leftPrior (fun state => (first state).mass true ^ k) =
        expectation rightPrior (fun state => (second state).mass true ^ k) := by
  rw [left_binary_word_return_eq_common first second leftPrior reads,
    right_binary_word_return_eq_common first second rightPrior reads, binary_word_return_eq_iff_moments]
  simp only [common_binary_bias_channel_true_mass, expectation_binary_bias_prior_on]
  rfl

end VerifiedIdent.Causality
