import VerifiedIdent.Branching.ObservationLaw
import VerifiedIdent.Causality.BinaryWordLaw

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

variable {High : Type u} [Fintype High]

/-- The biases attained by the high-state rows of a binary channel. -/
noncomputable def binaryBiases (channel : High → BinaryLaw) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun state => (channel state).mass true)

noncomputable def binaryBiasClass (channel : High → BinaryLaw) (state : High) : ↥(binaryBiases channel) := by
  classical
  exact ⟨(channel state).mass true, Finset.mem_image_of_mem _ (Finset.mem_univ state)⟩

theorem binary_bias_class_surjective (channel : High → BinaryLaw) : Function.Surjective (binaryBiasClass channel) := by
  classical
  intro bias
  obtain ⟨state, _, same⟩ := Finset.mem_image.mp bias.property
  exact ⟨state, Subtype.ext same⟩

noncomputable def binaryBiasPrior (channel : High → BinaryLaw)
    (prior : Distribution (Finset.univ : Finset High)) : Distribution (Finset.univ : Finset ↥(binaryBiases channel)) := by
  classical
  exact pushforwardDistribution prior (binaryBiasClass channel) Finset.univ (fun _ _ => Finset.mem_univ _)

theorem binary_bias_prior_mass (channel : High → BinaryLaw) (prior : Distribution (Finset.univ : Finset High))
    (bias : ↥(binaryBiases channel)) :
    (binaryBiasPrior channel prior).mass bias =
      (by classical exact ∑ state, if binaryBiasClass channel state = bias then prior.mass state else 0) := by
  classical
  simp only [binaryBiasPrior, pushforwardDistribution, readingProbability, Finset.sum_filter]

theorem binary_bias_bounds (channel : High → BinaryLaw) (bias : ↥(binaryBiases channel)) :
    0 ≤ bias.val ∧ bias.val ≤ 1 := by
  obtain ⟨state, rfl⟩ := binary_bias_class_surjective channel bias
  have nonnegativeFalse := (channel state).nonnegative false (Finset.mem_univ false)
  rw [binary_law_false_mass] at nonnegativeFalse
  exact ⟨(channel state).nonnegative true (Finset.mem_univ true), sub_nonneg.mp nonnegativeFalse⟩

noncomputable def binaryBiasChannel (channel : High → BinaryLaw) (bias : ↥(binaryBiases channel)) : BinaryLaw :=
  binaryDistribution bias.val (binary_bias_bounds channel bias).1 (binary_bias_bounds channel bias).2

theorem binary_bias_channel_true_mass (channel : High → BinaryLaw) (bias : ↥(binaryBiases channel)) :
    (binaryBiasChannel channel bias).mass true = bias.val := rfl

theorem binary_bias_channel_on_state (channel : High → BinaryLaw) (state : High) :
    binaryBiasChannel channel (binaryBiasClass channel state) = channel state :=
  (binary_law_eq_iff_true_mass _ _).mpr rfl

theorem binary_word_return_eq_bias_class_return (channel : High → BinaryLaw)
    (prior : Distribution (Finset.univ : Finset High)) (reads : ℕ) :
    mixture prior (binaryWordChannel channel reads) =
      mixture (binaryBiasPrior channel prior) (binaryWordChannel (binaryBiasChannel channel) reads) := by
  classical
  apply distribution_eq_of_mass
  funext word
  let payoff (bias : ↥(binaryBiases channel)) := (binaryWordChannel (binaryBiasChannel channel) reads bias).mass word
  change (∑ state, prior.mass state * (binaryWordChannel channel reads state).mass word) =
    ∑ bias, (binaryBiasPrior channel prior).mass bias * payoff bias
  calc
    _ = ∑ state, prior.mass state * payoff (binaryBiasClass channel state) := by
      apply Finset.sum_congr rfl
      intro state _
      simp only [payoff, binaryWordChannel, binary_bias_channel_on_state]
    _ = _ := sum_weighted_by_reading prior (binaryBiasClass channel) payoff Finset.univ (fun _ _ => Finset.mem_univ _)

end VerifiedIdent.Causality
