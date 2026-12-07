import VerifiedIdent.Causality.BinaryBiasClasses
import VerifiedIdent.Causality.BinaryWordPushforward

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

variable {High : Type u} [Fintype High]

noncomputable def binaryBiasOn (channel : High → BinaryLaw) (biases : Finset ℝ)
    (included : binaryBiases channel ⊆ biases) (state : High) : ↥biases :=
  ⟨(binaryBiasClass channel state).val, included (binaryBiasClass channel state).property⟩

noncomputable def binaryBiasPriorOn (channel : High → BinaryLaw) (biases : Finset ℝ)
    (included : binaryBiases channel ⊆ biases) (prior : Distribution (Finset.univ : Finset High)) :
    Distribution (Finset.univ : Finset ↥biases) := by
  classical
  exact pushforwardDistribution prior (binaryBiasOn channel biases included) Finset.univ (fun _ _ => Finset.mem_univ _)

theorem binary_bias_prior_on_mass (channel : High → BinaryLaw) (biases : Finset ℝ)
    (included : binaryBiases channel ⊆ biases) (prior : Distribution (Finset.univ : Finset High)) (bias : ↥biases) :
    (binaryBiasPriorOn channel biases included prior).mass bias =
      (by classical exact ∑ state, if binaryBiasOn channel biases included state = bias then prior.mass state else 0) := by
  classical
  simp only [binaryBiasPriorOn, pushforwardDistribution, readingProbability, Finset.sum_filter]

private theorem attained_bias_bounds (channel : High → BinaryLaw) (bias : ℝ) (attained : bias ∈ binaryBiases channel) :
    0 ≤ bias ∧ bias ≤ 1 := by
  let law := binaryBiasChannel channel ⟨bias, attained⟩
  have trueMass : law.mass true = bias := rfl
  have nonnegativeTrue := law.nonnegative true (Finset.mem_univ true)
  have nonnegativeFalse := law.nonnegative false (Finset.mem_univ false)
  rw [trueMass] at nonnegativeTrue
  rw [binary_law_false_mass, trueMass] at nonnegativeFalse
  exact ⟨nonnegativeTrue, sub_nonneg.mp nonnegativeFalse⟩

variable {Left : Type v} {Right : Type w} [Fintype Left] [Fintype Right]

/-- The bias values attained by at least one of the two channels. -/
noncomputable def commonBinaryBiases (first : Left → BinaryLaw) (second : Right → BinaryLaw) : Finset ℝ := by
  classical
  exact binaryBiases first ∪ binaryBiases second

theorem left_binary_biases_subset_common (first : Left → BinaryLaw) (second : Right → BinaryLaw) :
    binaryBiases first ⊆ commonBinaryBiases first second := by
  classical
  intro bias attained
  exact Finset.mem_union_left _ attained

theorem right_binary_biases_subset_common (first : Left → BinaryLaw) (second : Right → BinaryLaw) :
    binaryBiases second ⊆ commonBinaryBiases first second := by
  classical
  intro bias attained
  exact Finset.mem_union_right _ attained

private theorem common_bias_bounds (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (bias : ↥(commonBinaryBiases first second)) : 0 ≤ bias.val ∧ bias.val ≤ 1 := by
  classical
  have attained : bias.val ∈ binaryBiases first ∪ binaryBiases second := bias.property
  rcases Finset.mem_union.mp attained with onLeft | onRight
  · exact attained_bias_bounds first bias.val onLeft
  · exact attained_bias_bounds second bias.val onRight

noncomputable def commonBinaryBiasChannel (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (bias : ↥(commonBinaryBiases first second)) : BinaryLaw :=
  binaryDistribution bias.val (common_bias_bounds first second bias).1 (common_bias_bounds first second bias).2

theorem common_binary_bias_channel_true_mass (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (bias : ↥(commonBinaryBiases first second)) : (commonBinaryBiasChannel first second bias).mass true = bias.val :=
  rfl

private theorem binary_word_return_eq_common (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (channel : High → BinaryLaw) (included : binaryBiases channel ⊆ commonBinaryBiases first second)
    (prior : Distribution (Finset.univ : Finset High)) (reads : ℕ) :
    mixture prior (binaryWordChannel channel reads) =
      mixture (binaryBiasPriorOn channel (commonBinaryBiases first second) included prior)
        (binaryWordChannel (commonBinaryBiasChannel first second) reads) := by
  classical
  let read := binaryBiasOn channel (commonBinaryBiases first second) included
  have sameChannel : commonBinaryBiasChannel first second ∘ read = channel := by
    funext state
    exact (binary_law_eq_iff_true_mass _ _).mpr rfl
  simpa only [sameChannel] using
    binary_word_return_eq_pushforward prior read (commonBinaryBiasChannel first second) reads

theorem left_binary_word_return_eq_common (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (prior : Distribution (Finset.univ : Finset Left)) (reads : ℕ) :
    mixture prior (binaryWordChannel first reads) =
      mixture (binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second) prior)
        (binaryWordChannel (commonBinaryBiasChannel first second) reads) :=
  binary_word_return_eq_common first second first (left_binary_biases_subset_common first second) prior reads

theorem right_binary_word_return_eq_common (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (prior : Distribution (Finset.univ : Finset Right)) (reads : ℕ) :
    mixture prior (binaryWordChannel second reads) =
      mixture (binaryBiasPriorOn second (commonBinaryBiases first second) (right_binary_biases_subset_common first second) prior)
        (binaryWordChannel (commonBinaryBiasChannel first second) reads) :=
  binary_word_return_eq_common first second second (right_binary_biases_subset_common first second) prior reads

end VerifiedIdent.Causality
