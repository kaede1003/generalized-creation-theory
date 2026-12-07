import VerifiedIdent.Causality.BinaryBiasComparison
import VerifiedIdent.Causality.CrossBinaryMoments
import VerifiedIdent.Causality.InterleavedBinaryMixtures

namespace VerifiedIdent.Causality

open VerifiedIdent.Entropy
open scoped BigOperators

private theorem bias_prior_mass_of_absent {High : Type u} [Fintype High] (channel : High → BinaryLaw)
    (biases : Finset ℝ) (included : binaryBiases channel ⊆ biases)
    (prior : Distribution (Finset.univ : Finset High)) (bias : ↥biases) (absent : bias.val ∉ binaryBiases channel) :
    (binaryBiasPriorOn channel biases included prior).mass bias = 0 := by
  classical
  rw [binary_bias_prior_on_mass]
  apply Finset.sum_eq_zero
  intro state _
  have differs : binaryBiasOn channel biases included state ≠ bias := by
    intro equal
    have values : (binaryBiasClass channel state).val = bias.val := congrArg Subtype.val equal
    exact absent (values ▸ (binaryBiasClass channel state).property)
  rw [if_neg differs]

private theorem common_bias_priors_ne_of_disjoint {Left : Type u} [Fintype Left] {Right : Type v} [Fintype Right]
    (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (leftPrior : Distribution (Finset.univ : Finset Left)) (rightPrior : Distribution (Finset.univ : Finset Right))
    (disjoint : Disjoint (binaryBiases first) (binaryBiases second)) :
    binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second) leftPrior ≠
      binaryBiasPriorOn second (commonBinaryBiases first second) (right_binary_biases_subset_common first second) rightPrior := by
  classical
  let left := binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second) leftPrior
  let right := binaryBiasPriorOn second (commonBinaryBiases first second) (right_binary_biases_subset_common first second) rightPrior
  intro same
  change left = right at same
  have massZero (bias : ↥(commonBinaryBiases first second)) : left.mass bias = 0 := by
    by_cases onLeft : bias.val ∈ binaryBiases first
    · have absentRight := Finset.disjoint_left.mp disjoint onLeft
      rw [same]
      exact bias_prior_mass_of_absent second _ _ rightPrior bias absentRight
    · exact bias_prior_mass_of_absent first _ _ leftPrior bias onLeft
  exact zero_ne_one (by simpa only [massZero, Finset.sum_const_zero] using left.normalized)

private theorem bias_card_of_injective {High : Type u} [Fintype High] (channel : High → BinaryLaw)
    (distinct : Function.Injective (fun state => (channel state).mass true)) :
    (binaryBiases channel).card = Fintype.card High := by
  classical
  unfold binaryBiases
  rw [Finset.card_image_of_injective _ distinct, Finset.card_univ]

theorem interleaved_binary_bias_cards (r : ℕ) :
    (binaryBiases (evenBinaryChannel r)).card = r + 1 ∧ (binaryBiases (oddBinaryChannel r)).card = r + 1 :=
  ⟨(bias_card_of_injective _ (even_binary_bias_injective r)).trans (Fintype.card_fin _),
    (bias_card_of_injective _ (odd_binary_bias_injective r)).trans (Fintype.card_fin _)⟩

/-- A common bound on the number of biases gives a uniform comparison length,
regardless of the two hidden state types. -/
theorem binary_word_return_eq_iff_common_bias_prior_of_card_bound {Left : Type u} [Fintype Left]
    {Right : Type v} [Fintype Right] (first : Left → BinaryLaw) (second : Right → BinaryLaw)
    (leftPrior : Distribution (Finset.univ : Finset Left)) (rightPrior : Distribution (Finset.univ : Finset Right))
    (cap reads : ℕ) (leftBound : (binaryBiases first).card ≤ cap) (rightBound : (binaryBiases second).card ≤ cap)
    (enough : 2 * cap ≤ reads + 1) :
    mixture leftPrior (binaryWordChannel first reads) = mixture rightPrior (binaryWordChannel second reads) ↔
      binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second) leftPrior =
        binaryBiasPriorOn second (commonBinaryBiases first second) (right_binary_biases_subset_common first second) rightPrior := by
  apply binary_word_return_eq_iff_common_bias_prior first second leftPrior rightPrior reads
  have count := (common_binary_biases_card_le first second).trans (Nat.add_le_add leftBound rightBound)
  omega

theorem interleaved_binary_word_returns_agree (r reads : ℕ) (within : reads < 2 * r + 1) :
    mixture (evenBinaryPrior r) (binaryWordChannel (evenBinaryChannel r) reads) =
      mixture (oddBinaryPrior r) (binaryWordChannel (oddBinaryChannel r) reads) := by
  apply (binary_word_return_eq_iff_cross_moments _ _ _ _ reads).mpr
  intro k kth
  exact interleaved_binary_moments_agree r k (lt_of_le_of_lt kth within)

private theorem interleaved_common_bias_priors_ne (r : ℕ) :
    binaryBiasPriorOn (evenBinaryChannel r) (commonBinaryBiases (evenBinaryChannel r) (oddBinaryChannel r))
        (left_binary_biases_subset_common (evenBinaryChannel r) (oddBinaryChannel r)) (evenBinaryPrior r) ≠
      binaryBiasPriorOn (oddBinaryChannel r) (commonBinaryBiases (evenBinaryChannel r) (oddBinaryChannel r))
        (right_binary_biases_subset_common (evenBinaryChannel r) (oddBinaryChannel r)) (oddBinaryPrior r) :=
  common_bias_priors_ne_of_disjoint _ _ _ _ (interleaved_binary_biases_disjoint r)

theorem interleaved_binary_word_returns_differ (r : ℕ) :
    mixture (evenBinaryPrior r) (binaryWordChannel (evenBinaryChannel r) (2 * r + 1)) ≠
      mixture (oddBinaryPrior r) (binaryWordChannel (oddBinaryChannel r) (2 * r + 1)) := by
  intro same
  obtain ⟨leftSize, rightSize⟩ := interleaved_binary_bias_cards r
  exact interleaved_common_bias_priors_ne r
    ((binary_word_return_eq_iff_common_bias_prior_of_card_bound _ _ _ _ (r + 1) (2 * r + 1)
      leftSize.le rightSize.le (by omega)).mp same)

/-- Among models with at most `cap` biases, the uniform length guarantee is sharp.
For positive `cap`, its least length is `2 * cap - 1`. -/
theorem uniform_binary_bias_identification_iff (cap reads : ℕ) :
    (∀ {Left Right : Type} [Fintype Left] [Fintype Right]
      (first : Left → BinaryLaw) (second : Right → BinaryLaw)
      (leftPrior : Distribution (Finset.univ : Finset Left)) (rightPrior : Distribution (Finset.univ : Finset Right)),
      (binaryBiases first).card ≤ cap → (binaryBiases second).card ≤ cap →
      mixture leftPrior (binaryWordChannel first reads) = mixture rightPrior (binaryWordChannel second reads) →
      binaryBiasPriorOn first (commonBinaryBiases first second) (left_binary_biases_subset_common first second) leftPrior =
        binaryBiasPriorOn second (commonBinaryBiases first second) (right_binary_biases_subset_common first second) rightPrior) ↔
      2 * cap ≤ reads + 1 := by
  constructor
  · intro identifies
    by_contra! insufficient
    cases cap with
    | zero => omega
    | succ r =>
      obtain ⟨leftSize, rightSize⟩ := interleaved_binary_bias_cards r
      exact interleaved_common_bias_priors_ne r
        (identifies _ _ _ _ leftSize.le rightSize.le (interleaved_binary_word_returns_agree r reads (by omega)))
  · intro enough Left Right _ _ first second leftPrior rightPrior leftBound rightBound same
    exact (binary_word_return_eq_iff_common_bias_prior_of_card_bound first second leftPrior rightPrior cap reads
      leftBound rightBound enough).mp same

end VerifiedIdent.Causality
