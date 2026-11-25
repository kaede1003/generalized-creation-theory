import GCT.Causality.BinaryBiasComparison
import Examples.BinaryBiasIdentification
import Examples.FiniteReturnBoundary

namespace GCT.Examples.BinaryBiasComparison

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ReturnExpectation (Prior State mergedChannel merged_channel_first_rows_equal)
open GCT.Examples.BinaryBiasIdentification (realized_merged_biases)
open GCT.Examples.FiniteReturnBoundary (endpointPrior)

noncomputable local instance : DecidableEq ℝ := Classical.decEq _

noncomputable def leftPrior : Prior where
  mass state := if state.val = 2 then 1 / 2 else 1 / 4
  nonnegative _ _ := by split <;> norm_num
  normalized := by norm_num [Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

noncomputable def rightChannel (state : State) : BinaryLaw :=
  if state = 1 then binaryDistribution (1 / 2) (by norm_num) (by norm_num) else mergedChannel state

private theorem right_at_zero : rightChannel 0 = mergedChannel 0 := rfl

private theorem right_at_two : rightChannel 2 = mergedChannel 2 := rfl

theorem additional_right_bias_is_unweighted : (rightChannel 1).mass true = 1 / 2 ∧ endpointPrior.mass 1 = 0 :=
  ⟨rfl, rfl⟩

theorem right_realized_biases : binaryBiases rightChannel = {(1 / 4 : ℝ), 1 / 2, 3 / 4} := by
  have allStates : (Finset.univ : Finset State) = {0, 1, 2} := by decide
  have zeroBias : (rightChannel 0).mass true = 1 / 4 := rfl
  have oneBias : (rightChannel 1).mass true = 1 / 2 := rfl
  have twoBias : (rightChannel 2).mass true = 3 / 4 := rfl
  change (Finset.univ.image fun state : State => (rightChannel state).mass true) = _
  rw [allStates]
  simp only [Finset.image_insert, Finset.image_singleton, zeroBias, oneBias, twoBias]

theorem common_realized_biases :
    commonBinaryBiases mergedChannel rightChannel = {(1 / 4 : ℝ), 1 / 2, 3 / 4} := by
  rw [commonBinaryBiases, realized_merged_biases, right_realized_biases]
  apply Finset.union_eq_right.mpr
  intro bias listed
  simp only [Finset.mem_insert, Finset.mem_singleton] at listed ⊢
  exact listed.elim Or.inl (fun last => Or.inr (Or.inr last))

theorem three_common_biases : (commonBinaryBiases mergedChannel rightChannel).card = 3 := by
  rw [common_realized_biases]
  norm_num

theorem different_channels_same_word_laws_direct (reads : ℕ) :
    mixture leftPrior (binaryWordChannel mergedChannel reads) =
      mixture endpointPrior (binaryWordChannel rightChannel reads) := by
  apply distribution_eq_of_mass
  funext word
  norm_num [mixture, Fin.sum_univ_three, leftPrior, endpointPrior, Fin.coe_ofNat_eq_mod]
  simp only [binary_word_channel_mass, right_at_zero, right_at_two, merged_channel_first_rows_equal]
  ring

noncomputable def leftCommonPrior := binaryBiasPriorOn mergedChannel (commonBinaryBiases mergedChannel rightChannel)
  (left_binary_biases_subset_common mergedChannel rightChannel) leftPrior

noncomputable def rightCommonPrior := binaryBiasPriorOn rightChannel (commonBinaryBiases mergedChannel rightChannel)
  (right_binary_biases_subset_common mergedChannel rightChannel) endpointPrior

theorem common_bias_priors_coincide : leftCommonPrior = rightCommonPrior :=
  (binary_word_return_eq_iff_common_bias_prior mergedChannel rightChannel leftPrior endpointPrior 2
    (by rw [three_common_biases])).mp (different_channels_same_word_laws_direct 2)

theorem common_bias_prior_yields_same_word_laws (reads : ℕ) :
    mixture leftPrior (binaryWordChannel mergedChannel reads) =
      mixture endpointPrior (binaryWordChannel rightChannel reads) :=
  binary_word_return_eq_of_same_common_bias_prior mergedChannel rightChannel leftPrior endpointPrior reads
    common_bias_priors_coincide

end GCT.Examples.BinaryBiasComparison
