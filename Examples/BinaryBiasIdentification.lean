import GCT.Causality.BinaryBiasIdentification
import Examples.BinaryWordIdentificationBoundary

namespace GCT.Examples.BinaryBiasIdentification

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ReturnExpectation (Prior State mergedChannel)
open GCT.Examples.BinaryWordIdentificationBoundary (merged_point_priors_distinct merged_point_priors_same_word_returns)

noncomputable local instance : DecidableEq ℝ := Classical.decEq _

private theorem merged_bias (state : State) :
    (mergedChannel state).mass true = if state = 2 then 3 / 4 else 1 / 4 := by
  by_cases tail : state = 2 <;> simp [mergedChannel, binaryDistribution, tail]

theorem realized_merged_biases : binaryBiases mergedChannel = {(1 / 4 : ℝ), 3 / 4} := by
  ext bias
  constructor
  · intro listed
    obtain ⟨state, _, rfl⟩ := Finset.mem_image.mp listed
    by_cases tail : state = 2 <;> simp [merged_bias, tail]
  · intro listed
    simp only [Finset.mem_insert, Finset.mem_singleton] at listed
    rcases listed with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [merged_bias, show (0 : State) ≠ 2 by decide]⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by simp [merged_bias]⟩

theorem two_realized_merged_biases : (binaryBiases mergedChannel).card = 2 := by
  rw [realized_merged_biases]
  norm_num

theorem merged_bias_cutoff (reads : ℕ) :
    (∀ first second : Prior,
      mixture first (binaryWordChannel mergedChannel reads) = mixture second (binaryWordChannel mergedChannel reads) →
      binaryBiasPrior mergedChannel first = binaryBiasPrior mergedChannel second) ↔ 1 ≤ reads := by
  rw [binary_word_return_identifies_bias_prior_iff, two_realized_merged_biases]
  omega

theorem one_read_recovers_merged_bias_prior (first second : Prior)
    (same : mixture first (binaryWordChannel mergedChannel 1) = mixture second (binaryWordChannel mergedChannel 1)) :
    binaryBiasPrior mergedChannel first = binaryBiasPrior mergedChannel second :=
  (merged_bias_cutoff 1).mpr (by decide) first second same

theorem distinct_point_priors_share_assays_and_bias_prior :
    pointDistribution (0 : State) ≠ pointDistribution (1 : State) ∧
    (∀ reads, mixture (pointDistribution (0 : State)) (binaryWordChannel mergedChannel reads) =
      mixture (pointDistribution (1 : State)) (binaryWordChannel mergedChannel reads)) ∧
    binaryBiasPrior mergedChannel (pointDistribution (0 : State)) =
      binaryBiasPrior mergedChannel (pointDistribution (1 : State)) :=
  ⟨merged_point_priors_distinct, merged_point_priors_same_word_returns,
    one_read_recovers_merged_bias_prior _ _ (merged_point_priors_same_word_returns 1)⟩

theorem zero_reads_merge_different_bias_priors :
    mixture (pointDistribution (0 : State)) (binaryWordChannel mergedChannel 0) =
      mixture (pointDistribution (2 : State)) (binaryWordChannel mergedChannel 0) ∧
    binaryBiasPrior mergedChannel (pointDistribution (0 : State)) ≠
      binaryBiasPrior mergedChannel (pointDistribution (2 : State)) := by
  constructor
  · apply (binary_word_return_eq_iff_moments _ _ mergedChannel 0).mpr
    intro degree withinReads
    have zero : degree = 0 := Nat.eq_zero_of_le_zero withinReads
    simp [zero, expectation, (pointDistribution (0 : State)).normalized, (pointDistribution (2 : State)).normalized]
  · intro same
    have distinctClasses : binaryBiasClass mergedChannel (2 : State) ≠ binaryBiasClass mergedChannel (0 : State) := by
      intro sameClass
      have sameBias := congrArg Subtype.val sameClass
      change (mergedChannel 2).mass true = (mergedChannel 0).mass true at sameBias
      norm_num [merged_bias, show (0 : State) ≠ 2 by decide] at sameBias
    let firstClass := binaryBiasClass mergedChannel (0 : State)
    have massEqual := congrArg
      (fun law : Distribution (Finset.univ : Finset ↥(binaryBiases mergedChannel)) => law.mass firstClass) same
    change readingProbability (pointDistribution (0 : State)) (binaryBiasClass mergedChannel) firstClass =
      readingProbability (pointDistribution (2 : State)) (binaryBiasClass mergedChannel) firstClass at massEqual
    rw [point_distribution_reading_probability, point_distribution_reading_probability] at massEqual
    norm_num [firstClass, distinctClasses] at massEqual

end GCT.Examples.BinaryBiasIdentification
