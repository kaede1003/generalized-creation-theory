import GCT.Branching.ObservationChannelContraction
import GCT.Causality.BinaryWordCalibrationRow
import GCT.Causality.ProbabilisticFeedback
import Mathlib.Logic.Relation

namespace GCT.Examples.ObservationChannelContractionBoundary

open GCT.Branching GCT.Causality GCT.Entropy

noncomputable def bridgeChannel (input : Fin 3) : BinaryLaw :=
  if input = 0 then pointDistribution false
  else if input = 1 then binaryDistribution (1 / 2) (by norm_num) (by norm_num)
  else pointDistribution true

private theorem bridge_zero : bridgeChannel 0 = pointDistribution false := rfl

private theorem bridge_one :
    bridgeChannel 1 = binaryDistribution (1 / 2) (by norm_num) (by norm_num) := rfl

private theorem bridge_two : bridgeChannel 2 = pointDistribution true := rfl

def BridgeRowsOverlap (left right : Fin 3) : Prop :=
  ∃ output : Bool, 0 < (bridgeChannel left).mass output ∧ 0 < (bridgeChannel right).mass output

theorem bridge_zero_one_overlap : BridgeRowsOverlap 0 1 := by
  refine ⟨false, ?_, ?_⟩
  · rw [bridge_zero, point_distribution_mass_self]
    norm_num
  · rw [bridge_one, binary_law_false_mass]
    change 0 < (1 : ℝ) - 1 / 2
    norm_num

theorem bridge_one_two_overlap : BridgeRowsOverlap 1 2 := by
  refine ⟨true, ?_, ?_⟩
  · rw [bridge_one]
    change 0 < (1 / 2 : ℝ)
    norm_num
  · rw [bridge_two, point_distribution_mass_self]
    norm_num

private theorem bridge_overlap_symmetric : Symmetric BridgeRowsOverlap := by
  rintro _ _ ⟨output, leftPositive, rightPositive⟩
  exact ⟨output, rightPositive, leftPositive⟩

theorem bridge_overlap_graph_connected (left right : Fin 3) :
    Relation.ReflTransGen BridgeRowsOverlap left right := by
  have toCenter (input : Fin 3) : Relation.ReflTransGen BridgeRowsOverlap input 1 := by
    fin_cases input
    · exact .single bridge_zero_one_overlap
    · exact .refl
    · exact .single (bridge_overlap_symmetric bridge_one_two_overlap)
  exact (toCenter left).trans (Relation.ReflTransGen.symmetric bridge_overlap_symmetric (toCenter right))

theorem bridge_zero_two_disjoint : ¬ BridgeRowsOverlap 0 2 := by
  rintro ⟨output, leftPositive, rightPositive⟩
  rw [bridge_zero] at leftPositive
  rw [bridge_two] at rightPositive
  cases output
  · simp at rightPositive
  · simp at leftPositive

theorem bridge_channel_not_pairwise_overlap :
    ¬ (∀ left ∈ (Finset.univ : Finset (Fin 3)), ∀ right ∈ (Finset.univ : Finset (Fin 3)),
      ∃ output ∈ (Finset.univ : Finset Bool),
        0 < (bridgeChannel left).mass output ∧ 0 < (bridgeChannel right).mass output) := by
  intro pairwise
  obtain ⟨output, _, leftPositive, rightPositive⟩ :=
    pairwise 0 (Finset.mem_univ 0) 2 (Finset.mem_univ 2)
  exact bridge_zero_two_disjoint ⟨output, leftPositive, rightPositive⟩

theorem bridge_channel_contraction_coefficient_eq_one :
    channelContractionCoefficient bridgeChannel
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty) = 1 := by
  have endpoints : totalVariation (bridgeChannel 0) (bridgeChannel 2) = 1 := by
    rw [bridge_zero, bridge_two, binary_law_total_variation_eq_abs_true_mass_sub]
    norm_num [abs_of_nonpos]
  refine le_antisymm (channel_contraction_coefficient_le_one bridgeChannel Finset.univ_nonempty) ?_
  rw [← endpoints]
  exact row_total_variation_le_channel_contraction_coefficient bridgeChannel Finset.univ_nonempty
    (Finset.mem_univ 0) (Finset.mem_univ 2)

/-- Each row gives probability one half to each of the two outputs off its diagonal. -/
noncomputable def missingDiagonalKernel (input : Fin 3) : Distribution (Finset.univ : Finset (Fin 3)) where
  mass output := if output = input then 0 else 1 / 2
  nonnegative _ _ := by split <;> norm_num
  normalized := by
    rw [Fin.sum_univ_three]
    fin_cases input <;> norm_num [Fin.ext_iff]

theorem pairwise_overlap_without_common_output :
    (∀ left right : Fin 3, ∃ output : Fin 3,
      0 < (missingDiagonalKernel left).mass output ∧ 0 < (missingDiagonalKernel right).mass output) ∧
    ¬ (∃ output : Fin 3, ∀ input : Fin 3, 0 < (missingDiagonalKernel input).mass output) := by
  constructor
  · have third : ∀ left right : Fin 3, ∃ output : Fin 3, output ≠ left ∧ output ≠ right := by decide
    intro left right
    obtain ⟨output, leftDifferent, rightDifferent⟩ := third left right
    exact ⟨output, by norm_num [missingDiagonalKernel, leftDifferent, rightDifferent]⟩
  · rintro ⟨output, common⟩
    simpa [missingDiagonalKernel] using common output

theorem missing_diagonal_kernel_contraction_coefficient_lt_one :
    channelContractionCoefficient missingDiagonalKernel
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty) < 1 := by
  apply (channel_contraction_coefficient_lt_one_iff missingDiagonalKernel Finset.univ_nonempty).mpr
  intro left _ right _
  obtain ⟨output, positive⟩ := pairwise_overlap_without_common_output.1 left right
  exact ⟨output, Finset.mem_univ output, positive⟩

end GCT.Examples.ObservationChannelContractionBoundary
