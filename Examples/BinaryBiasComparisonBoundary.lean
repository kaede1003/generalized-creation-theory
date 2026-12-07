import VerifiedIdent.Causality.CommonBinaryBias

namespace VerifiedIdent.Examples.BinaryBiasComparisonBoundary

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy

noncomputable def leftChannel (state : Bool) : BinaryLaw :=
  if state then binaryDistribution (5 / 8) (by norm_num) (by norm_num)
  else binaryDistribution (1 / 8) (by norm_num) (by norm_num)

noncomputable def rightChannel (state : Bool) : BinaryLaw :=
  if state then binaryDistribution (7 / 8) (by norm_num) (by norm_num)
  else binaryDistribution (3 / 8) (by norm_num) (by norm_num)

noncomputable def leftPrior : BinaryLaw := binaryDistribution (3 / 4) (by norm_num) (by norm_num)

noncomputable def rightPrior : BinaryLaw := binaryDistribution (1 / 4) (by norm_num) (by norm_num)

theorem disjoint_biases : Disjoint (binaryBiases leftChannel) (binaryBiases rightChannel) := by
  classical
  rw [Finset.disjoint_left]
  intro bias inLeft inRight
  obtain ⟨leftState, _, rfl⟩ := Finset.mem_image.mp inLeft
  obtain ⟨rightState, _, equalBias⟩ := Finset.mem_image.mp inRight
  cases leftState <;> cases rightState <;>
    norm_num [leftChannel, rightChannel, binaryDistribution] at equalBias

private theorem card_two_biases (channel : Bool → BinaryLaw)
    (distinct : (channel false).mass true ≠ (channel true).mass true) : (binaryBiases channel).card = 2 := by
  classical
  have injective : Function.Injective (fun state => (channel state).mass true) := by
    intro first second same
    cases first <;> cases second
    · rfl
    · exact (distinct same).elim
    · exact (distinct same.symm).elim
    · rfl
  unfold binaryBiases
  rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_bool]

theorem four_common_biases : (commonBinaryBiases leftChannel rightChannel).card = 4 := by
  classical
  rw [commonBinaryBiases, Finset.card_union_of_disjoint disjoint_biases,
    card_two_biases leftChannel (by norm_num [leftChannel, binaryDistribution]),
    card_two_biases rightChannel (by norm_num [rightChannel, binaryDistribution])]

theorem two_read_laws_agree :
    mixture leftPrior (binaryWordChannel leftChannel 2) = mixture rightPrior (binaryWordChannel rightChannel 2) := by
  apply distribution_eq_of_mass
  funext word
  simp only [mixture, binaryWordChannel, Fintype.sum_bool, Fin.prod_univ_two]
  cases first : word 0 <;> cases second : word 1 <;>
    norm_num [leftChannel, rightChannel, leftPrior, rightPrior, binaryDistribution, first, second]

theorem three_read_all_true_probabilities :
    (mixture leftPrior (binaryWordChannel leftChannel 3)).mass (fun _ => true) = 47 / 256 ∧
      (mixture rightPrior (binaryWordChannel rightChannel 3)).mass (fun _ => true) = 53 / 256 := by
  simp only [mixture, binary_word_channel_all_true, Fintype.sum_bool]
  norm_num [leftChannel, rightChannel, leftPrior, rightPrior, binaryDistribution]

theorem three_read_laws_differ :
    mixture leftPrior (binaryWordChannel leftChannel 3) ≠ mixture rightPrior (binaryWordChannel rightChannel 3) := by
  intro same
  have sameAtom := congrArg (fun law => law.mass (fun _ => true)) same
  simp only [three_read_all_true_probabilities.1, three_read_all_true_probabilities.2] at sameAtom
  norm_num at sameAtom

noncomputable def leftCommonPrior := binaryBiasPriorOn leftChannel (commonBinaryBiases leftChannel rightChannel)
  (left_binary_biases_subset_common leftChannel rightChannel) leftPrior

noncomputable def rightCommonPrior := binaryBiasPriorOn rightChannel (commonBinaryBiases leftChannel rightChannel)
  (right_binary_biases_subset_common leftChannel rightChannel) rightPrior

noncomputable def firstBias := binaryBiasOn leftChannel (commonBinaryBiases leftChannel rightChannel)
  (left_binary_biases_subset_common leftChannel rightChannel) false

theorem common_priors_at_first_bias : leftCommonPrior.mass firstBias = 1 / 4 ∧ rightCommonPrior.mass firstBias = 0 := by
  classical
  rw [leftCommonPrior, rightCommonPrior, binary_bias_prior_on_mass, binary_bias_prior_on_mass]
  simp only [Fintype.sum_bool, ← Subtype.val_inj]
  norm_num [firstBias, binaryBiasOn, binaryBiasClass, leftChannel, rightChannel,
    leftPrior, rightPrior, binaryDistribution]

theorem common_bias_priors_differ : leftCommonPrior ≠ rightCommonPrior := by
  intro same
  have sameMass := congrArg (fun prior => prior.mass firstBias) same
  simp only [common_priors_at_first_bias.1, common_priors_at_first_bias.2] at sameMass
  norm_num at sameMass

end VerifiedIdent.Examples.BinaryBiasComparisonBoundary
