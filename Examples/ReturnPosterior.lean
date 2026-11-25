import GCT.Causality.ReturnPosterior
import GCT.Causality.BinaryReturn
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.ReturnPosterior

open GCT.Branching GCT.Causality GCT.Entropy
open scoped BigOperators

abbrev High := Fin 4
abbrev Low := Fin 3
abbrev Prior := Distribution (Finset.univ : Finset High)
abbrev ReturnLaw := Distribution (Finset.univ : Finset Low)

private noncomputable def returnMass (state : High) (reading : Low) : ℝ :=
  if state = 2 then if reading = 0 then 0 else 1 / 2
  else if state = 3 then if reading = 2 then 0 else 1 / 2
  else if reading = 0 then 1 else 0

noncomputable def channel (state : High) : ReturnLaw where
  mass := returnMass state
  nonnegative reading _ := by
    unfold returnMass
    split_ifs <;> norm_num
  normalized := by
    have twoNonzero : (2 : Low) ≠ 0 := by decide
    have zeroNeTwo : (0 : Low) ≠ 2 := Ne.symm twoNonzero
    have oneNeTwo : (1 : Low) ≠ 2 := by decide
    by_cases marker : state = 2 <;> by_cases alternate : state = 3 <;>
      norm_num [returnMass, Fin.sum_univ_three, marker, alternate, twoNonzero, zeroNeTwo, oneNeTwo]

noncomputable def quantity (state : High) : ℝ := if state = 0 ∨ state = 2 then 1 else 0

noncomputable def markerScore (reading : Low) : ℝ := if reading = 2 then 1 else 0

theorem score_expectation_eq_marker_mass (law : ReturnLaw) : expectation law markerScore = law.mass 2 := by
  simp [expectation, markerScore, mul_ite]

theorem marker_score_represents_weighted_target (state : High) :
    expectation (channel state) markerScore = (channel state).mass 1 * quantity state := by
  rw [score_expectation_eq_marker_mass]
  have twoNonzero : (2 : Low) ≠ 0 := by decide
  have oneNeTwo : (1 : Low) ≠ 2 := by decide
  by_cases marker : state = 2
  · norm_num [channel, returnMass, quantity, marker, twoNonzero]
  · by_cases alternate : state = 3
    · subst state
      norm_num [channel, returnMass, quantity, oneNeTwo,
        show (3 : High) ≠ 0 by decide, show (3 : High) ≠ 2 by decide]
    · norm_num [channel, returnMass, marker, alternate, twoNonzero]

theorem posterior_expectation_is_marker_ratio (prior : Prior) (positive : 0 < (mixture prior channel).mass 1) :
    expectation (returnPosterior channel prior 1 positive) quantity =
      (mixture prior channel).mass 2 / (mixture prior channel).mass 1 := by
  rw [expectation_return_posterior_eq_score_div channel prior 1 positive quantity markerScore
    marker_score_represents_weighted_target, score_expectation_eq_marker_mass]

theorem equal_positive_returns_agree_on_posterior (first second : Prior)
    (same : mixture first channel = mixture second channel)
    (firstPositive : 0 < (mixture first channel).mass 1) (secondPositive : 0 < (mixture second channel).mass 1) :
    expectation (returnPosterior channel first 1 firstPositive) quantity =
      expectation (returnPosterior channel second 1 secondPositive) quantity :=
  (return_posterior_expectation_eq_iff_score channel 1 quantity).mpr
    ⟨markerScore, marker_score_represents_weighted_target⟩ first second same firstPositive secondPositive

private theorem expectation_at_point (state : High) (value : High → ℝ) :
    expectation (pointDistribution state) value = value state := by
  unfold expectation
  rw [Finset.sum_eq_single_of_mem state (Finset.mem_univ state)]
  · simp
  · intro other _ different
    simp [point_distribution_mass_of_ne state other different]

private theorem return_at_point (state : High) : mixture (pointDistribution state) channel = channel state := by
  apply distribution_eq_of_mass
  funext reading
  exact expectation_at_point state (fun high => (channel high).mass reading)

theorem marker_point_selected_mass : (mixture (pointDistribution (2 : High)) channel).mass 1 = 1 / 2 := by
  rw [return_at_point]
  norm_num [channel, returnMass]

theorem alternate_point_selected_mass : (mixture (pointDistribution (3 : High)) channel).mass 1 = 1 / 2 := by
  rw [return_at_point]
  norm_num [channel, returnMass, show (1 : Low) ≠ 2 by decide, show (3 : High) ≠ 2 by decide]

theorem marker_point_positive : 0 < (mixture (pointDistribution (2 : High)) channel).mass 1 := by
  rw [marker_point_selected_mass]
  norm_num

theorem alternate_point_positive : 0 < (mixture (pointDistribution (3 : High)) channel).mass 1 := by
  rw [alternate_point_selected_mass]
  norm_num

theorem same_evidence_mass_different_posteriors :
    (mixture (pointDistribution (2 : High)) channel).mass 1 = (mixture (pointDistribution (3 : High)) channel).mass 1 ∧
      expectation (returnPosterior channel (pointDistribution (2 : High)) 1 marker_point_positive) quantity = 1 ∧
      expectation (returnPosterior channel (pointDistribution (3 : High)) 1 alternate_point_positive) quantity = 0 := by
  refine ⟨marker_point_selected_mass.trans alternate_point_selected_mass.symm, ?_, ?_⟩
  · rw [posterior_expectation_is_marker_ratio, marker_point_selected_mass, return_at_point]
    norm_num [channel, returnMass, show (2 : Low) ≠ 0 by decide]
  · rw [posterior_expectation_is_marker_ratio, alternate_point_selected_mass, return_at_point]
    norm_num [channel, returnMass, show (3 : High) ≠ 2 by decide]

private noncomputable def halfChoice : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

noncomputable def blendPrior (state : High) : Prior :=
  mixture halfChoice (fun useMarker => pointDistribution (if useMarker then 2 else state))

private theorem blend_expectation (state : High) (value : High → ℝ) :
    expectation (blendPrior state) value = 1 / 2 * value state + 1 / 2 * value 2 := by
  rw [blendPrior, expectation_mixture]
  change (∑ useMarker : Bool, halfChoice.mass useMarker *
    expectation (pointDistribution (if useMarker then 2 else state)) value) = _
  rw [Fintype.sum_bool]
  norm_num [halfChoice, binaryDistribution, expectation_at_point]
  exact add_comm _ _

theorem erased_states_have_same_row : channel 0 = channel 1 := by
  apply distribution_eq_of_mass
  funext reading
  simp [channel, returnMass, show (0 : High) ≠ 2 by decide, show (0 : High) ≠ 3 by decide,
    show (1 : High) ≠ 2 by decide, show (1 : High) ≠ 3 by decide]

theorem blends_have_same_return : mixture (blendPrior 0) channel = mixture (blendPrior 1) channel := by
  apply distribution_eq_of_mass
  funext reading
  change expectation (blendPrior 0) (fun state => (channel state).mass reading) =
    expectation (blendPrior 1) (fun state => (channel state).mass reading)
  rw [blend_expectation, blend_expectation, erased_states_have_same_row]

theorem both_blends_have_positive_evidence :
    (mixture (blendPrior 0) channel).mass 1 = 1 / 4 ∧ (mixture (blendPrior 1) channel).mass 1 = 1 / 4 := by
  have first : (mixture (blendPrior 0) channel).mass 1 = 1 / 4 := by
    change expectation (blendPrior 0) (fun state => (channel state).mass 1) = 1 / 4
    rw [blend_expectation]
    norm_num [channel, returnMass, show (0 : High) ≠ 2 by decide, show (0 : High) ≠ 3 by decide]
  exact ⟨first, by rwa [← blends_have_same_return]⟩

theorem equal_returns_different_unconditional_expectations :
    expectation (blendPrior 0) quantity = 1 ∧ expectation (blendPrior 1) quantity = 1 / 2 := by
  constructor <;> rw [blend_expectation] <;>
    norm_num [quantity, show (1 : High) ≠ 2 by decide, show (2 : High) ≠ 0 by decide]

end GCT.Examples.ReturnPosterior
