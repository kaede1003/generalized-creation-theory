import GCT.Causality.BinaryBiasGapStability
import GCT.Causality.BinaryWordCalibration
import GCT.Entropy.TotalVariationTriangle

namespace GCT.Causality

open GCT.Entropy

variable {High : Type u} [Fintype High]

private theorem reference_binary_word_distance_le_fit_add
    (first second : Distribution (Finset.univ : Finset High)) (reference fitted : High → BinaryLaw)
    (reads : ℕ) (correction : ℝ)
    (calibration : totalVariation (mixture second (binaryWordChannel reference reads))
      (mixture second (binaryWordChannel fitted reads)) ≤ correction) :
    totalVariation (mixture first (binaryWordChannel reference reads)) (mixture second (binaryWordChannel reference reads)) ≤
      totalVariation (mixture first (binaryWordChannel reference reads)) (mixture second (binaryWordChannel fitted reads)) +
        correction := by
  let observed := mixture first (binaryWordChannel reference reads)
  let reported := mixture second (binaryWordChannel fitted reads)
  let comparable := mixture second (binaryWordChannel reference reads)
  have back : totalVariation reported comparable ≤ correction :=
    (total_variation_comm reported comparable).le.trans calibration
  exact (total_variation_triangle observed reported comparable).trans (add_le_add_left back _)

/-- Recover a reference bias class from the fit error and the calibration error
averaged over the fitted prior. Both priors use the reference bias classes. -/
theorem abs_reference_binary_bias_prior_mass_sub_le_fit_add_calibration
    (first second : Distribution (Finset.univ : Finset High)) (reference fitted : High → BinaryLaw)
    (target : ↥(binaryBiases reference)) (reads : ℕ) (enough : (binaryBiases reference).card ≤ reads + 1) :
    |(binaryBiasPrior reference first).mass target - (binaryBiasPrior reference second).mass target| ≤
      (totalVariation (mixture first (binaryWordChannel reference reads)) (mixture second (binaryWordChannel fitted reads)) +
        expectation second (fun state => 1 - (1 - |(reference state).mass true - (fitted state).mass true|) ^ reads)) *
      biasSelectorCoefficientSum Subtype.val target := by
  have distance := reference_binary_word_distance_le_fit_add first second reference fitted reads _
    (binary_word_calibration_total_variation_le_expectation second reference fitted reads)
  refine (abs_binary_bias_prior_mass_sub_le_word_total_variation first second reference target reads enough).trans
    (mul_le_mul_of_nonneg_right distance ?_)
  unfold biasSelectorCoefficientSum
  positivity

/-- A uniform bias error and the reference bias separation give an explicit bound
on the mass error of each reference bias class. -/
theorem abs_reference_binary_bias_prior_mass_sub_le_fit_add_bias_error_of_gap
    (first second : Distribution (Finset.univ : Finset High)) (reference fitted : High → BinaryLaw)
    (target : ↥(binaryBiases reference)) (reads : ℕ) (enough : (binaryBiases reference).card ≤ reads + 1)
    (error gap : ℝ) (atMostOne : error ≤ 1)
    (biasError : ∀ state, |(reference state).mass true - (fitted state).mass true| ≤ error)
    (positive : 0 < gap) (separated : ∀ a b : ↥(binaryBiases reference), a ≠ b → gap ≤ |a.val - b.val|) :
    |(binaryBiasPrior reference first).mass target - (binaryBiasPrior reference second).mass target| ≤
      (totalVariation (mixture first (binaryWordChannel reference reads)) (mixture second (binaryWordChannel fitted reads)) +
        (1 - (1 - error) ^ reads)) * (2 / gap) ^ ((binaryBiases reference).card - 1) := by
  have distance := reference_binary_word_distance_le_fit_add first second reference fitted reads _
    (binary_word_calibration_total_variation_le_of_bias_error second reference fitted reads error atMostOne biasError)
  exact (abs_binary_bias_prior_mass_sub_le_word_total_variation_of_gap first second reference target reads enough gap
    positive separated).trans (mul_le_mul_of_nonneg_right distance (by positivity))

end GCT.Causality
