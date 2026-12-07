import VerifiedIdent.Entropy.TotalVariationOverlap

namespace VerifiedIdent.Causality.TranscriptOverlapBudget

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Record : Type u} {records : Finset Record}

private theorem expectation_sub_le_overlap
    (first second : Distribution records) (firstRate secondRate allowance : Record → ℝ)
    (firstRange : ∀ t ∈ records, firstRate t ∈ Set.Icc (0 : ℝ) 1)
    (secondRange : ∀ t ∈ records, secondRate t ∈ Set.Icc (0 : ℝ) 1)
    (gap : ∀ t ∈ records, secondRate t - firstRate t ≤ allowance t) :
    expectation second secondRate - expectation first firstRate ≤
      1 - (∑ t ∈ records, min (first.mass t) (second.mass t)) +
        ∑ t ∈ records, min (first.mass t) (second.mass t) * allowance t := by
  let shared (t : Record) := min (first.mass t) (second.mass t)
  have pointwise (t : Record) (inRecords : t ∈ records) :
      second.mass t * secondRate t - first.mass t * firstRate t ≤
        (second.mass t - shared t) + shared t * allowance t := by
    have commonNonnegative : 0 ≤ shared t :=
      le_min (first.nonnegative t inRecords) (second.nonnegative t inRecords)
    have restFirst : 0 ≤ first.mass t - shared t := sub_nonneg.mpr (min_le_left _ _)
    have restSecond : 0 ≤ second.mass t - shared t := sub_nonneg.mpr (min_le_right _ _)
    have firstResidual := mul_nonneg restFirst (firstRange t inRecords).1
    have secondResidual :
        (second.mass t - shared t) * secondRate t ≤ second.mass t - shared t := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (secondRange t inRecords).2 restSecond
    have commonPart := mul_le_mul_of_nonneg_left (gap t inRecords) commonNonnegative
    linarith only [firstResidual, secondResidual, commonPart]
  simp only [expectation, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun t ht => pointwise t ht).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, second.normalized]

/-- Only overlapping transcript mass needs a common output response. A calibrated
response-kernel discrepancy enters weighted by that overlapping mass. -/
theorem abs_rate_gap_le_transcript_overlap
    (first second : Distribution records) (firstRate secondRate allowance : Record → ℝ)
    (firstRange : ∀ t ∈ records, firstRate t ∈ Set.Icc (0 : ℝ) 1)
    (secondRange : ∀ t ∈ records, secondRate t ∈ Set.Icc (0 : ℝ) 1)
    (gap : ∀ t ∈ records, |secondRate t - firstRate t| ≤ allowance t) :
    |expectation second secondRate - expectation first firstRate| ≤
      totalVariation first second +
        ∑ t ∈ records, min (first.mass t) (second.mass t) * allowance t := by
  rw [total_variation_eq_one_sub_sum_min_mass, abs_le]
  constructor
  · have reverse : expectation first firstRate - expectation second secondRate ≤
        1 - (∑ t ∈ records, min (first.mass t) (second.mass t)) +
          ∑ t ∈ records, min (first.mass t) (second.mass t) * allowance t := by
      simpa only [min_comm] using
        expectation_sub_le_overlap second first secondRate firstRate allowance secondRange firstRange
          (fun t ht => by linarith [(abs_le.mp (gap t ht)).1])
    linarith only [reverse]
  · exact expectation_sub_le_overlap first second firstRate secondRate allowance
      firstRange secondRange (fun t ht => (abs_le.mp (gap t ht)).2)

end VerifiedIdent.Causality.TranscriptOverlapBudget
