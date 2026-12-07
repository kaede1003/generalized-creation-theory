import VerifiedIdent.Causality.TranscriptOverlapBudget

namespace VerifiedIdent.Causality.TranscriptResponseRange

open VerifiedIdent.Entropy VerifiedIdent.Causality.TranscriptOverlapBudget
open scoped BigOperators

variable {Record : Type*} {records : Finset Record}

/-- A common response whose range has calibrated width can use only that width
of the difference between the two finite transcript distributions. -/
theorem abs_rate_gap_le_response_width
    (first second : Distribution records) (response : Record → ℝ) (lo hi : ℝ)
    (widthPositive : lo < hi)
    (within : ∀ t ∈ records, response t ∈ Set.Icc lo hi) :
    |expectation second response - expectation first response| ≤
      (hi - lo) * totalVariation first second := by
  have positive : 0 < hi - lo := sub_pos.mpr widthPositive
  let normalized (t : Record) := (response t - lo) / (hi - lo)
  have normalizedRange (t : Record) (included : t ∈ records) : normalized t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (within t included).1) positive.le,
      (div_le_one positive).2 (sub_le_sub_right (within t included).2 lo)⟩
  have rescale (law : Distribution records) :
      expectation law response = lo + (hi - lo) * expectation law normalized := by
    unfold expectation
    calc
      _ = ∑ t ∈ records, (law.mass t * lo + (hi - lo) * (law.mass t * normalized t)) := by
        apply Finset.sum_congr rfl
        intro t _
        unfold normalized
        field_simp [positive.ne']
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        law.normalized, one_mul]
  have bound := abs_rate_gap_le_transcript_overlap first second normalized normalized (fun _ => 0)
    normalizedRange normalizedRange (by simp)
  simp at bound
  rw [rescale second, rescale first,
    show lo + (hi - lo) * expectation second normalized -
        (lo + (hi - lo) * expectation first normalized) =
      (hi - lo) * (expectation second normalized - expectation first normalized) by ring,
    abs_mul, abs_of_pos positive]
  exact mul_le_mul_of_nonneg_left bound positive.le

end VerifiedIdent.Causality.TranscriptResponseRange
