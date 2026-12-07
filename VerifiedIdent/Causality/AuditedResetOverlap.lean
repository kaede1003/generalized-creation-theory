import VerifiedIdent.Entropy.TotalVariationOverlap

namespace VerifiedIdent.Causality.AuditedResetOverlap

open VerifiedIdent.Entropy
open scoped BigOperators

variable {State : Type*} {states : Finset State}

/-- Verified reset subrows certify overlap of the complete transition rows,
without assumptions about the unverified residual transitions. -/
theorem total_variation_le_audited_overlap
    (first second : Distribution states) (confirmedFirst confirmedSecond : State → ℝ)
    (firstCovered : ∀ x ∈ states, confirmedFirst x ≤ first.mass x)
    (secondCovered : ∀ x ∈ states, confirmedSecond x ≤ second.mass x) :
    totalVariation first second ≤
      1 - ∑ x ∈ states, min (confirmedFirst x) (confirmedSecond x) := by
  rw [total_variation_eq_one_sub_sum_min_mass]
  apply sub_le_sub_left
  exact Finset.sum_le_sum fun x hx => min_le_min (firstCovered x hx) (secondCovered x hx)

end VerifiedIdent.Causality.AuditedResetOverlap
