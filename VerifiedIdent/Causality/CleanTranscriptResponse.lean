import VerifiedIdent.Causality.TranscriptOverlapBudget

namespace VerifiedIdent.Causality.CleanTranscriptResponse

private theorem response_from_positive_row (a0 a1 b0 b1 : ℝ)
    (a1Nonnegative : 0 ≤ a1) (a0Nonnegative : 0 ≤ a0)
    (aPositive : 0 < a0 + a1) (cross : a1 * b0 = b1 * a0) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, a1 = (a0 + a1) * q ∧ b1 = (b0 + b1) * q := by
  refine ⟨a1 / (a0 + a1), ⟨div_nonneg a1Nonnegative aPositive.le,
    (div_le_one aPositive).2 (by linarith)⟩, ?_, ?_⟩
  · field_simp [aPositive.ne']
  · rw [← mul_div_assoc]
    exact (eq_div_iff aPositive.ne').2 (by nlinarith only [cross])

/-- Two nonnegative clean transcript rows share a Bernoulli response exactly when
their cross-products agree. A row with zero mass supplies no response constraint. -/
theorem common_clean_response_iff (a0 a1 b0 b1 : ℝ)
    (a0Nonnegative : 0 ≤ a0) (a1Nonnegative : 0 ≤ a1)
    (b0Nonnegative : 0 ≤ b0) (b1Nonnegative : 0 ≤ b1) :
    (∃ q ∈ Set.Icc (0 : ℝ) 1, a1 = (a0 + a1) * q ∧ b1 = (b0 + b1) * q) ↔
      a1 * b0 = b1 * a0 := by
  constructor
  · rintro ⟨q, _, first, second⟩
    have combined : a1 * (b0 + b1) = b1 * (a0 + a1) := calc
      _ = (a0 + a1) * q * (b0 + b1) := congrArg (fun value => value * (b0 + b1)) first
      _ = ((b0 + b1) * q) * (a0 + a1) := by ring
      _ = _ := congrArg (fun value => value * (a0 + a1)) second.symm
    nlinarith only [combined]
  · intro cross
    by_cases firstPositive : 0 < a0 + a1
    · exact response_from_positive_row a0 a1 b0 b1 a1Nonnegative a0Nonnegative firstPositive cross
    · by_cases secondPositive : 0 < b0 + b1
      · obtain ⟨q, range, second, first⟩ :=
          response_from_positive_row b0 b1 a0 a1 b1Nonnegative b0Nonnegative secondPositive cross.symm
        exact ⟨q, range, first, second⟩
      · have a1Zero : a1 = 0 := by linarith [not_lt.mp firstPositive]
        have b1Zero : b1 = 0 := by linarith [not_lt.mp secondPositive]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [a1Zero], by simp [b1Zero]⟩

end VerifiedIdent.Causality.CleanTranscriptResponse
