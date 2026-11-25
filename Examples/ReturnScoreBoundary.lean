import Examples.ReturnExpectation
import GCT.Causality.ReturnScore

namespace GCT.Examples.ReturnScoreBoundary

open GCT.Causality GCT.Entropy
open GCT.Examples.ReturnExpectation (State mergedChannel same_return_preserves_tail_expectation tailIndicator)

theorem representing_score_values (score : Bool → ℝ)
    (represents : ∀ state, expectation (mergedChannel state) score = tailIndicator state) :
    score false = -(1 / 2) ∧ score true = 3 / 2 := by
  have first := represents (0 : State)
  have tail := represents (2 : State)
  simp only [expectation, Fintype.sum_bool, binary_law_false_mass] at first tail
  change (1 / 4 : ℝ) * score true + (1 - 1 / 4) * score false = 0 at first
  change (3 / 4 : ℝ) * score true + (1 - 3 / 4) * score false = 1 at tail
  exact ⟨by linarith, by linarith⟩

theorem real_score_exists :
    ∃ score : Bool → ℝ, ∀ state, expectation (mergedChannel state) score = tailIndicator state :=
  (finite_return_expectation_eq_iff_score mergedChannel tailIndicator).mp same_return_preserves_tail_expectation

theorem no_unit_interval_score :
    ¬ ∃ score : Bool → ℝ,
      (∀ outcome, 0 ≤ score outcome ∧ score outcome ≤ 1) ∧
        ∀ state, expectation (mergedChannel state) score = tailIndicator state := by
  rintro ⟨score, bounded, represents⟩
  have nonnegative := (bounded false).1
  have forced := (representing_score_values score represents).1
  linarith

end GCT.Examples.ReturnScoreBoundary
