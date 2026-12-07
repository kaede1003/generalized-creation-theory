import VerifiedIdent.Causality.HistoryCouplingBudget

namespace VerifiedIdent.Causality.HistoryRecordingBudget

/-- A paired true coordinate gap is bounded by the reported gap plus both channels'
temporal variation allowances and measurement errors. -/
theorem abs_true_gap_le_reported_gap
    (target sampled reported : Bool → ℝ) (timeAllowance measurementError : Bool → ℝ)
    (clock : ∀ arm, |target arm - sampled arm| ≤ timeAllowance arm)
    (sensor : ∀ arm, |sampled arm - reported arm| ≤ measurementError arm) :
    |target false - target true| ≤
      |reported false - reported true| +
        (timeAllowance false + measurementError false) +
        (timeAllowance true + measurementError true) := by
  have to_report (arm : Bool) :
      |target arm - reported arm| ≤ timeAllowance arm + measurementError arm :=
    (abs_sub_le (target arm) (sampled arm) (reported arm)).trans
      (add_le_add (clock arm) (sensor arm))
  have first := abs_sub_le (target false) (reported false) (target true)
  have second := abs_sub_le (reported false) (reported true) (target true)
  have reverse : |reported true - target true| ≤ timeAllowance true + measurementError true := by
    rw [abs_sub_comm]
    exact to_report true
  linarith [to_report false]

end VerifiedIdent.Causality.HistoryRecordingBudget
