import VerifiedIdent.Causality.HistoryCouplingBudget

namespace VerifiedIdent.Causality.CrossoverCarryover

/-- Put the two periods on equal weight, with each contrast oriented from route zero to one. -/
noncomputable def balancedContrast (firstZero firstOne secondZero secondOne : ℝ) : ℝ :=
  ((firstOne - firstZero) + (secondOne - secondZero)) / 2

/-- A clean first period and two independently bounded second-period deviations give
an upper bound on the bias of the balanced crossover contrast. -/
theorem abs_balanced_contrast_error_le
    (firstZero firstOne secondZero secondOne freshZero freshOne errorZero errorOne : ℝ)
    (lateZero : |secondZero - freshZero| ≤ errorZero)
    (lateOne : |secondOne - freshOne| ≤ errorOne) :
    |balancedContrast firstZero firstOne secondZero secondOne -
      balancedContrast firstZero firstOne freshZero freshOne| ≤ (errorOne + errorZero) / 2 := by
  have difference :
      balancedContrast firstZero firstOne secondZero secondOne -
          balancedContrast firstZero firstOne freshZero freshOne =
        ((secondOne - freshOne) - (secondZero - freshZero)) / 2 := by
    unfold balancedContrast
    ring
  rw [difference, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ |secondOne - freshOne| + |secondZero - freshZero| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (secondOne - freshOne) (0 : ℝ) (secondZero - freshZero)
    _ ≤ _ := add_le_add lateOne lateZero

end VerifiedIdent.Causality.CrossoverCarryover
