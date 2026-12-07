import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace VerifiedIdent.Causality.FeedbackProxyCalibration

/-- The proxy's positive rate under a shared binary calibration channel. -/
noncomputable def proxyTrue (specificity sensitivity trueRate : ℝ) : ℝ :=
  (1 - specificity) * (1 - trueRate) + sensitivity * trueRate

/-- The slope with respect to the true positive rate. -/
noncomputable def proxySlope (specificity sensitivity : ℝ) : ℝ :=
  sensitivity + specificity - 1

theorem proxy_true_eq_affine (specificity sensitivity trueRate : ℝ) :
    proxyTrue specificity sensitivity trueRate =
      (1 - specificity) + trueRate * proxySlope specificity sensitivity := by
  unfold proxyTrue proxySlope
  ring

theorem recover_true_rate (specificity sensitivity trueRate : ℝ)
    (nonzero : proxySlope specificity sensitivity ≠ 0) :
    (proxyTrue specificity sensitivity trueRate - (1 - specificity)) /
      proxySlope specificity sensitivity = trueRate := by
  rw [proxy_true_eq_affine, add_sub_cancel_left, mul_div_cancel_right₀ _ nonzero]

theorem proxy_true_bounds (specificity sensitivity trueRate : ℝ)
    (lower : 0 ≤ trueRate) (upper : trueRate ≤ 1) :
    min (1 - specificity) sensitivity ≤ proxyTrue specificity sensitivity trueRate ∧
      proxyTrue specificity sensitivity trueRate ≤ max (1 - specificity) sensitivity := by
  have remainingNonnegative : 0 ≤ 1 - trueRate := sub_nonneg.mpr upper
  constructor
  · calc
      min (1 - specificity) sensitivity =
          min (1 - specificity) sensitivity * (1 - trueRate) +
            min (1 - specificity) sensitivity * trueRate := by ring
      _ ≤ proxyTrue specificity sensitivity trueRate :=
        add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) remainingNonnegative)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) lower)
  · calc
      proxyTrue specificity sensitivity trueRate ≤
          max (1 - specificity) sensitivity * (1 - trueRate) +
            max (1 - specificity) sensitivity * trueRate :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) remainingNonnegative)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) lower)
      _ = max (1 - specificity) sensitivity := by ring

theorem proxy_gap_eq_mul (specificity sensitivity h1 h0 : ℝ) :
    proxyTrue specificity sensitivity h1 - proxyTrue specificity sensitivity h0 =
      proxySlope specificity sensitivity * (h1 - h0) := by
  simp only [proxy_true_eq_affine]
  ring

theorem recover_true_gap (specificity sensitivity h1 h0 : ℝ)
    (nonzero : proxySlope specificity sensitivity ≠ 0) :
    (proxyTrue specificity sensitivity h1 - proxyTrue specificity sensitivity h0) /
      proxySlope specificity sensitivity = h1 - h0 := by
  rw [proxy_gap_eq_mul, mul_comm, mul_div_cancel_right₀ _ nonzero]

theorem proxy_true_eq_of_zero_slope (specificity sensitivity h1 h0 : ℝ)
    (zero : proxySlope specificity sensitivity = 0) :
    proxyTrue specificity sensitivity h1 = proxyTrue specificity sensitivity h0 := by
  apply sub_eq_zero.mp
  rw [proxy_gap_eq_mul, zero, zero_mul]

/-- A bound on the observed gap's calibration residual gives an inverse error bound. -/
theorem corrected_gap_error_le (specificity sensitivity observedGap trueGap ε : ℝ)
    (nonzero : proxySlope specificity sensitivity ≠ 0)
    (residual : |observedGap - proxySlope specificity sensitivity * trueGap| ≤ ε) :
    |observedGap / proxySlope specificity sensitivity - trueGap| ≤
      ε / |proxySlope specificity sensitivity| := by
  have error_eq :
      observedGap / proxySlope specificity sensitivity - trueGap =
        (observedGap - proxySlope specificity sensitivity * trueGap) /
          proxySlope specificity sensitivity := by
    rw [sub_div, mul_comm (proxySlope specificity sensitivity), mul_div_cancel_right₀ _ nonzero]
  rw [error_eq, abs_div]
  exact div_le_div_of_nonneg_right residual (abs_nonneg _)

end VerifiedIdent.Causality.FeedbackProxyCalibration
