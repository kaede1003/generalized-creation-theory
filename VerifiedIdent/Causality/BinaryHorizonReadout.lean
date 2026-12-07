import VerifiedIdent.Causality.BinaryHorizonRoot

namespace VerifiedIdent.Causality.BinaryHorizonReadout

/-- Expected readout after a binary transition, from the indicated starting state. -/
noncomputable def readoutAfterTick (flip stayReadout otherReadout : ℝ) : ℝ :=
  (1 - flip) * stayReadout + flip * otherReadout

/-- Both horizons retain the same calibrated detector, so their signed contrasts
satisfy a polynomial compatibility condition without division by noisy data. -/
theorem first_contrast_sq_eq_detector_mul_second_contrast (x y hideZero hideOne : ℝ) :
    let firstZero := readoutAfterTick x hideZero hideOne
    let firstOne := readoutAfterTick y hideOne hideZero
    let secondZero := readoutAfterTick x firstZero firstOne
    let secondOne := readoutAfterTick y firstOne firstZero
    (firstOne - firstZero)^2 = (hideOne - hideZero) * (secondOne - secondZero) := by
  dsimp [readoutAfterTick]
  ring

/-- With a fixed decay, both reported means are affine in the detector intercept,
the scaled zero-to-one flip and the scaled initial state probability. -/
theorem mixed_preparation_two_horizon_forms (x y intercept contrast initialOne : ℝ) :
    let hiddenZero := intercept
    let hiddenOne := intercept + contrast
    let firstZero := readoutAfterTick x hiddenZero hiddenOne
    let firstOne := readoutAfterTick y hiddenOne hiddenZero
    let secondZero := readoutAfterTick x firstZero firstOne
    let secondOne := readoutAfterTick y firstOne firstZero
    let decay := 1 - x - y
    readoutAfterTick initialOne firstZero firstOne =
        intercept + contrast * x + decay * (contrast * initialOne) ∧
      readoutAfterTick initialOne secondZero secondOne =
        intercept + (1 + decay) * (contrast * x) + decay ^ 2 * (contrast * initialOne) := by
  dsimp [readoutAfterTick]
  constructor <;> ring

end VerifiedIdent.Causality.BinaryHorizonReadout
