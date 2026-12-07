import VerifiedIdent.Causality.HistoryCouplingBudget
import Mathlib.Data.Real.Sqrt

namespace VerifiedIdent.Causality.BinaryHorizonRoot

/-- One directional flip probability after two applications of a binary kernel. -/
noncomputable def twoTickFlip (fromZero fromOne : ℝ) : ℝ :=
  fromZero * (2 - fromZero - fromOne)

/-- A binary stochastic kernel with the two given flip probabilities is a square
of another binary stochastic kernel precisely when their sum is at most one. -/
theorem binary_square_root_iff (a b : ℝ) (aNonnegative : 0 ≤ a) (bNonnegative : 0 ≤ b) :
    (∃ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
      twoTickFlip x y = a ∧ twoTickFlip y x = b) ↔ a + b ≤ 1 := by
  constructor
  · rintro ⟨x, y, _, _, first, second⟩
    rw [← first, ← second]
    unfold twoTickFlip
    nlinarith only [sq_nonneg (1 - x - y)]
  · intro sumBound
    let root := Real.sqrt (1 - (a + b))
    have gapNonnegative : 0 ≤ 1 - (a + b) := sub_nonneg.mpr sumBound
    have rootNonnegative : 0 ≤ root := Real.sqrt_nonneg _
    have square : root ^ 2 = 1 - (a + b) := Real.sq_sqrt gapNonnegative
    have denominatorPositive : 0 < 1 + root := by linarith
    let x := a / (1 + root)
    let y := b / (1 + root)
    have xRange : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg aNonnegative denominatorPositive.le, (div_le_one denominatorPositive).2 (by linarith)⟩
    have yRange : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg bNonnegative denominatorPositive.le, (div_le_one denominatorPositive).2 (by linarith)⟩
    have total : x + y = 1 - root := by
      change a / (1 + root) + b / (1 + root) = 1 - root
      rw [← add_div]
      exact (div_eq_iff denominatorPositive.ne').2 (by nlinarith only [square])
    have factor : 2 - x - y = 1 + root := by linarith only [total]
    have factorReverse : 2 - y - x = 1 + root := by linarith only [total]
    refine ⟨x, y, xRange, yRange, ?_, ?_⟩
    · rw [twoTickFlip, factor]
      exact div_mul_cancel₀ a denominatorPositive.ne'
    · rw [twoTickFlip, factorReverse]
      exact div_mul_cancel₀ b denominatorPositive.ne'

end VerifiedIdent.Causality.BinaryHorizonRoot
