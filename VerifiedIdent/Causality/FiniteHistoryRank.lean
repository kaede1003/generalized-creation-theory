import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic

namespace VerifiedIdent.Causality.FiniteHistoryRank

open Matrix

variable {State : Type*} [Fintype State] [DecidableEq State]

/-- Each entry is the reported mean at the sum of its two horizon indices. -/
noncomputable def horizonMatrix (dynamics : Matrix State State ℝ)
    (initial : Matrix Unit State ℝ) (readout : Matrix State Unit ℝ)
    (offset rows columns : ℕ) : Matrix (Fin rows) (Fin columns) ℝ :=
  fun i j => (initial * dynamics ^ (offset + i.val + j.val) * readout) () ()

/-- The reported horizon matrix factors through the space of physical states. -/
theorem horizon_matrix_rank_le (dynamics : Matrix State State ℝ)
    (initial : Matrix Unit State ℝ) (readout : Matrix State Unit ℝ)
    (offset rows columns : ℕ) :
    (horizonMatrix dynamics initial readout offset rows columns).rank ≤ Fintype.card State := by
  let left : Matrix (Fin rows) State ℝ := fun i s => (initial * dynamics ^ (offset + i.val)) () s
  let right : Matrix State (Fin columns) ℝ := fun s j => (dynamics ^ j.val * readout) s ()
  have factor : horizonMatrix dynamics initial readout offset rows columns = left * right := by
    ext i j
    change (initial * dynamics ^ (offset + i.val + j.val) * readout) () () =
      ((initial * dynamics ^ (offset + i.val)) * (dynamics ^ j.val * readout)) () ()
    simp only [pow_add, Matrix.mul_assoc]
  rw [factor]
  exact (Matrix.rank_mul_le_left left right).trans (Matrix.rank_le_card_width left)

end VerifiedIdent.Causality.FiniteHistoryRank
