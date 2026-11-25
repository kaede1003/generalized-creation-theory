import GCT.Entropy.TotalVariation

namespace GCT.Entropy

open scoped BigOperators

variable {Outcome : Type u} {outcomes : Finset Outcome}

/-- Finite total variation is symmetric. -/
theorem total_variation_comm (first second : Distribution outcomes) :
    totalVariation first second = totalVariation second first := by
  unfold totalVariation
  congr 1
  apply Finset.sum_congr rfl
  intro outcome _
  exact abs_sub_comm _ _

/-- Finite total variation satisfies the triangle inequality. -/
theorem total_variation_triangle (first middle last : Distribution outcomes) :
    totalVariation first last ≤ totalVariation first middle + totalVariation middle last := by
  have pointwise (outcome : Outcome) :
      |first.mass outcome - last.mass outcome| ≤
        |first.mass outcome - middle.mass outcome| + |middle.mass outcome - last.mass outcome| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (first.mass outcome - middle.mass outcome) (middle.mass outcome - last.mass outcome)
  unfold totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun outcome _ => pointwise outcome) (by norm_num)

end GCT.Entropy
