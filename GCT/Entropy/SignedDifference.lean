import GCT.Entropy.Categorical

namespace GCT.Entropy

open scoped BigOperators

theorem exists_distributions_difference_of_sum_eq_zero {State : Type u} [Fintype State]
    (variation : State → ℝ) (zeroTotal : ∑ state, variation state = 0)
    (nonzero : ∃ state, variation state ≠ 0) :
    ∃ (first second : Distribution (Finset.univ : Finset State)) (scale : ℝ),
      0 < scale ∧ ∀ state, variation state = scale * (first.mass state - second.mass state) := by
  let positivePart (state : State) : ℝ := max (variation state) 0
  let negativePart (state : State) : ℝ := max (-variation state) 0
  have difference (state : State) : variation state = positivePart state - negativePart state := by
    by_cases nonnegative : 0 ≤ variation state
    · simp [positivePart, negativePart, max_eq_left nonnegative, max_eq_right (neg_nonpos.mpr nonnegative)]
    · have nonpositive := (lt_of_not_ge nonnegative).le
      simp [positivePart, negativePart, max_eq_right nonpositive, max_eq_left (neg_nonneg.mpr nonpositive)]
  have sameTotal : (∑ state, positivePart state) = ∑ state, negativePart state := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa only [← difference] using zeroTotal
  let scale := ∑ state, positivePart state
  have totalPositive (part : State → ℝ) (nonnegative : ∀ state, 0 ≤ part state)
      (state : State) (positive : 0 < part state) : 0 < ∑ other, part other :=
    positive.trans_le (Finset.single_le_sum (fun other _ => nonnegative other) (Finset.mem_univ state))
  have scalePositive : 0 < scale := by
    obtain ⟨state, differs⟩ := nonzero
    rcases lt_or_gt_of_ne differs with negative | positive
    · have result := totalPositive negativePart (fun _ => le_max_right _ _) state
        ((neg_pos.mpr negative).trans_le (le_max_left _ _))
      rw [← sameTotal] at result
      exact result
    · exact totalPositive positivePart (fun _ => le_max_right _ _) state
        (positive.trans_le (le_max_left _ _))
  let normalize (part : State → ℝ) (nonnegative : ∀ state, 0 ≤ part state)
      (total : ∑ state, part state = scale) : Distribution (Finset.univ : Finset State) :=
    { mass := fun state => part state / scale
      nonnegative := fun state _ => div_nonneg (nonnegative state) scalePositive.le
      normalized := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, total, mul_inv_cancel₀ scalePositive.ne'] }
  refine ⟨normalize positivePart (fun _ => le_max_right _ _) rfl,
    normalize negativePart (fun _ => le_max_right _ _) sameTotal.symm, scale, scalePositive, ?_⟩
  intro state
  change variation state = scale * (positivePart state / scale - negativePart state / scale)
  rw [difference state, ← sub_div, mul_comm scale, div_mul_cancel₀ _ scalePositive.ne']

end GCT.Entropy
