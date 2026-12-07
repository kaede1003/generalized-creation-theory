import VerifiedIdent.Entropy.Categorical

namespace VerifiedIdent.Entropy

open scoped BigOperators

theorem exists_distributions_difference_on_finset_of_sum_eq_zero {State : Type u}
    (outcomes : Finset State) (variation : State → ℝ) (zeroTotal : ∑ state ∈ outcomes, variation state = 0)
    (nonzero : ∃ state ∈ outcomes, variation state ≠ 0) :
    ∃ first second : Distribution outcomes, 0 < (∑ state ∈ outcomes, |variation state|) / 2 ∧
      ∀ state ∈ outcomes, variation state =
        ((∑ other ∈ outcomes, |variation other|) / 2) * (first.mass state - second.mass state) := by
  let positivePart (state : State) : ℝ := max (variation state) 0
  let negativePart (state : State) : ℝ := max (-variation state) 0
  have parts (state : State) :
      variation state = positivePart state - negativePart state ∧
        |variation state| = positivePart state + negativePart state := by
    by_cases nonnegative : 0 ≤ variation state
    · simp [positivePart, negativePart, abs_of_nonneg nonnegative,
        max_eq_left nonnegative, max_eq_right (neg_nonpos.mpr nonnegative)]
    · have nonpositive := (lt_of_not_ge nonnegative).le
      simp [positivePart, negativePart, abs_of_nonpos nonpositive,
        max_eq_right nonpositive, max_eq_left (neg_nonneg.mpr nonpositive)]
  have difference (state : State) : variation state = positivePart state - negativePart state := (parts state).1
  have sameTotal : (∑ state ∈ outcomes, positivePart state) = ∑ state ∈ outcomes, negativePart state := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa only [← difference] using zeroTotal
  let scale := ∑ state ∈ outcomes, positivePart state
  have exactScale : scale = (∑ state ∈ outcomes, |variation state|) / 2 := by
    have totalAbs : (∑ state ∈ outcomes, |variation state|) =
        (∑ state ∈ outcomes, positivePart state) + ∑ state ∈ outcomes, negativePart state := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun state _ => (parts state).2
    rw [totalAbs, ← sameTotal]
    change scale = (scale + scale) / 2
    ring
  have totalPositive (part : State → ℝ) (nonnegative : ∀ state ∈ outcomes, 0 ≤ part state)
      (state : State) (included : state ∈ outcomes) (positive : 0 < part state) : 0 < ∑ other ∈ outcomes, part other :=
    positive.trans_le (Finset.single_le_sum nonnegative included)
  have scalePositive : 0 < scale := by
    obtain ⟨state, included, differs⟩ := nonzero
    rcases lt_or_gt_of_ne differs with negative | positive
    · have result := totalPositive negativePart (fun _ _ => le_max_right _ _) state included
        ((neg_pos.mpr negative).trans_le (le_max_left _ _))
      rw [← sameTotal] at result
      exact result
    · exact totalPositive positivePart (fun _ _ => le_max_right _ _) state included
        (positive.trans_le (le_max_left _ _))
  let normalize (part : State → ℝ) (nonnegative : ∀ state ∈ outcomes, 0 ≤ part state)
      (total : ∑ state ∈ outcomes, part state = scale) : Distribution outcomes :=
    { mass := fun state => part state / scale
      nonnegative := fun state included => div_nonneg (nonnegative state included) scalePositive.le
      normalized := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, total, mul_inv_cancel₀ scalePositive.ne'] }
  refine ⟨normalize positivePart (fun _ _ => le_max_right _ _) rfl,
    normalize negativePart (fun _ _ => le_max_right _ _) sameTotal.symm, exactScale ▸ scalePositive, ?_⟩
  rw [← exactScale]
  intro state _
  change variation state = scale * (positivePart state / scale - negativePart state / scale)
  rw [difference state, ← sub_div, mul_comm scale, div_mul_cancel₀ _ scalePositive.ne']

theorem exists_distributions_difference_of_sum_eq_zero {State : Type u} [Fintype State]
    (variation : State → ℝ) (zeroTotal : ∑ state, variation state = 0)
    (nonzero : ∃ state, variation state ≠ 0) :
    ∃ (first second : Distribution (Finset.univ : Finset State)) (scale : ℝ),
      0 < scale ∧ ∀ state, variation state = scale * (first.mass state - second.mass state) := by
  obtain ⟨state, differs⟩ := nonzero
  obtain ⟨first, second, positive, difference⟩ :=
    exists_distributions_difference_on_finset_of_sum_eq_zero Finset.univ variation zeroTotal
      ⟨state, Finset.mem_univ state, differs⟩
  exact ⟨first, second, (∑ state, |variation state|) / 2, positive,
    fun state => difference state (Finset.mem_univ state)⟩

end VerifiedIdent.Entropy
