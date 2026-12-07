import VerifiedIdent.Entropy.Categorical

namespace VerifiedIdent.Entropy

open scoped BigOperators

variable {Outcome : Type u} {outcomes : Finset Outcome}

/-- The total variation distance between two finite distributions on one carrier. -/
noncomputable def totalVariation (first second : Distribution outcomes) : ℝ :=
  (∑ outcome ∈ outcomes, |first.mass outcome - second.mass outcome|) / 2

@[simp] theorem total_variation_self (law : Distribution outcomes) : totalVariation law law = 0 := by
  simp [totalVariation]

theorem total_variation_nonnegative (first second : Distribution outcomes) : 0 ≤ totalVariation first second :=
  div_nonneg (Finset.sum_nonneg fun outcome _ => abs_nonneg (first.mass outcome - second.mass outcome)) (by norm_num)

theorem abs_event_mass_sub_le_total_variation (first second : Distribution outcomes)
    (event : Outcome → Prop) [DecidablePred event] :
    |(∑ outcome ∈ outcomes, if event outcome then first.mass outcome else 0) -
      (∑ outcome ∈ outcomes, if event outcome then second.mass outcome else 0)| ≤ totalVariation first second := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_sub_distrib]
  let difference (outcome : Outcome) := first.mass outcome - second.mass outcome
  change |∑ outcome ∈ outcomes with event outcome, difference outcome| ≤
    (∑ outcome ∈ outcomes, |difference outcome|) / 2
  have total : (∑ outcome ∈ outcomes, difference outcome) = 0 := by
    simp only [difference, Finset.sum_sub_distrib, first.normalized, second.normalized, sub_self]
  have cancels := (Finset.sum_filter_add_sum_filter_not outcomes event difference).trans total
  have onEvent := Finset.abs_sum_le_sum_abs difference (outcomes.filter event)
  have onComplement := Finset.abs_sum_le_sum_abs difference (outcomes.filter fun outcome => ¬ event outcome)
  rw [eq_neg_of_add_eq_zero_right cancels, abs_neg] at onComplement
  have combined := add_le_add onEvent onComplement
  rw [Finset.sum_filter_add_sum_filter_not outcomes event (fun outcome => |difference outcome|)] at combined
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa only [mul_two] using combined)

end VerifiedIdent.Entropy
