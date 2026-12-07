import VerifiedIdent.Entropy.Expectation
import VerifiedIdent.Entropy.TotalVariation

namespace VerifiedIdent.Entropy

open scoped BigOperators

/-- Total variation is one minus the mass shared by the two distributions. -/
theorem total_variation_eq_one_sub_sum_min_mass {Outcome : Type u} {outcomes : Finset Outcome}
    (first second : Distribution outcomes) :
    totalVariation first second =
      1 - ∑ outcome ∈ outcomes, min (first.mass outcome) (second.mass outcome) := by
  have absDifference (left right : ℝ) :
      |left - right| = left + right - 2 * min left right := by
    rcases le_total left right with ordered | ordered
    · rw [abs_of_nonpos (sub_nonpos.mpr ordered), min_eq_left ordered]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr ordered), min_eq_right ordered]
      ring
  unfold totalVariation
  simp only [absDifference, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    first.normalized, second.normalized]
  ring

/-- The distance between mixtures with common weights is bounded by the weighted distances. -/
theorem total_variation_mixture_le_expectation {State : Type u} {Outcome : Type v}
    {states : Finset State} {outcomes : Finset Outcome}
    (prior : Distribution states) (first second : State → Distribution outcomes) :
    totalVariation (mixture prior first) (mixture prior second) ≤
      expectation prior (fun state => totalVariation (first state) (second state)) := by
  have pointwise (outcome : Outcome) :
      |(mixture prior first).mass outcome - (mixture prior second).mass outcome| ≤
        ∑ state ∈ states, prior.mass state * |(first state).mass outcome - (second state).mass outcome| := by
    simp only [mixture, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      _ ≤ ∑ state ∈ states, |prior.mass state * ((first state).mass outcome - (second state).mass outcome)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro state included
        rw [abs_mul, abs_of_nonneg (prior.nonnegative state included)]
  calc
    totalVariation (mixture prior first) (mixture prior second) ≤
        (∑ outcome ∈ outcomes, ∑ state ∈ states,
          prior.mass state * |(first state).mass outcome - (second state).mass outcome|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun outcome _ => pointwise outcome) (by norm_num)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [expectation, totalVariation, ← Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul,
        mul_assoc]

end VerifiedIdent.Entropy
