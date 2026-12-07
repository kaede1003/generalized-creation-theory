import VerifiedIdent.Entropy.TotalVariationOverlap

namespace VerifiedIdent.Entropy

open scoped BigOperators

/-- A bound on the distance between any two channel rows also bounds the distance between their mixtures. -/
theorem total_variation_mixtures_le_of_row_bound {Input : Type u} {Output : Type v}
    {inputs : Finset Input} {outputs : Finset Output}
    (first second : Distribution inputs) (channel : Input → Distribution outputs) (bound : ℝ)
    (rowsBounded : ∀ x ∈ inputs, ∀ z ∈ inputs, totalVariation (channel x) (channel z) ≤ bound) :
    totalVariation (mixture first channel) (mixture second channel) ≤ bound := by
  let paired : Distribution (inputs ×ˢ inputs) := {
    mass := fun record => first.mass record.1 * second.mass record.2
    nonnegative := fun record included =>
      mul_nonneg (first.nonnegative record.1 (Finset.mem_product.mp included).1)
        (second.nonnegative record.2 (Finset.mem_product.mp included).2)
    normalized := by
      rw [Finset.sum_product, ← first.normalized]
      apply Finset.sum_congr rfl
      intro x _
      change (∑ z ∈ inputs, first.mass x * second.mass z) = first.mass x
      rw [← Finset.mul_sum, second.normalized, mul_one] }
  let firstRow (record : Input × Input) := channel record.1
  let secondRow (record : Input × Input) := channel record.2
  have firstMarginal (output : Output) :
      (mixture paired firstRow).mass output = (mixture first channel).mass output := by
    change (∑ record ∈ inputs ×ˢ inputs, first.mass record.1 * second.mass record.2 *
      (channel record.1).mass output) = ∑ x ∈ inputs, first.mass x * (channel x).mass output
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    change (∑ z ∈ inputs, first.mass x * second.mass z * (channel x).mass output) = _
    calc
      _ = ∑ z ∈ inputs, (first.mass x * (channel x).mass output) * second.mass z :=
        Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
      _ = _ := by rw [← Finset.mul_sum, second.normalized, mul_one]
  have secondMarginal (output : Output) :
      (mixture paired secondRow).mass output = (mixture second channel).mass output := by
    change (∑ record ∈ inputs ×ˢ inputs, first.mass record.1 * second.mass record.2 *
      (channel record.2).mass output) = ∑ z ∈ inputs, second.mass z * (channel z).mass output
    rw [Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    change (∑ x ∈ inputs, first.mass x * second.mass z * (channel z).mass output) = _
    simp_rw [mul_assoc]
    rw [← Finset.sum_mul, first.normalized, one_mul]
  calc
    _ = totalVariation (mixture paired firstRow) (mixture paired secondRow) := by
      simp only [totalVariation, firstMarginal, secondMarginal]
    _ ≤ expectation paired (fun record => totalVariation (firstRow record) (secondRow record)) :=
      total_variation_mixture_le_expectation paired firstRow secondRow
    _ ≤ expectation paired (fun _ => bound) := by
      apply Finset.sum_le_sum
      intro record included
      obtain ⟨firstListed, secondListed⟩ := Finset.mem_product.mp included
      exact mul_le_mul_of_nonneg_left (rowsBounded record.1 firstListed record.2 secondListed)
        (paired.nonnegative record included)
    _ = bound := by rw [expectation, ← Finset.sum_mul, paired.normalized, one_mul]

end VerifiedIdent.Entropy
