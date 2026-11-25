import GCT.Causality.BinaryWordLaw
import GCT.Entropy.TotalVariationOverlap

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

/-- The distance between binary laws is the absolute difference of their true masses. -/
theorem binary_law_total_variation_eq_abs_true_mass_sub (first second : BinaryLaw) :
    totalVariation first second = |first.mass true - second.mass true| := by
  have complementDifference (x y : ℝ) : 1 - x - (1 - y) = -(x - y) := by ring
  rw [totalVariation, Fintype.sum_bool, binary_law_false_mass first, binary_law_false_mass second,
    complementDifference, abs_neg]
  ring

/-- The overlap of the repeated laws is at least the product of the individual overlaps. -/
theorem binary_word_row_total_variation_le (first second : BinaryLaw) (reads : ℕ) :
    totalVariation (binaryWordChannel id reads first) (binaryWordChannel id reads second) ≤
      1 - (1 - |first.mass true - second.mass true|) ^ reads := by
  let overlap (bit : Bool) := min (first.mass bit) (second.mass bit)
  have overlapNonnegative (bit : Bool) : 0 ≤ overlap bit :=
    le_min (first.nonnegative bit (Finset.mem_univ bit)) (second.nonnegative bit (Finset.mem_univ bit))
  have overlapMass : (∑ bit : Bool, overlap bit) = 1 - |first.mass true - second.mass true| := by
    rw [← binary_law_total_variation_eq_abs_true_mass_sub,
      total_variation_eq_one_sub_sum_min_mass first second, sub_sub_cancel]
  have belowWord (word : Fin reads → Bool) :
      (∏ i, overlap (word i)) ≤
        min ((binaryWordChannel id reads first).mass word) ((binaryWordChannel id reads second).mass word) := by
    apply le_min
    · change (∏ i, overlap (word i)) ≤ ∏ i, first.mass (word i)
      exact Finset.prod_le_prod (fun i _ => overlapNonnegative (word i)) (fun _ _ => min_le_left _ _)
    · change (∏ i, overlap (word i)) ≤ ∏ i, second.mass (word i)
      exact Finset.prod_le_prod (fun i _ => overlapNonnegative (word i)) (fun _ _ => min_le_right _ _)
  rw [total_variation_eq_one_sub_sum_min_mass, ← overlapMass, Fintype.sum_pow]
  exact sub_le_sub_left (Finset.sum_le_sum fun word _ => belowWord word) 1

end GCT.Causality
