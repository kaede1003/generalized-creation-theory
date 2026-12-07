import VerifiedIdent.Entropy.Categorical

namespace VerifiedIdent.Examples.CategoricalEntropy

open VerifiedIdent.Entropy
open scoped BigOperators

private noncomputable def labels : Finset Nat := {0, 1, 2}

private noncomputable def conditional (cell : Nat) : Distribution labels where
  mass := fun outcome => if outcome = (if cell = 2 then 2 else 0) then 1 else 0
  nonnegative := by
    intro outcome _
    split <;> split <;> norm_num
  normalized := by
    by_cases last : cell = 2 <;> norm_num [labels, Finset.sum_insert, last]

private noncomputable def equalWeights : Distribution labels where
  mass := fun _ => 1 / 3
  nonnegative := fun _ _ => by norm_num
  normalized := by norm_num [labels, Finset.sum_insert]

private noncomputable def twoWeights : Distribution labels where
  mass := fun cell => if cell = 2 then 0 else 1 / 2
  nonnegative := by
    intro cell _
    split <;> norm_num
  normalized := by norm_num [labels, Finset.sum_insert]

example :
    (∑ cell ∈ labels, equalWeights.mass cell * categoricalEntropy (conditional cell)) <
      categoricalEntropy (mixture equalWeights conditional) := by
  have result := categorical_refinement equalWeights conditional
  refine lt_of_le_of_ne result.1 ?_
  intro equal
  have common := result.2.1 equal
  have same := (common 0 (by simp [labels]) (by norm_num [equalWeights]) 0 (by simp [labels])).trans
    (common 2 (by simp [labels]) (by norm_num [equalWeights]) 0 (by simp [labels])).symm
  norm_num [conditional] at same

example :
    (∑ cell ∈ labels, twoWeights.mass cell * categoricalEntropy (conditional cell)) =
      categoricalEntropy (mixture twoWeights conditional) := by
  apply (categorical_refinement twoWeights conditional).2.2
  intro cell _ active outcome _
  have notLast : cell ≠ 2 := by
    intro last
    subst cell
    exact active (by simp [twoWeights])
  by_cases first : outcome = 0 <;>
    norm_num [mixture, labels, Finset.sum_insert, twoWeights, conditional, notLast, first]

end VerifiedIdent.Examples.CategoricalEntropy
