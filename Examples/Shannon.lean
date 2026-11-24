import GCT.Entropy.Prediction
import GCT.Entropy.Shannon

namespace GCT.Examples.Shannon

open GCT.Entropy

example : Real.binEntropy ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1) = Real.log 2 := by
  have pooled : (1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1 = (2 : ℝ)⁻¹ := by norm_num
  rw [pooled, Real.binEntropy_two_inv]

example : (1 / 2 : ℝ) * Real.binEntropy 0 + (1 - 1 / 2) * Real.binEntropy 1 <
    Real.binEntropy ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1) := by
  have result := binary_refinement (weight := 1 / 2) (first := 0) (second := 1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  refine lt_of_le_of_ne result.1 ?_
  intro equal
  have casesOfEquality := result.2.1 equal
  norm_num at casesOfEquality

example : (1 / 2 : ℝ) * Real.binEntropy 0 + (1 - 1 / 2) * Real.binEntropy (1 / 4) <
    Real.binEntropy ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * (1 / 4)) := by
  have result := binary_refinement (weight := 1 / 2) (first := 0) (second := 1 / 4)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  refine lt_of_le_of_ne result.1 ?_
  intro equal
  have casesOfEquality := result.2.1 equal
  norm_num at casesOfEquality

private def sameMajority : List (Bool × Bool) :=
  [(false, false), (false, false), (false, false), (false, false),
    (true, false), (true, false), (true, false), (true, true)]

example :
    optimalErrors (sameMajority.filter Prod.fst) Prod.snd +
      optimalErrors (sameMajority.filter fun state => !state.1) Prod.snd =
      optimalErrors sameMajority Prod.snd ∧ optimalErrors sameMajority Prod.snd = 1 := by decide

example (first second : ℝ) (firstValid : first ∈ Set.Icc 0 1) (secondValid : second ∈ Set.Icc 0 1) :
    (0 : ℝ) * Real.binEntropy first + (1 - 0) * Real.binEntropy second =
      Real.binEntropy ((0 : ℝ) * first + (1 - 0) * second) :=
  (binary_refinement (weight := 0) (by norm_num [Set.mem_Icc]) firstValid secondValid).2.2 (Or.inl rfl)

open scoped BigOperators

private noncomputable def cells : Finset Nat := {0, 1, 2}

private noncomputable def probability (cell : Nat) : ℝ := if cell = 2 then 1 else 0

private noncomputable def twoWeights (cell : Nat) : ℝ := if cell = 2 then 0 else 1 / 2

private theorem probabilities_valid : ∀ cell ∈ cells, probability cell ∈ Set.Icc 0 1 := by
  intro cell _
  unfold probability
  split <;> norm_num [Set.mem_Icc]

example :
    (∑ cell ∈ cells, (1 / 3 : ℝ) * Real.binEntropy (probability cell)) <
      Real.binEntropy (∑ cell ∈ cells, (1 / 3 : ℝ) * probability cell) := by
  have result := finite_refinement cells (fun _ => (1 / 3 : ℝ)) probability
    (fun _ _ => by norm_num) (by norm_num [cells, Finset.sum_insert]) probabilities_valid
  refine lt_of_le_of_ne result.1 ?_
  intro equal
  have common := result.2.1 equal
  have same := (common 0 (by simp [cells]) (by norm_num)).trans
    (common 2 (by simp [cells]) (by norm_num)).symm
  norm_num [probability] at same

example :
    (∑ cell ∈ cells, twoWeights cell * Real.binEntropy (probability cell)) =
      Real.binEntropy (∑ cell ∈ cells, twoWeights cell * probability cell) := by
  apply (finite_refinement cells twoWeights probability
    (fun cell _ => by unfold twoWeights; split <;> norm_num)
    (by norm_num [cells, Finset.sum_insert, twoWeights]) probabilities_valid).2.2
  intro cell _ nonzero
  have active : cell ≠ 2 := by
    intro last
    subst cell
    exact nonzero (by simp [twoWeights])
  norm_num [cells, Finset.sum_insert, probability, twoWeights, active]

end GCT.Examples.Shannon
