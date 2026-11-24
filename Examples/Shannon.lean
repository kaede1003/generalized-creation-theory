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

end GCT.Examples.Shannon
