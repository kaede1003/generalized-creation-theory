import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace VerifiedIdent.Entropy

open scoped BigOperators

theorem binary_refinement {weight first second : ℝ}
    (weightValid : weight ∈ Set.Icc 0 1)
    (firstValid : first ∈ Set.Icc 0 1) (secondValid : second ∈ Set.Icc 0 1) :
    weight * Real.binEntropy first + (1 - weight) * Real.binEntropy second ≤
      Real.binEntropy (weight * first + (1 - weight) * second) ∧
    (weight * Real.binEntropy first + (1 - weight) * Real.binEntropy second =
      Real.binEntropy (weight * first + (1 - weight) * second) ↔
      weight = 0 ∨ weight = 1 ∨ first = second) := by
  have weightsSum : weight + (1 - weight) = 1 := by ring
  have concave := Real.strictConcave_binEntropy.concaveOn.2 firstValid secondValid
    weightValid.1 (sub_nonneg.mpr weightValid.2) weightsSum
  refine ⟨by simpa only [smul_eq_mul] using concave, ?_⟩
  constructor
  · intro equal
    by_cases atZero : weight = 0
    · exact Or.inl atZero
    by_cases atOne : weight = 1
    · exact Or.inr (Or.inl atOne)
    by_cases same : first = second
    · exact Or.inr (Or.inr same)
    have strict := Real.strictConcave_binEntropy.2 firstValid secondValid same
      (lt_of_le_of_ne weightValid.1 (fun equal => atZero equal.symm))
      (sub_pos.mpr (lt_of_le_of_ne weightValid.2 atOne)) weightsSum
    have strictInequality :
        weight * Real.binEntropy first + (1 - weight) * Real.binEntropy second <
          Real.binEntropy (weight * first + (1 - weight) * second) := by
      simpa only [smul_eq_mul] using strict
    exact (ne_of_lt strictInequality equal).elim
  · rintro (rfl | rfl | rfl)
    · simp
    · simp
    · simp only [← add_mul, weightsSum, one_mul]

theorem finite_refinement (cells : Finset Cell) (weight probability : Cell → ℝ)
    (nonnegative : ∀ cell ∈ cells, 0 ≤ weight cell)
    (normalized : ∑ cell ∈ cells, weight cell = 1)
    (valid : ∀ cell ∈ cells, probability cell ∈ Set.Icc 0 1) :
    let pooled := ∑ cell ∈ cells, weight cell * probability cell
    let refined := ∑ cell ∈ cells, weight cell * Real.binEntropy (probability cell)
    refined ≤ Real.binEntropy pooled ∧
      (refined = Real.binEntropy pooled ↔
        ∀ cell ∈ cells, weight cell ≠ 0 → probability cell = pooled) := by
  have bound := Real.strictConcave_binEntropy.concaveOn.le_map_sum nonnegative normalized valid
  have equality := Real.strictConcave_binEntropy.map_sum_eq_iff' nonnegative normalized valid
  exact ⟨by simpa only [smul_eq_mul] using bound,
    by simpa only [smul_eq_mul, eq_comm (a := Real.binEntropy _)] using equality⟩

end VerifiedIdent.Entropy
