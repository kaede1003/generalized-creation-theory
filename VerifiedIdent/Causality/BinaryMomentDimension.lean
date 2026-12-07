import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis

namespace VerifiedIdent.Causality

open scoped BigOperators

theorem exists_nonzero_variation_with_zero_binary_moments {High : Type u} [Fintype High]
    (bias : High → ℝ) (reads : ℕ) (insufficient : reads + 1 < Fintype.card High) :
    ∃ variation : High → ℝ, (∃ state, variation state ≠ 0) ∧
      ∀ k : ℕ, k ≤ reads → (∑ state, variation state * bias state ^ k) = 0 := by
  let moments : (High → ℝ) →ₗ[ℝ] (Fin (reads + 1) → ℝ) :=
    { toFun := fun variation k => ∑ state, variation state * bias state ^ k.val
      map_add' := by
        intro first second
        funext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro scale variation
        funext k
        change (∑ state, (scale * variation state) * bias state ^ k.val) =
          scale * ∑ state, variation state * bias state ^ k.val
        simp only [mul_assoc, Finset.mul_sum] }
  letI : Module.Finite ℝ (Fin (reads + 1) → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ _)
  have notInjective : ¬ Function.Injective moments := by
    intro injective
    have dimensions := LinearMap.finrank_le_finrank_of_injective injective
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ High),
      Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin (reads + 1))), Fintype.card_fin] at dimensions
    exact (not_le_of_gt insufficient) dimensions
  have nontrivialKernel : LinearMap.ker moments ≠ ⊥ := fun equal => notInjective (LinearMap.ker_eq_bot.mp equal)
  obtain ⟨variation, vanishes, nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivialKernel
  refine ⟨variation, ?_, ?_⟩
  · by_contra absent
    apply nonzero
    funext state
    by_contra different
    exact absent ⟨state, different⟩
  · intro k within
    exact congrFun (LinearMap.mem_ker.mp vanishes) (⟨k, Nat.lt_succ_of_le within⟩ : Fin (reads + 1))

end VerifiedIdent.Causality
