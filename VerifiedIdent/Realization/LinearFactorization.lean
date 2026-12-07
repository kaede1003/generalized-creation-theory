import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.StdBasis

namespace VerifiedIdent.Realization

open scoped BigOperators

theorem exists_linear_factor_of_ker_le {K : Type u} {Source : Type v} {Readout : Type w} {Value : Type x}
    [Field K] [AddCommGroup Source] [AddCommGroup Readout] [AddCommGroup Value]
    [Module K Source] [Module K Readout] [Module K Value]
    (observe : Source →ₗ[K] Readout) (target : Source →ₗ[K] Value)
    (vanishes : LinearMap.ker observe ≤ LinearMap.ker target) :
    ∃ score : Readout →ₗ[K] Value, score.comp observe = target := by
  let onRange : LinearMap.range observe →ₗ[K] Value :=
    ((LinearMap.ker observe).liftQ target vanishes).comp observe.quotKerEquivRange.symm.toLinearMap
  obtain ⟨score, extension⟩ := LinearMap.exists_extend onRange
  refine ⟨score, ?_⟩
  apply LinearMap.ext
  intro source
  have applies := LinearMap.congr_fun extension (⟨observe source, ⟨source, rfl⟩⟩ : LinearMap.range observe)
  simpa [onRange] using applies

theorem linear_functional_eq_weighted_sum {K : Type u} {Index : Type v} [Field K] [Fintype Index] [DecidableEq Index]
    (f : (Index → K) →ₗ[K] K) (x : Index → K) : f x = ∑ i, x i * f (Pi.single i 1) := by
  have expansion := congrArg f ((Pi.basisFun K Index).sum_repr x)
  simpa only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] using expansion.symm

/-- A common bound on the absolute column sums bounds the sum of absolute output coordinates. -/
theorem sum_abs_linear_map_apply_le_of_column_sum_le {Input : Type u} {Output : Type v}
    [Fintype Input] [Fintype Output] [DecidableEq Input]
    (linear : (Input → ℝ) →ₗ[ℝ] (Output → ℝ)) (value : Input → ℝ) (bound : ℝ)
    (columns : ∀ input, (∑ output, |linear (Pi.single input 1) output|) ≤ bound) :
    (∑ output, |linear value output|) ≤ bound * ∑ input, |value input| := by
  have coordinates (output : Output) :
      linear value output = ∑ input, value input * linear (Pi.single input 1) output :=
    linear_functional_eq_weighted_sum ((LinearMap.proj output).comp linear) value
  calc
    _ ≤ ∑ output, ∑ input, |value input| * |linear (Pi.single input 1) output| := by
      apply Finset.sum_le_sum
      intro output _
      rw [coordinates]
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun input => value input * linear (Pi.single input 1) output) Finset.univ
    _ = ∑ input, |value input| * ∑ output, |linear (Pi.single input 1) output| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ input, |value input| * bound :=
      Finset.sum_le_sum (fun input _ => mul_le_mul_of_nonneg_left (columns input) (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

end VerifiedIdent.Realization
