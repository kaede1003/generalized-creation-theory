import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.StdBasis

namespace GCT.Realization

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

end GCT.Realization
