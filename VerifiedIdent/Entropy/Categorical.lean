import VerifiedIdent.Entropy.Shannon

namespace VerifiedIdent.Entropy

open scoped BigOperators

structure Distribution (outcomes : Finset Outcome) where
  mass : Outcome → ℝ
  nonnegative : ∀ outcome ∈ outcomes, 0 ≤ mass outcome
  normalized : ∑ outcome ∈ outcomes, mass outcome = 1

noncomputable def categoricalEntropy {outcomes : Finset Outcome}
    (distribution : Distribution outcomes) : ℝ :=
  ∑ outcome ∈ outcomes, Real.negMulLog (distribution.mass outcome)

noncomputable def mixture {cells : Finset Cell} {outcomes : Finset Outcome}
    (weights : Distribution cells) (conditional : Cell → Distribution outcomes) :
    Distribution outcomes where
  mass outcome := ∑ cell ∈ cells, weights.mass cell * (conditional cell).mass outcome
  nonnegative := fun outcome listed =>
    Finset.sum_nonneg fun cell present =>
      mul_nonneg (weights.nonnegative cell present) ((conditional cell).nonnegative outcome listed)
  normalized := by
    calc
      (∑ outcome ∈ outcomes, ∑ cell ∈ cells, weights.mass cell * (conditional cell).mass outcome) =
          ∑ cell ∈ cells, ∑ outcome ∈ outcomes, weights.mass cell * (conditional cell).mass outcome :=
        Finset.sum_comm
      _ = ∑ cell ∈ cells, weights.mass cell := by
        apply Finset.sum_congr rfl
        intro cell _
        rw [← Finset.mul_sum, (conditional cell).normalized, mul_one]
      _ = 1 := weights.normalized

theorem categorical_refinement {cells : Finset Cell} {outcomes : Finset Outcome}
    (weights : Distribution cells) (conditional : Cell → Distribution outcomes) :
    let pooled := mixture weights conditional
    let refined := ∑ cell ∈ cells, weights.mass cell * categoricalEntropy (conditional cell)
    refined ≤ categoricalEntropy pooled ∧
      (refined = categoricalEntropy pooled ↔
        ∀ cell ∈ cells, weights.mass cell ≠ 0 →
          ∀ outcome ∈ outcomes, (conditional cell).mass outcome = pooled.mass outcome) := by
  dsimp only
  let pooled := mixture weights conditional
  let refinedAt (outcome : Outcome) :=
    ∑ cell ∈ cells, weights.mass cell * Real.negMulLog ((conditional cell).mass outcome)
  have coordinate (outcome : Outcome) (listed : outcome ∈ outcomes) :
      refinedAt outcome ≤ Real.negMulLog (pooled.mass outcome) ∧
        (refinedAt outcome = Real.negMulLog (pooled.mass outcome) ↔
          ∀ cell ∈ cells, weights.mass cell ≠ 0 →
            (conditional cell).mass outcome = pooled.mass outcome) := by
    have valid : ∀ cell ∈ cells, (conditional cell).mass outcome ∈ Set.Ici (0 : ℝ) :=
      fun cell _ => (conditional cell).nonnegative outcome listed
    have bound := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum
      weights.nonnegative weights.normalized valid
    have equality := Real.strictConcaveOn_negMulLog.map_sum_eq_iff'
      weights.nonnegative weights.normalized valid
    exact ⟨by simpa only [refinedAt, pooled, mixture, smul_eq_mul] using bound,
      by simpa only [refinedAt, pooled, mixture, smul_eq_mul, eq_comm (a := Real.negMulLog _)]
        using equality⟩
  have reordered :
      (∑ cell ∈ cells, weights.mass cell * categoricalEntropy (conditional cell)) =
        ∑ outcome ∈ outcomes, refinedAt outcome := by
    simp only [categoricalEntropy, refinedAt, Finset.mul_sum]
    exact Finset.sum_comm
  rw [reordered]
  change (∑ outcome ∈ outcomes, refinedAt outcome) ≤
      (∑ outcome ∈ outcomes, Real.negMulLog (pooled.mass outcome)) ∧ _
  have eachBound := fun outcome listed => (coordinate outcome listed).1
  refine ⟨Finset.sum_le_sum eachBound, ?_⟩
  change ((∑ outcome ∈ outcomes, refinedAt outcome) =
      ∑ outcome ∈ outcomes, Real.negMulLog (pooled.mass outcome)) ↔ _
  rw [Finset.sum_eq_sum_iff_of_le eachBound]
  constructor
  · intro allEqual cell included active outcome listed
    exact (coordinate outcome listed).2.1 (allEqual outcome listed) cell included active
  · intro allEqual outcome listed
    exact (coordinate outcome listed).2.2 fun cell included active =>
      allEqual cell included active outcome listed

end VerifiedIdent.Entropy
