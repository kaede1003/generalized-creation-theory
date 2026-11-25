import GCT.Branching.ObservationDiscrimination
import GCT.Branching.ObservationLaw

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {Outcome : Type u} [Fintype Outcome]

/-- Among distinct normalized laws, some event is strictly more probable under the second law. -/
theorem exists_event_probability_lt_iff_ne
    (lower higher : Distribution (Finset.univ : Finset Outcome)) :
    (∃ event : Outcome → Prop, predicateProbability lower event < predicateProbability higher event) ↔
      lower ≠ higher := by
  constructor
  · rintro ⟨event, ordered⟩ rfl
    exact (lt_irrefl _) ordered
  · intro different
    classical
    have someGreater : ∃ outcome, lower.mass outcome < higher.mass outcome := by
      by_contra noGreater
      have ordered (outcome : Outcome) : higher.mass outcome ≤ lower.mass outcome :=
        le_of_not_gt (not_exists.mp noGreater outcome)
      have sameTotal : (∑ outcome, higher.mass outcome) = ∑ outcome, lower.mass outcome :=
        higher.normalized.trans lower.normalized.symm
      apply different
      apply distribution_eq_of_mass
      funext outcome
      exact ((Finset.sum_eq_sum_iff_of_le (fun outcome _ => ordered outcome)).mp
        sameTotal outcome (Finset.mem_univ outcome)).symm
    obtain ⟨outcome, ordered⟩ := someGreater
    have singleton (law : Distribution (Finset.univ : Finset Outcome)) :
        predicateProbability law (fun value => value = outcome) = law.mass outcome := by
      rw [predicate_probability_eq_sum_ite]
      exact Fintype.sum_ite_eq' outcome law.mass
    exact ⟨fun value => value = outcome, by simpa only [singleton] using ordered⟩

/-- For distinct laws, sufficiently many independent draws make both midpoint errors arbitrarily small. -/
theorem exists_midpoint_errors_le
    (lower higher : Distribution (Finset.univ : Finset Outcome)) (different : lower ≠ higher)
    (tolerance : ℝ) (tolerancePositive : 0 < tolerance) :
    ∃ (event : Outcome → Prop) (count : ℕ), 0 < count ∧
      predicateProbability lower event < predicateProbability higher event ∧
      predicateProbability (independentSamples lower count)
        (ChoosesHigherAtMidpoint event (predicateProbability lower event) (predicateProbability higher event)) ≤ tolerance ∧
      predicateProbability (independentSamples higher count)
        (fun sample => ¬ ChoosesHigherAtMidpoint event (predicateProbability lower event)
          (predicateProbability higher event) sample) ≤ tolerance := by
  obtain ⟨event, ordered⟩ := (exists_event_probability_lt_iff_ne lower higher).mpr different
  let p := predicateProbability lower event
  let q := predicateProbability higher event
  let gapSquared := (q - p) ^ 2
  let lowerNumerator := 4 * p * (1 - p)
  let higherNumerator := 4 * q * (1 - q)
  have gapPositive : 0 < gapSquared := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt ordered))
  obtain ⟨n, large⟩ := exists_nat_gt (max lowerNumerator higherNumerator / (tolerance * gapSquared))
  let count := n + 1
  have countPositive : 0 < count := Nat.succ_pos n
  have larger : max lowerNumerator higherNumerator / (tolerance * gapSquared) < (count : ℝ) :=
    large.trans_le (Nat.cast_le.mpr (Nat.le_succ n))
  have dominates : max lowerNumerator higherNumerator ≤ (count : ℝ) * (tolerance * gapSquared) :=
    ((div_lt_iff₀ (mul_pos tolerancePositive gapPositive)).mp larger).le
  have threshold (numerator : ℝ) (bounded : numerator ≤ max lowerNumerator higherNumerator) :
      numerator / ((count : ℝ) * gapSquared) ≤ tolerance := by
    rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr countPositive) gapPositive)]
    calc
      numerator ≤ max lowerNumerator higherNumerator := bounded
      _ ≤ (count : ℝ) * (tolerance * gapSquared) := dominates
      _ = tolerance * ((count : ℝ) * gapSquared) := by ac_rfl
  obtain ⟨lowerError, higherError⟩ := event_midpoint_error_bounds lower higher event ordered count countPositive
  exact ⟨event, count, countPositive, ordered,
    lowerError.trans (threshold lowerNumerator (le_max_left _ _)),
    higherError.trans (threshold higherNumerator (le_max_right _ _))⟩

end GCT.Branching
