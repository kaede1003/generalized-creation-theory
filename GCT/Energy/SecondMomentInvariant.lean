import GCT.Energy.ExpectedInvariant

namespace GCT.Energy

open GCT.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} [Fintype State]

theorem second_moment_difference_eq_weighted_square_deviation
    (weights : Distribution (Finset.univ : Finset State)) (quantity : State → ℝ) (baseline : ℝ)
    (mean : (∑ finish, weights.mass finish * quantity finish) = baseline) :
    (∑ finish, weights.mass finish * quantity finish ^ 2) - baseline ^ 2 =
      ∑ finish, weights.mass finish * (quantity finish - baseline) ^ 2 := by
  symm
  calc
    (∑ finish, weights.mass finish * (quantity finish - baseline) ^ 2) =
        ∑ finish, (weights.mass finish * quantity finish ^ 2 -
          2 * baseline * (weights.mass finish * quantity finish) + weights.mass finish * baseline ^ 2) := by
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (∑ finish, weights.mass finish * quantity finish ^ 2) - baseline ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        mean, weights.normalized]
      ring

theorem second_moment_nondecreasing_of_preserved_mean
    (weights : Distribution (Finset.univ : Finset State)) (quantity : State → ℝ) (baseline : ℝ)
    (mean : (∑ finish, weights.mass finish * quantity finish) = baseline) :
    baseline ^ 2 ≤ ∑ finish, weights.mass finish * quantity finish ^ 2 := by
  apply sub_nonneg.mp
  rw [second_moment_difference_eq_weighted_square_deviation weights quantity baseline mean]
  exact Finset.sum_nonneg fun finish listed => mul_nonneg (weights.nonnegative finish listed) (sq_nonneg _)

theorem second_moment_preserved_iff_positive_support
    (weights : Distribution (Finset.univ : Finset State)) (quantity : State → ℝ) (baseline : ℝ)
    (mean : (∑ finish, weights.mass finish * quantity finish) = baseline) :
    (∑ finish, weights.mass finish * quantity finish ^ 2) = baseline ^ 2 ↔
      ∀ finish, 0 < weights.mass finish → quantity finish = baseline := by
  have difference := second_moment_difference_eq_weighted_square_deviation weights quantity baseline mean
  constructor
  · intro secondMoment finish positive
    have sumZero : (∑ point, weights.mass point * (quantity point - baseline) ^ 2) = 0 := by
      rw [← difference, secondMoment, sub_self]
    have termsNonnegative (point : State) (listed : point ∈ (Finset.univ : Finset State)) :
        0 ≤ weights.mass point * (quantity point - baseline) ^ 2 :=
      mul_nonneg (weights.nonnegative point listed) (sq_nonneg _)
    have termZero := (Finset.sum_eq_zero_iff_of_nonneg termsNonnegative).mp sumZero finish (Finset.mem_univ finish)
    have squareZero := (mul_eq_zero.mp termZero).resolve_left (ne_of_gt positive)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp squareZero)
  · intro conserves
    apply sub_eq_zero.mp
    rw [difference]
    apply Finset.sum_eq_zero
    intro finish listed
    by_cases positive : 0 < weights.mass finish
    · simp [conserves finish positive]
    · have zero : weights.mass finish = 0 :=
        le_antisymm (le_of_not_gt positive) (weights.nonnegative finish listed)
      simp [zero]

theorem expected_moments_preserve_iff_positive_support
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (quantity : State → ℝ) :
    ((∀ actions state, expectedAfter transition quantity actions state = quantity state) ∧
      (∀ actions state, expectedAfter transition (fun point => quantity point ^ 2) actions state = quantity state ^ 2)) ↔
      ∀ action start finish, 0 < (transition action start).mass finish → quantity finish = quantity start := by
  constructor
  · rintro ⟨mean, secondMoment⟩ action start
    have meanStep := (expected_after_preserves_iff transition quantity).mp mean action start
    have secondMomentStep :=
      (expected_after_preserves_iff transition (fun point => quantity point ^ 2)).mp secondMoment action start
    exact (second_moment_preserved_iff_positive_support (transition action start) quantity (quantity start)
      meanStep).mp secondMomentStep
  · intro conserves
    exact ⟨expected_after_preserves_of_positive_support transition quantity conserves,
      expected_after_preserves_of_positive_support transition (fun point => quantity point ^ 2)
        (fun action start finish positive => congrArg (fun value : ℝ => value ^ 2) (conserves action start finish positive))⟩

end GCT.Energy
