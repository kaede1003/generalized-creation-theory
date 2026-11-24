import GCT.Entropy.Categorical

namespace GCT.Energy

open GCT.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} [Fintype State]

noncomputable def expectedAfter (transition : Action → State → Distribution (Finset.univ : Finset State))
    (quantity : State → ℝ) : List Action → State → ℝ
  | [], start => quantity start
  | action :: rest, start =>
    ∑ finish, (transition action start).mass finish * expectedAfter transition quantity rest finish

theorem expected_after_singleton (transition : Action → State → Distribution (Finset.univ : Finset State))
    (quantity : State → ℝ) (action : Action) (start : State) :
    expectedAfter transition quantity [action] start =
      ∑ finish, (transition action start).mass finish * quantity finish :=
  rfl

theorem expected_after_preserves_iff (transition : Action → State → Distribution (Finset.univ : Finset State))
    (quantity : State → ℝ) :
    (∀ actions state, expectedAfter transition quantity actions state = quantity state) ↔
      ∀ action state, ∑ finish, (transition action state).mass finish * quantity finish = quantity state := by
  constructor
  · intro preserves action state
    rw [← expected_after_singleton]
    exact preserves [action] state
  · intro oneStep actions state
    induction actions generalizing state with
    | nil => rfl
    | cons action rest ih => simpa only [expectedAfter, ih] using oneStep action state

theorem expected_after_preserves_of_positive_support
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (quantity : State → ℝ)
    (conserves : ∀ action start finish, 0 < (transition action start).mass finish → quantity finish = quantity start) :
    ∀ actions state, expectedAfter transition quantity actions state = quantity state := by
  apply (expected_after_preserves_iff transition quantity).mpr
  intro action start
  let weights := transition action start
  calc
    (∑ finish, weights.mass finish * quantity finish) = ∑ finish, weights.mass finish * quantity start := by
      apply Finset.sum_congr rfl
      intro finish listed
      by_cases positive : 0 < weights.mass finish
      · rw [conserves action start finish positive]
      · have zero : weights.mass finish = 0 :=
          le_antisymm (le_of_not_gt positive) (weights.nonnegative finish listed)
        simp [zero]
    _ = quantity start := by rw [← Finset.sum_mul, weights.normalized, one_mul]

end GCT.Energy
