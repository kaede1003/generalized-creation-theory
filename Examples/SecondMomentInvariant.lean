import GCT.Energy.SecondMomentInvariant
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.SecondMomentInvariant

open GCT.Causality GCT.Energy GCT.Entropy

abbrev State := Bool × Bool

noncomputable def quantity (state : State) : ℝ :=
  (if state.1 then 1 else 0) + (if state.2 then 1 else 0)

private noncomputable def swap (state : State) : State := (state.2, state.1)

private theorem quantity_swap (state : State) : quantity (swap state) = quantity state := by
  simp [quantity, swap, add_comm]

private noncomputable def fairChoice : Distribution (Finset.univ : Finset Bool) where
  mass _ := 1 / 2
  nonnegative _ _ := by norm_num
  normalized := by
    have all : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [all]
    norm_num [Finset.sum_insert]

noncomputable def transition (_ : Unit) (start : State) : Distribution (Finset.univ : Finset State) :=
  mixture fairChoice (fun swaps => pointDistribution (if swaps then swap start else start))

private theorem transition_mass (action : Unit) (start finish : State) :
    (transition action start).mass finish =
      (1 / 2) * (pointDistribution start).mass finish + (1 / 2) * (pointDistribution (swap start)).mass finish := by
  simp only [transition, mixture, fairChoice]
  have all : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [all]
  simp [Finset.sum_insert]

theorem positive_support_preserves_quantity (action : Unit) (start finish : State)
    (positive : 0 < (transition action start).mass finish) : quantity finish = quantity start := by
  by_cases retained : finish = start
  · rw [retained]
  · by_cases swapped : finish = swap start
    · rw [swapped, quantity_swap]
    · simp [transition_mass, retained, swapped] at positive

theorem one_bit_state_has_two_distinct_half_mass_successors :
    (true, false) ≠ (false, true) ∧
      (transition () (true, false)).mass (true, false) = 1 / 2 ∧
      (transition () (true, false)).mass (false, true) = 1 / 2 := by
  norm_num [transition_mass, swap]

theorem hold_or_swap_preserves_both_moments :
    (∀ actions start, expectedAfter transition quantity actions start = quantity start) ∧
      ∀ actions start, expectedAfter transition (fun state => quantity state ^ 2) actions start = quantity start ^ 2 :=
  (expected_moments_preserve_iff_positive_support transition quantity).mpr positive_support_preserves_quantity

end GCT.Examples.SecondMomentInvariant
