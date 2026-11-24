import GCT.Branching.PairedObservationLaw
import Examples.BranchObservations

namespace GCT.Examples.PairedBranchObservations

open GCT.Branching GCT.Entropy GCT.Examples.BranchObservations

def repeatedRead (branch : Nat) : Bool × Bool := (coarse branch, coarse branch)

private theorem repeated_event_probability (weights : Distribution branches) (event : Finset (Bool × Bool)) :
    eventProbability weights repeatedRead event =
      eventProbability weights coarse (Finset.univ.filter fun reading : Bool => (reading, reading) ∈ event) := by
  unfold eventProbability
  apply Finset.sum_congr
  · ext branch
    simp [repeatedRead]
  · intro _ _
    rfl

theorem repeated_draws_agree_on_pair_events (event : Finset (Bool × Bool)) :
    eventProbability singleDraw repeatedRead event = eventProbability observerWeighted repeatedRead event := by
  rw [repeated_event_probability, repeated_event_probability]
  exact coarse_events_agree _

theorem repeated_draw_true_margins :
    eventProbability singleDraw repeatedRead pairFirstTrue = 1 / 2 ∧
      eventProbability singleDraw repeatedRead pairSecondTrue = 1 / 2 := by
  have coarseTrue : eventProbability singleDraw coarse {true} = 1 / 2 := by
    rw [event_probability_eq_sum, Finset.sum_singleton]
    exact same_support_can_change_coarse_probability.1
  have firstEvent : (Finset.univ.filter fun reading : Bool => (reading, reading) ∈ pairFirstTrue) = {true} := by
    ext reading
    cases reading <;> simp [pairFirstTrue]
  have secondEvent : (Finset.univ.filter fun reading : Bool => (reading, reading) ∈ pairSecondTrue) = {true} := by
    ext reading
    cases reading <;> simp [pairSecondTrue]
  exact ⟨by rw [repeated_event_probability, firstEvent, coarseTrue],
    by rw [repeated_event_probability, secondEvent, coarseTrue]⟩

theorem repeated_draw_equal_probability (weights : Distribution branches) :
    eventProbability weights repeatedRead pairEqual = 1 := by
  have diagonal : ∀ branch ∈ branches, repeatedRead branch ∈ pairEqual := by
    intro branch _
    cases same : coarse branch <;> simp [repeatedRead, same, pairEqual]
  rw [eventProbability, Finset.filter_true_of_mem diagonal]
  exact weights.normalized

noncomputable def independentPairs : Finset (Bool × Bool) :=
  {(false, false), (false, true), (true, false), (true, true)}

noncomputable def independentFair : Distribution independentPairs where
  mass := fun _ => 1 / 4
  nonnegative := fun _ _ => by norm_num
  normalized := by norm_num [independentPairs, Finset.sum_insert]

theorem independent_fair_pair_probabilities :
    eventProbability independentFair id pairFirstTrue = 1 / 2 ∧
      eventProbability independentFair id pairSecondTrue = 1 / 2 ∧
      eventProbability independentFair id pairEqual = 1 / 2 := by
  norm_num [eventProbability, independentFair, independentPairs, pairFirstTrue, pairSecondTrue, pairEqual,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]

theorem same_margins_do_not_determine_pair_law :
    eventProbability singleDraw repeatedRead pairFirstTrue = eventProbability independentFair id pairFirstTrue ∧
      eventProbability singleDraw repeatedRead pairSecondTrue = eventProbability independentFair id pairSecondTrue ∧
      ∃ event, eventProbability singleDraw repeatedRead event ≠ eventProbability independentFair id event := by
  obtain ⟨repeatedFirst, repeatedSecond⟩ := repeated_draw_true_margins
  obtain ⟨independentFirst, independentSecond, independentEqual⟩ := independent_fair_pair_probabilities
  refine ⟨repeatedFirst.trans independentFirst.symm, repeatedSecond.trans independentSecond.symm, pairEqual, ?_⟩
  rw [repeated_draw_equal_probability singleDraw, independentEqual]
  norm_num

theorem first_marginal_cannot_be_omitted :
    let fixedFalse (pair : Bool × Bool) := (false, pair.2)
    let fixedTrue (pair : Bool × Bool) := (true, pair.2)
    eventProbability independentFair fixedFalse pairSecondTrue = eventProbability independentFair fixedTrue pairSecondTrue ∧
      eventProbability independentFair fixedFalse pairEqual = eventProbability independentFair fixedTrue pairEqual ∧
      eventProbability independentFair fixedFalse pairFirstTrue ≠ eventProbability independentFair fixedTrue pairFirstTrue := by
  norm_num [eventProbability, independentFair, independentPairs, pairFirstTrue, pairSecondTrue, pairEqual,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]

theorem second_marginal_cannot_be_omitted :
    let fixedFalse (pair : Bool × Bool) := (pair.1, false)
    let fixedTrue (pair : Bool × Bool) := (pair.1, true)
    eventProbability independentFair fixedFalse pairFirstTrue = eventProbability independentFair fixedTrue pairFirstTrue ∧
      eventProbability independentFair fixedFalse pairEqual = eventProbability independentFair fixedTrue pairEqual ∧
      eventProbability independentFair fixedFalse pairSecondTrue ≠ eventProbability independentFair fixedTrue pairSecondTrue := by
  norm_num [eventProbability, independentFair, independentPairs, pairFirstTrue, pairSecondTrue, pairEqual,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]

end GCT.Examples.PairedBranchObservations
