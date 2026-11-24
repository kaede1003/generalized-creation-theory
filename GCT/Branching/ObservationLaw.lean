import GCT.Entropy.Categorical

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

noncomputable def eventProbability {branches : Finset Branch} [DecidableEq Readout]
    (weights : Distribution branches) (observe : Branch → Readout) (event : Finset Readout) : ℝ :=
  ∑ branch ∈ branches with observe branch ∈ event, weights.mass branch

noncomputable def readingProbability {branches : Finset Branch} [DecidableEq Readout]
    (weights : Distribution branches) (observe : Branch → Readout) (reading : Readout) : ℝ :=
  ∑ branch ∈ branches with observe branch = reading, weights.mass branch

theorem event_probability_bounds {branches : Finset Branch} [DecidableEq Readout]
    (weights : Distribution branches) (observe : Branch → Readout) (event : Finset Readout) :
    0 ≤ eventProbability weights observe event ∧ eventProbability weights observe event ≤ 1 := by
  unfold eventProbability
  constructor
  · exact Finset.sum_nonneg fun branch included => weights.nonnegative branch (Finset.mem_filter.mp included).1
  · rw [← weights.normalized]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun branch included _ => weights.nonnegative branch included)

theorem event_probability_eq_sum {branches : Finset Branch} [DecidableEq Readout]
    (weights : Distribution branches) (observe : Branch → Readout) (event : Finset Readout) :
    eventProbability weights observe event = ∑ value ∈ event, readingProbability weights observe value :=
  (Finset.sum_fiberwise_eq_sum_filter branches event observe weights.mass).symm

theorem sum_weighted_by_reading {branches : Finset Branch} [DecidableEq Readout]
    (weights : Distribution branches) (observe : Branch → Readout)
    (payoff : Readout → ℝ) (readings : Finset Readout) (covers : ∀ branch ∈ branches, observe branch ∈ readings) :
    (∑ branch ∈ branches, weights.mass branch * payoff (observe branch)) =
      ∑ reading ∈ readings, readingProbability weights observe reading * payoff reading := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := observe) (t := readings) covers]
  apply Finset.sum_congr rfl
  intro reading _
  rw [readingProbability, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro branch included
  rw [(Finset.mem_filter.mp included).2]

theorem event_probabilities_agree_iff {firstBranches : Finset First} {secondBranches : Finset Second}
    [DecidableEq Readout] (firstWeights : Distribution firstBranches) (firstRead : First → Readout)
    (secondWeights : Distribution secondBranches) (secondRead : Second → Readout) :
    (∀ event, eventProbability firstWeights firstRead event =
      eventProbability secondWeights secondRead event) ↔
    ∀ value, readingProbability firstWeights firstRead value =
      readingProbability secondWeights secondRead value := by
  constructor
  · intro agree value
    simpa only [event_probability_eq_sum, Finset.sum_singleton] using agree {value}
  · intro agree event
    rw [event_probability_eq_sum, event_probability_eq_sum]
    exact Finset.sum_congr rfl (fun value _ => agree value)

end GCT.Branching
