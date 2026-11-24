import GCT.Branching.ObservationLaw

namespace GCT.Branching

open GCT.Entropy

noncomputable def pairFirstTrue : Finset (Bool × Bool) := {(true, false), (true, true)}

noncomputable def pairSecondTrue : Finset (Bool × Bool) := {(false, true), (true, true)}

noncomputable def pairEqual : Finset (Bool × Bool) := {(false, false), (true, true)}

private noncomputable def pairAtoms : Finset (Bool × Bool) :=
  {(false, false), (false, true), (true, false), (true, true)}

private theorem pair_reading_probabilities_total {branches : Finset Branch}
    (weights : Distribution branches) (observe : Branch → Bool × Bool) :
    readingProbability weights observe (false, false) +
      (readingProbability weights observe (false, true) +
        (readingProbability weights observe (true, false) + readingProbability weights observe (true, true))) =
      1 := by
  have includes (branch : Branch) : observe branch ∈ pairAtoms := by
    rcases observe branch with ⟨first, second⟩
    cases first <;> cases second <;> simp [pairAtoms]
  have total : eventProbability weights observe pairAtoms = 1 := by
    simpa [eventProbability, includes] using weights.normalized
  simpa [event_probability_eq_sum, pairAtoms, Finset.sum_insert] using total

theorem paired_event_probabilities_agree_iff {firstBranches : Finset First} {secondBranches : Finset Second}
    (firstWeights : Distribution firstBranches) (firstRead : First → Bool × Bool)
    (secondWeights : Distribution secondBranches) (secondRead : Second → Bool × Bool) :
    (∀ event, eventProbability firstWeights firstRead event = eventProbability secondWeights secondRead event) ↔
      eventProbability firstWeights firstRead pairFirstTrue = eventProbability secondWeights secondRead pairFirstTrue ∧
      eventProbability firstWeights firstRead pairSecondTrue = eventProbability secondWeights secondRead pairSecondTrue ∧
      eventProbability firstWeights firstRead pairEqual = eventProbability secondWeights secondRead pairEqual := by
  constructor
  · intro all
    exact ⟨all pairFirstTrue, all pairSecondTrue, all pairEqual⟩
  · rintro ⟨first, second, equal⟩
    apply (event_probabilities_agree_iff firstWeights firstRead secondWeights secondRead).mpr
    intro value
    simp [event_probability_eq_sum, pairFirstTrue, pairSecondTrue, pairEqual, Finset.sum_insert] at first second equal
    have firstTotal := pair_reading_probabilities_total firstWeights firstRead
    have secondTotal := pair_reading_probabilities_total secondWeights secondRead
    rcases value with ⟨firstBit, secondBit⟩
    cases firstBit <;> cases secondBit <;> linarith only [first, second, equal, firstTotal, secondTotal]

end GCT.Branching
