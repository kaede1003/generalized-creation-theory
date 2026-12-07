import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Examples.BranchObservations

open VerifiedIdent.Branching VerifiedIdent.Entropy

noncomputable def branches : Finset Nat := {0, 1, 2}

private noncomputable def threeWeights (first second third : ℝ)
    (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second) (thirdNonnegative : 0 ≤ third)
    (sumsToOne : first + second + third = 1) : Distribution branches where
  mass := fun branch => if branch = 0 then first else if branch = 1 then second else third
  nonnegative := by
    intro branch _
    split
    · exact firstNonnegative
    · split
      · exact secondNonnegative
      · exact thirdNonnegative
  normalized := by
    simpa [branches, Finset.sum_insert, add_assoc] using sumsToOne

noncomputable def singleDraw : Distribution branches :=
  threeWeights (1 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def observerWeighted : Distribution branches :=
  threeWeights (1 / 8) (3 / 8) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def changedCoarse : Distribution branches :=
  threeWeights (1 / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def coarse (branch : Nat) : Bool := branch == 2

def withTag (branch : Nat) : Bool × Bool := (coarse branch, branch == 0)

theorem models_share_positive_support (branch : Nat) (listed : branch ∈ branches) :
    0 < singleDraw.mass branch ∧ 0 < observerWeighted.mass branch ∧ 0 < changedCoarse.mass branch := by
  simp [branches] at listed
  rcases listed with rfl | rfl | rfl <;>
    norm_num [singleDraw, observerWeighted, changedCoarse, threeWeights]

theorem coarse_events_agree (event : Finset Bool) :
    eventProbability singleDraw coarse event = eventProbability observerWeighted coarse event := by
  apply (event_probabilities_agree_iff singleDraw coarse observerWeighted coarse).mpr _ event
  intro reading
  cases reading <;>
    norm_num [readingProbability, branches, coarse, Finset.filter_insert, Finset.filter_singleton,
      Finset.sum_insert, singleDraw, observerWeighted, threeWeights]

theorem tag_probabilities_differ :
    readingProbability singleDraw withTag (false, true) = 1 / 4 ∧
      readingProbability observerWeighted withTag (false, true) = 1 / 8 := by
  norm_num [readingProbability, branches, withTag, coarse, Finset.filter_insert, Finset.filter_singleton,
    Finset.sum_insert, singleDraw, observerWeighted, threeWeights]

theorem same_support_can_change_coarse_probability :
    readingProbability singleDraw coarse true = 1 / 2 ∧
      readingProbability changedCoarse coarse true = 1 / 4 := by
  norm_num [readingProbability, branches, coarse, Finset.filter_insert, Finset.filter_singleton,
    Finset.sum_insert, singleDraw, changedCoarse, threeWeights]

end VerifiedIdent.Examples.BranchObservations
