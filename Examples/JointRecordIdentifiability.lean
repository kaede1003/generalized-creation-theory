import GCT.Branching.JointRecordIdentifiability
import GCT.Branching.PairedObservationLaw
import GCT.Entropy.TotalVariation

namespace GCT.Examples.JointRecordIdentifiability

open GCT.Branching GCT.Branching.JointRecord GCT.Entropy
open scoped BigOperators

/-- The three allowed pairs form a path with three edges. -/
noncomputable def threeEdges : Finset (Bool × Bool) :=
  {(true, true), (false, true), (false, false)}

theorem three_edges_leaf_peelable : LeafPeelable threeEdges := by
  unfold threeEdges
  refine LeafPeelable.addLeft (edge := (true, true)) (by simp) ?_
  refine LeafPeelable.addRight (edge := (false, true)) (by simp) ?_
  simpa only [Finset.insert_empty] using
    (LeafPeelable.addLeft (edge := (false, false)) (by simp) LeafPeelable.empty)

theorem three_edge_law_recovery (first second : Distribution threeEdges)
    (leftEq : ∀ bit, leftMass threeEdges first.mass bit = leftMass threeEdges second.mass bit)
    (rightEq : ∀ bit, rightMass threeEdges first.mass bit = rightMass threeEdges second.mass bit) :
    ∀ edge ∈ threeEdges, first.mass edge = second.mass edge :=
  eq_law_masses_of_leafPeelable three_edges_leaf_peelable first second leftEq rightEq

/-- All four Boolean pairs are allowed in the cyclic example. -/
noncomputable def rectangle : Finset (Bool × Bool) :=
  {(false, false), (false, true), (true, false), (true, true)}

theorem rectangle_eq_univ : rectangle = Finset.univ := by
  ext edge
  rcases edge with ⟨left, right⟩
  cases left <;> cases right <;> simp [rectangle]

/-- The law that assigns one half to each equal pair. -/
noncomputable def diagonalLaw : Distribution rectangle where
  mass edge := if edge.1 = edge.2 then 1 / 2 else 0
  nonnegative := by
    intro edge _
    split <;> norm_num
  normalized := by
    norm_num [rectangle, Finset.sum_insert]

/-- The law that assigns one half to each unequal pair. -/
noncomputable def offDiagonalLaw : Distribution rectangle where
  mass edge := if edge.1 = edge.2 then 0 else 1 / 2
  nonnegative := by
    intro edge _
    split <;> norm_num
  normalized := by
    norm_num [rectangle, Finset.sum_insert]

theorem rectangle_fair_marginals (bit : Bool) :
    leftMass rectangle diagonalLaw.mass bit = 1 / 2 ∧
    leftMass rectangle offDiagonalLaw.mass bit = 1 / 2 ∧
    rightMass rectangle diagonalLaw.mass bit = 1 / 2 ∧
    rightMass rectangle offDiagonalLaw.mass bit = 1 / 2 := by
  cases bit <;>
    norm_num [leftMass, rightMass, rectangle, diagonalLaw, offDiagonalLaw,
      Finset.sum_filter, Finset.sum_insert]

theorem rectangle_equality_event :
    eventProbability diagonalLaw id pairEqual = 1 ∧
    eventProbability offDiagonalLaw id pairEqual = 0 := by
  norm_num [eventProbability, rectangle, diagonalLaw, offDiagonalLaw, pairEqual,
    Finset.sum_filter, Finset.sum_insert]

theorem rectangle_total_variation : totalVariation diagonalLaw offDiagonalLaw = 1 := by
  norm_num [totalVariation, rectangle, diagonalLaw, offDiagonalLaw, Finset.sum_insert, abs_of_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

end GCT.Examples.JointRecordIdentifiability
