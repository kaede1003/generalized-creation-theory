import VerifiedIdent.Entropy.Categorical

namespace VerifiedIdent.Branching.JointRecord

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Left : Type u} {Right : Type v}

/-- Sum the weights of allowed pairs with the given left record. -/
noncomputable def leftMass [DecidableEq Left] (edges : Finset (Left × Right))
    (weights : Left × Right → ℝ) (x : Left) : ℝ :=
  ∑ edge ∈ edges.filter (fun edge => edge.1 = x), weights edge

/-- Sum the weights of allowed pairs with the given right record. -/
noncomputable def rightMass [DecidableEq Right] (edges : Finset (Left × Right))
    (weights : Left × Right → ℝ) (y : Right) : ℝ :=
  ∑ edge ∈ edges.filter (fun edge => edge.2 = y), weights edge

variable [DecidableEq Left] [DecidableEq Right]

/-- A support can be emptied by removing edges incident to a record of degree one. -/
inductive LeafPeelable : Finset (Left × Right) → Prop
  | empty : LeafPeelable ∅
  | addLeft {edges : Finset (Left × Right)} {edge : Left × Right}
      (fresh : ∀ q ∈ edges, q.1 ≠ edge.1) (peeled : LeafPeelable edges) :
      LeafPeelable (insert edge edges)
  | addRight {edges : Finset (Left × Right)} {edge : Left × Right}
      (fresh : ∀ q ∈ edges, q.2 ≠ edge.2) (peeled : LeafPeelable edges) :
      LeafPeelable (insert edge edges)

private theorem sum_filter_insert {Edge Coordinate : Type*}
    [DecidableEq Edge] [DecidableEq Coordinate] {edges : Finset Edge} {edge : Edge}
    (absent : edge ∉ edges) (record : Edge → Coordinate) (weights : Edge → ℝ) (x : Coordinate) :
    (∑ q ∈ (insert edge edges).filter (fun q => record q = x), weights q) =
      (if record edge = x then weights edge else 0) +
        ∑ q ∈ edges.filter (fun q => record q = x), weights q := by
  simp only [Finset.sum_filter]
  exact Finset.sum_insert absent

private theorem sum_filter_insert_leaf {Edge Coordinate : Type*}
    [DecidableEq Edge] [DecidableEq Coordinate] {edges : Finset Edge} {edge : Edge}
    (record : Edge → Coordinate) (weights : Edge → ℝ)
    (fresh : ∀ q ∈ edges, record q ≠ record edge) :
    (∑ q ∈ (insert edge edges).filter (fun q => record q = record edge), weights q) =
      weights edge := by
  have absent : edge ∉ edges := fun listed => fresh edge listed rfl
  have empty : edges.filter (fun q => record q = record edge) = ∅ := by
    exact Finset.filter_eq_empty_iff.mpr fresh
  rw [sum_filter_insert absent, empty]
  simp

private theorem sum_filter_eq_after_removal {Edge Coordinate : Type*}
    [DecidableEq Edge] [DecidableEq Coordinate] {edges : Finset Edge} {edge : Edge}
    (absent : edge ∉ edges) (record : Edge → Coordinate) {first second : Edge → ℝ}
    (edgeEq : first edge = second edge) (x : Coordinate)
    (massEq : (∑ q ∈ (insert edge edges).filter (fun q => record q = x), first q) =
      ∑ q ∈ (insert edge edges).filter (fun q => record q = x), second q) :
    (∑ q ∈ edges.filter (fun q => record q = x), first q) =
      ∑ q ∈ edges.filter (fun q => record q = x), second q := by
  rw [sum_filter_insert absent, sum_filter_insert absent, edgeEq] at massEq
  exact add_left_cancel massEq

/-- Two sets of real weights with the same marginals agree on every edge of a leaf-peelable support. -/
theorem eq_weights_of_leafPeelable {edges : Finset (Left × Right)} (peeled : LeafPeelable edges)
    (first second : Left × Right → ℝ)
    (leftEq : ∀ x, leftMass edges first x = leftMass edges second x)
    (rightEq : ∀ y, rightMass edges first y = rightMass edges second y) :
    ∀ edge ∈ edges, first edge = second edge := by
  induction peeled with
  | empty =>
    simp
  | @addLeft edges edge fresh _ ih =>
    have absent : edge ∉ edges := fun listed => fresh edge listed rfl
    have edgeEq : first edge = second edge :=
      (sum_filter_insert_leaf Prod.fst first fresh).symm.trans
        ((leftEq edge.1).trans (sum_filter_insert_leaf Prod.fst second fresh))
    intro q listed
    rcases Finset.mem_insert.mp listed with rfl | listed
    · exact edgeEq
    · exact ih
        (fun x => sum_filter_eq_after_removal absent Prod.fst edgeEq x (leftEq x))
        (fun y => sum_filter_eq_after_removal absent Prod.snd edgeEq y (rightEq y)) q listed
  | @addRight edges edge fresh _ ih =>
    have absent : edge ∉ edges := fun listed => fresh edge listed rfl
    have edgeEq : first edge = second edge :=
      (sum_filter_insert_leaf Prod.snd first fresh).symm.trans
        ((rightEq edge.2).trans (sum_filter_insert_leaf Prod.snd second fresh))
    intro q listed
    rcases Finset.mem_insert.mp listed with rfl | listed
    · exact edgeEq
    · exact ih
        (fun x => sum_filter_eq_after_removal absent Prod.fst edgeEq x (leftEq x))
        (fun y => sum_filter_eq_after_removal absent Prod.snd edgeEq y (rightEq y)) q listed

/-- The two marginal mass functions determine the mass of every allowed pair. -/
theorem eq_law_masses_of_leafPeelable {edges : Finset (Left × Right)} (peeled : LeafPeelable edges)
    (first second : Distribution edges)
    (leftEq : ∀ x, leftMass edges first.mass x = leftMass edges second.mass x)
    (rightEq : ∀ y, rightMass edges first.mass y = rightMass edges second.mass y) :
    ∀ edge ∈ edges, first.mass edge = second.mass edge :=
  eq_weights_of_leafPeelable peeled first.mass second.mass leftEq rightEq

end VerifiedIdent.Branching.JointRecord
