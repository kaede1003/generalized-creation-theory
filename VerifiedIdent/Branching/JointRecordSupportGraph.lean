import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace VerifiedIdent.Branching.JointRecord

variable {Left : Type u} {Right : Type v}

/-- Legal record pairs form the edges between the two tagged record domains. -/
noncomputable def supportGraph (edges : Finset (Left × Right)) : SimpleGraph (Sum Left Right) where
  Adj x y := match x, y with
    | .inl l, .inr r => (l, r) ∈ edges
    | .inr r, .inl l => (l, r) ∈ edges
    | _, _ => False
  symm := by
    intro x y
    cases x <;> cases y <;> exact id
  loopless := by
    intro x
    cases x <;> exact fun h => h

@[simp] theorem supportGraph_adj_inl_inr (edges : Finset (Left × Right)) (l : Left) (r : Right) :
    (supportGraph edges).Adj (Sum.inl l) (Sum.inr r) ↔ (l, r) ∈ edges :=
  Iff.rfl

@[simp] theorem supportGraph_adj_inr_inl (edges : Finset (Left × Right)) (r : Right) (l : Left) :
    (supportGraph edges).Adj (Sum.inr r) (Sum.inl l) ↔ (l, r) ∈ edges :=
  Iff.rfl

@[simp] theorem supportGraph_not_adj_inl_inl (edges : Finset (Left × Right)) (l l' : Left) :
    ¬ (supportGraph edges).Adj (Sum.inl l) (Sum.inl l') :=
  fun h => h

@[simp] theorem supportGraph_not_adj_inr_inr (edges : Finset (Left × Right)) (r r' : Right) :
    ¬ (supportGraph edges).Adj (Sum.inr r) (Sum.inr r') :=
  fun h => h

theorem supportGraph_mono {edges more : Finset (Left × Right)} (included : edges ⊆ more) :
    supportGraph edges ≤ supportGraph more := by
  intro x y h
  cases x <;> cases y
  · exact h
  · exact included h
  · exact included h
  · exact h

/-- Embed the allowed pair carrier into unordered pairs of tagged records. -/
noncomputable def taggedEdge : (Left × Right) ↪ Sym2 (Sum Left Right) where
  toFun e := s(Sum.inl e.1, Sum.inr e.2)
  inj' := by
    intro e f h
    rcases Sym2.eq_iff.mp h with direct | reverse
    · exact Prod.ext (Sum.inl.inj direct.1) (Sum.inr.inj direct.2)
    · cases reverse.1

theorem supportGraph_edgeSet (edges : Finset (Left × Right)) :
    (supportGraph edges).edgeSet = ↑(edges.map taggedEdge) := by
  ext q
  induction q using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · intro adjacent
      cases x <;> cases y
      · exact False.elim adjacent
      · exact Finset.mem_map.mpr ⟨_, adjacent, rfl⟩
      · exact Finset.mem_map.mpr ⟨_, adjacent, Sym2.eq_swap⟩
      · exact False.elim adjacent
    · intro included
      obtain ⟨e, he, hxy⟩ := Finset.mem_map.mp included
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact he

end VerifiedIdent.Branching.JointRecord
