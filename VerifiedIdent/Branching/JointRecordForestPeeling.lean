import VerifiedIdent.Branching.JointRecordSupportGraph
import VerifiedIdent.Branching.JointRecordIdentifiability

namespace VerifiedIdent.Branching.JointRecord

open SimpleGraph

/-- A longest path in a forest with at least one edge starts at a leaf. -/
private theorem exists_leaf_of_bounded_paths {V : Type*} {G : SimpleGraph V}
    (forest : G.IsAcyclic) {bound : ℕ}
    (bounded : ∀ {x y : V} (p : G.Walk x y), p.IsPath → p.length ≤ bound)
    {u v : V} (edge : G.Adj u v) :
    ∃ (x y : V), G.Adj x y ∧ ∀ z, G.Adj x z → z = y := by
  classical
  let occurs (n : ℕ) := ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.length = n
  have one : occurs 1 := ⟨u, v, (Path.singleton edge).val, (Path.singleton edge).property, rfl⟩
  have inBound : 1 ≤ bound := bounded _ (Path.singleton edge).property
  obtain ⟨x, y, p, simple, longest⟩ := Nat.findGreatest_spec inBound one
  have maximal {a b : V} (q : G.Walk a b) (hq : q.IsPath) : q.length ≤ p.length := by
    rw [longest]
    exact Nat.le_findGreatest (bounded q hq) (show occurs q.length from ⟨_, _, q, hq, rfl⟩)
  have pos : 1 ≤ p.length := maximal _ (Path.singleton edge).property
  refine ⟨x, p.snd, p.adj_snd (by rw [Walk.nil_iff_length_eq]; omega), ?_⟩
  intro z adjacent
  by_cases hz : z ∈ p.support
  · have same := forest.path_unique (⟨p.takeUntil z hz, simple.takeUntil hz⟩ : G.Path x z)
        (Path.singleton adjacent)
    have first := congrArg (fun q : G.Path x z => q.val.snd) same
    change (p.takeUntil z hz).snd = (Walk.cons adjacent Walk.nil).snd at first
    rw [p.snd_takeUntil adjacent.ne.symm hz, Walk.snd_cons] at first
    exact first.symm
  · have longer := maximal (Walk.cons adjacent.symm p) (simple.cons hz)
    simp only [Walk.length_cons] at longer
    omega

variable {Left : Type u} {Right : Type v} [DecidableEq Left] [DecidableEq Right]

private theorem support_path_length_le {edges : Finset (Left × Right)} {x y : Sum Left Right}
    (p : (supportGraph edges).Walk x y) (simple : p.IsPath) : p.length ≤ edges.card := by
  classical
  have included : p.edges.toFinset ⊆ edges.map taggedEdge := by
    intro e he
    have mem := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [supportGraph_edgeSet] at mem
    exact mem
  have card := Finset.card_le_card included
  simpa [List.toFinset_card_of_nodup simple.isTrail.edges_nodup] using card

/-- Every finite acyclic support allows successive removal of single-incidence pairs. -/
theorem leafPeelable_of_isAcyclic {edges : Finset (Left × Right)}
    (forest : (supportGraph edges).IsAcyclic) : LeafPeelable edges := by
  induction' edges using Finset.strongInductionOn with edges ih
  rcases edges.eq_empty_or_nonempty with rfl | ⟨⟨l, r⟩, allowed⟩
  · exact .empty
  have adj : (supportGraph edges).Adj (Sum.inl l) (Sum.inr r) := allowed
  obtain ⟨x, y, incident, unique⟩ := exists_leaf_of_bounded_paths forest support_path_length_le adj
  have peeled (e : Left × Right) (he : e ∈ edges) : LeafPeelable (edges.erase e) := by
    apply ih _ (Finset.erase_ssubset he)
    intro v walk cycle
    exact forest _ (cycle.mapLe (supportGraph_mono (Finset.erase_subset e edges)))
  cases x with
  | inl a =>
    cases y with
    | inl b => exact False.elim incident
    | inr b =>
      have he : (a, b) ∈ edges := incident
      rw [← Finset.insert_erase he]
      apply LeafPeelable.addLeft _ (peeled _ he)
      rintro ⟨c, d⟩ hcd (rfl : c = a)
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hcd
      exact ne (Prod.ext rfl (Sum.inr.inj (unique (Sum.inr d) mem)))
  | inr b =>
    cases y with
    | inl a =>
      have he : (a, b) ∈ edges := incident
      rw [← Finset.insert_erase he]
      apply LeafPeelable.addRight _ (peeled _ he)
      rintro ⟨c, d⟩ hcd (rfl : d = b)
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hcd
      exact ne (Prod.ext (Sum.inl.inj (unique (Sum.inl c) mem)) rfl)
    | inr a => exact False.elim incident

end VerifiedIdent.Branching.JointRecord
