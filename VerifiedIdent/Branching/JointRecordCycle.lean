import VerifiedIdent.Branching.JointRecordIdentifiability
import VerifiedIdent.Branching.JointRecordSupportGraph

namespace VerifiedIdent.Branching.JointRecord

open SimpleGraph
open scoped BigOperators

variable {Left : Type u} {Right : Type v}

private theorem taggedEdge_eq {e : Left × Right} {l : Left} {r : Right} :
    taggedEdge e = s(Sum.inl l, Sum.inr r) ↔ e = (l, r) := by
  change taggedEdge e = taggedEdge (l, r) ↔ _
  exact taggedEdge.injective.eq_iff

private theorem taggedEdge_eq_reverse {e : Left × Right} {l : Left} {r : Right} :
    taggedEdge e = s(Sum.inr r, Sum.inl l) ↔ e = (l, r) := by
  rw [Sym2.eq_swap (a := Sum.inr r)]
  exact taggedEdge_eq

variable [DecidableEq Left] [DecidableEq Right]
variable {edges : Finset (Left × Right)}

private def stepSign : Sum Left Right → ℝ
  | .inl _ => 1
  | .inr _ => -1

private noncomputable def stepWeight (a b : Sum Left Right) (e : Left × Right) : ℝ :=
  if taggedEdge e = s(a, b) then stepSign a else 0

/-- Signed traversal count, with a positive contribution from each left-to-right step. -/
noncomputable def walkWeight {a b : Sum Left Right} :
    (supportGraph edges).Walk a b → Left × Right → ℝ
  | .nil, _ => 0
  | .cons (u := x) (v := y) _ tail, e => stepWeight x y e + walkWeight tail e

private theorem mass_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E : Finset α} {e : α} (he : e ∈ E) (f : α → β) (x : β) (c : ℝ) :
    (∑ q ∈ E.filter (fun q => f q = x), if q = e then c else 0) =
      if f e = x then c else 0 := by
  simp [Finset.sum_ite_eq', he]

private theorem walkWeight_marginals {a b : Sum Left Right} (p : (supportGraph edges).Walk a b) :
    (∀ l, leftMass edges (walkWeight p) l =
      (if a = .inl l then 1 else 0) - (if b = .inl l then 1 else 0)) ∧
    (∀ r, rightMass edges (walkWeight p) r =
      (if b = .inr r then 1 else 0) - (if a = .inr r then 1 else 0)) := by
  induction p with
  | nil => simp [walkWeight, leftMass, rightMass]
  | @cons a b z adj tail ih =>
    rcases ih with ⟨ihl, ihr⟩
    cases a with
    | inl l =>
      cases b with
      | inl _ => exact False.elim adj
      | inr r =>
        have he : (l, r) ∈ edges := adj
        constructor
        · intro x
          simp only [leftMass, walkWeight, Finset.sum_add_distrib, stepWeight, taggedEdge_eq,
            stepSign]
          rw [mass_single he Prod.fst x 1, ← leftMass, ihl]
          simp [sub_eq_add_neg]
        · intro y
          simp only [rightMass, walkWeight, Finset.sum_add_distrib, stepWeight, taggedEdge_eq,
            stepSign]
          rw [mass_single he Prod.snd y 1, ← rightMass, ihr]
          simp
    | inr r =>
      cases b with
      | inr _ => exact False.elim adj
      | inl l =>
        have he : (l, r) ∈ edges := adj
        constructor
        · intro x
          simp only [leftMass, walkWeight, Finset.sum_add_distrib, stepWeight,
            taggedEdge_eq_reverse, stepSign]
          rw [mass_single he Prod.fst x (-1), ← leftMass, ihl]
          by_cases hx : l = x <;> simp [hx, sub_eq_add_neg, ← add_assoc]
        · intro y
          simp only [rightMass, walkWeight, Finset.sum_add_distrib, stepWeight,
            taggedEdge_eq_reverse, stepSign]
          rw [mass_single he Prod.snd y (-1), ← rightMass, ihr]
          by_cases hy : r = y <;> simp [hy, sub_eq_add_neg, add_comm]

/-- A trail places unit absolute weight on each traversed pair and zero on every other pair. -/
theorem abs_walkWeight_of_isTrail {a b : Sum Left Right} (p : (supportGraph edges).Walk a b)
    (trail : p.IsTrail) (e : Left × Right) :
    |walkWeight p e| = if taggedEdge e ∈ p.edges then 1 else 0 := by
  induction p with
  | nil => simp [walkWeight]
  | @cons a b z adj tail ih =>
    obtain ⟨ht, fresh⟩ := (Walk.cons_isTrail_iff adj tail).mp trail
    by_cases hit : taggedEdge e = s(a, b)
    · have hz := ih ht
      rw [hit, if_neg fresh, abs_eq_zero] at hz
      cases a <;> simp [walkWeight, stepWeight, hit, hz, stepSign]
    · simpa [walkWeight, stepWeight, hit] using ih ht

/-- Closing a walk cancels both endpoint terms in every marginal. -/
theorem walkWeight_balanced {a : Sum Left Right} (p : (supportGraph edges).Walk a a) :
    (∀ l, leftMass edges (walkWeight p) l = 0) ∧
    (∀ r, rightMass edges (walkWeight p) r = 0) := by
  simpa using walkWeight_marginals p

/-- Each simple cycle has a nonzero traversal weight at an allowed pair. -/
theorem exists_nonzero_walkWeight_of_isCycle {a : Sum Left Right}
    (p : (supportGraph edges).Walk a a) (hp : p.IsCycle) :
    ∃ e ∈ edges, walkWeight p e ≠ 0 := by
  obtain ⟨b, adj, tail, rfl⟩ := Walk.not_nil_iff.mp hp.not_nil
  have first (e : Left × Right) (h : taggedEdge e = s(a, b)) :
      walkWeight (.cons adj tail) e ≠ 0 := by
    intro hz
    have hunit := abs_walkWeight_of_isTrail (.cons adj tail) hp.isCircuit.isTrail e
    simp [hz, h] at hunit
  cases a with
  | inl l =>
    cases b with
    | inl _ => exact False.elim adj
    | inr r => exact ⟨(l, r), adj, first _ rfl⟩
  | inr r =>
    cases b with
    | inr _ => exact False.elim adj
    | inl l => exact ⟨(l, r), adj, first _ Sym2.eq_swap⟩

/-- A cycle in the allowed support gives a nonzero signed weight with zero marginal masses. -/
theorem exists_balanced_weights_of_not_acyclic (cycle : ¬ (supportGraph edges).IsAcyclic) :
    ∃ weights : Left × Right → ℝ, (∀ l, leftMass edges weights l = 0) ∧
      (∀ r, rightMass edges weights r = 0) ∧ ∃ e ∈ edges, weights e ≠ 0 := by
  classical
  unfold SimpleGraph.IsAcyclic at cycle
  push_neg at cycle
  obtain ⟨a, p, hp⟩ := cycle
  obtain ⟨hl, hr⟩ := walkWeight_balanced p
  exact ⟨walkWeight p, hl, hr, exists_nonzero_walkWeight_of_isCycle p hp⟩

end VerifiedIdent.Branching.JointRecord
