import VerifiedIdent.Branching.JointRecordForestPeeling
import VerifiedIdent.Branching.JointRecordCycle
import VerifiedIdent.Entropy.TotalVariation

namespace VerifiedIdent.Branching.JointRecord

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Left : Type u} {Right : Type v} [DecidableEq Left] [DecidableEq Right]

private theorem lift_zero_sum {Edge Side : Type*} [DecidableEq Edge] [DecidableEq Side]
    {edges sub : Finset Edge} (included : sub ⊆ edges) (side : Edge → Side)
    (weights : Edge → ℝ) (x : Side) :
    (∑ e ∈ edges.filter (fun e => side e = x), if e ∈ sub then weights e else 0) =
      ∑ e ∈ sub.filter (fun e => side e = x), weights e := by
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_subset included (f := fun e =>
    if side e = x then (if e ∈ sub then weights e else 0) else 0)]
  · exact Finset.sum_congr rfl (fun e he => by simp only [if_pos he])
  · intro e _ he
    simp [he]

/-- Any nonzero balanced signed weight yields two disjoint probability laws.
The laws are carried by the larger set, with zero mass outside the smaller one. -/
theorem disjoint_laws_of_balanced_weights {edges sub : Finset (Left × Right)}
    (included : sub ⊆ edges) {weights : Left × Right → ℝ}
    (leftZero : ∀ l, leftMass sub weights l = 0)
    (rightZero : ∀ r, rightMass sub weights r = 0)
    (nonzero : ∃ e ∈ sub, weights e ≠ 0) :
    ∃ first second : Distribution edges,
      (∀ l, leftMass edges first.mass l = leftMass edges second.mass l) ∧
      (∀ r, rightMass edges first.mass r = rightMass edges second.mass r) ∧
      (∀ e, e ∉ sub → first.mass e = 0 ∧ second.mass e = 0) ∧
      totalVariation first second = 1 := by
  let signed (e : Left × Right) := if e ∈ sub then weights e else 0
  let pos (e : Left × Right) := max (signed e) 0
  let neg (e : Left × Right) := max (-signed e) 0
  have posNonneg (e : Left × Right) : 0 ≤ pos e := le_max_right _ _
  have negNonneg (e : Left × Right) : 0 ≤ neg e := le_max_right _ _
  have posDecomp (e : Left × Right) : pos e - neg e = signed e := by
    by_cases h : 0 ≤ signed e
    · simp [pos, neg, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' : signed e ≤ 0 := le_of_lt (lt_of_not_ge h)
      simp [pos, neg, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
  have onLeft (l : Left) : leftMass edges signed l = 0 := by
    exact (lift_zero_sum included Prod.fst weights l).trans (leftZero l)
  have onRight (r : Right) : rightMass edges signed r = 0 := by
    exact (lift_zero_sum included Prod.snd weights r).trans (rightZero r)
  have net : ∑ e ∈ edges, signed e = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem Prod.fst he) signed]
    exact Finset.sum_eq_zero (fun l _ => onLeft l)
  have parts (set : Finset (Left × Right)) (zero : ∑ e ∈ set, signed e = 0) :
      ∑ e ∈ set, pos e = ∑ e ∈ set, neg e := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa only [posDecomp] using zero
  have sameTotal := parts edges net
  let total := ∑ e ∈ edges, pos e
  have totalPos : 0 < total := by
    obtain ⟨e, listed, hne⟩ := nonzero
    have nz : signed e ≠ 0 := by simpa [signed, listed] using hne
    rcases lt_or_gt_of_ne nz with lt | gt
    · change 0 < ∑ q ∈ edges, pos q
      rw [sameTotal]
      exact Finset.sum_pos' (fun q _ => negNonneg q)
        ⟨e, included listed, lt_of_lt_of_le (neg_pos.mpr lt) (le_max_left _ _)⟩
    · exact Finset.sum_pos' (fun q _ => posNonneg q)
        ⟨e, included listed, lt_of_lt_of_le gt (le_max_left _ _)⟩
  let first : Distribution edges :=
    ⟨fun e => pos e * total⁻¹, fun e _ => mul_nonneg (posNonneg e) (inv_nonneg.mpr totalPos.le),
      by rw [← Finset.sum_mul]; exact mul_inv_cancel₀ (ne_of_gt totalPos)⟩
  let second : Distribution edges :=
    ⟨fun e => neg e * total⁻¹, fun e _ => mul_nonneg (negNonneg e) (inv_nonneg.mpr totalPos.le),
      by rw [← Finset.sum_mul, ← sameTotal]; exact mul_inv_cancel₀ (ne_of_gt totalPos)⟩
  refine ⟨first, second, ?_, ?_, ?_, ?_⟩
  · intro l
    change (∑ e ∈ edges.filter (fun e => e.1 = l), pos e * total⁻¹) =
      ∑ e ∈ edges.filter (fun e => e.1 = l), neg e * total⁻¹
    rw [← Finset.sum_mul, ← Finset.sum_mul, parts _ (onLeft l)]
  · intro r
    change (∑ e ∈ edges.filter (fun e => e.2 = r), pos e * total⁻¹) =
      ∑ e ∈ edges.filter (fun e => e.2 = r), neg e * total⁻¹
    rw [← Finset.sum_mul, ← Finset.sum_mul, parts _ (onRight r)]
  · intro e outside
    change pos e * total⁻¹ = 0 ∧ neg e * total⁻¹ = 0
    simp [pos, neg, signed, outside]
  · have absDiff (e : Left × Right) :
        |first.mass e - second.mass e| = first.mass e + second.mass e := by
      change |pos e * total⁻¹ - neg e * total⁻¹| =
        pos e * total⁻¹ + neg e * total⁻¹
      by_cases h : 0 ≤ signed e
      · have hn : neg e = 0 := max_eq_right (neg_nonpos.mpr h)
        rw [hn, zero_mul, sub_zero, add_zero, abs_of_nonneg
          (mul_nonneg (posNonneg e) (inv_nonneg.mpr totalPos.le))]
      · have hp : pos e = 0 := max_eq_right (le_of_lt (lt_of_not_ge h))
        rw [hp, zero_mul, zero_sub, zero_add, abs_neg, abs_of_nonneg
          (mul_nonneg (negNonneg e) (inv_nonneg.mpr totalPos.le))]
    unfold totalVariation
    simp_rw [absDiff]
    rw [Finset.sum_add_distrib, first.normalized, second.normalized]
    norm_num

private theorem sum_on_subset_of_support {Edge Side : Type*}
    [DecidableEq Edge] [DecidableEq Side] {edges sub : Finset Edge} (included : sub ⊆ edges)
    (side : Edge → Side) (weights : Edge → ℝ)
    (outsideZero : ∀ e ∈ edges, e ∉ sub → weights e = 0) (x : Side) :
    (∑ e ∈ sub.filter (fun e => side e = x), weights e) =
      ∑ e ∈ edges.filter (fun e => side e = x), weights e := by
  apply Finset.sum_subset
  · intro e listed
    obtain ⟨allowed, coordinateEq⟩ := Finset.mem_filter.mp listed
    exact Finset.mem_filter.mpr ⟨included allowed, coordinateEq⟩
  · intro e listed outside
    obtain ⟨allowed, coordinateEq⟩ := Finset.mem_filter.mp listed
    exact outsideZero e allowed (fun here => outside (Finset.mem_filter.mpr ⟨here, coordinateEq⟩))

/-- The two laws obtained from a particular simple cycle have no mass off that cycle. -/
theorem disjoint_laws_of_cycle {edges : Finset (Left × Right)} {a : Sum Left Right}
    (walk : (supportGraph edges).Walk a a) (cycle : walk.IsCycle) :
    ∃ first second : Distribution edges,
      (∀ l, leftMass edges first.mass l = leftMass edges second.mass l) ∧
      (∀ r, rightMass edges first.mass r = rightMass edges second.mass r) ∧
      (∀ e, taggedEdge e ∉ walk.edges → first.mass e = 0 ∧ second.mass e = 0) ∧
      totalVariation first second = 1 := by
  classical
  let traveled := edges.filter fun e => taggedEdge e ∈ walk.edges
  have included : traveled ⊆ edges := Finset.filter_subset _ _
  have zeroOff (e : Left × Right) (outside : taggedEdge e ∉ walk.edges) :
      walkWeight walk e = 0 := by
    have absWeight := abs_walkWeight_of_isTrail walk cycle.isCircuit.isTrail e
    rw [if_neg outside, abs_eq_zero] at absWeight
    exact absWeight
  have truncated (e : Left × Right) (allowed : e ∈ edges) (outside : e ∉ traveled) :
      walkWeight walk e = 0 :=
    zeroOff e (fun here => outside (Finset.mem_filter.mpr ⟨allowed, here⟩))
  obtain ⟨leftZero, rightZero⟩ := walkWeight_balanced walk
  obtain ⟨e, allowed, nonzero⟩ := exists_nonzero_walkWeight_of_isCycle walk cycle
  have traversed : e ∈ traveled := by
    refine Finset.mem_filter.mpr ⟨allowed, ?_⟩
    by_contra outside
    exact nonzero (zeroOff e outside)
  obtain ⟨first, second, leftEq, rightEq, outside, distance⟩ :=
    disjoint_laws_of_balanced_weights included
      (fun l => (sum_on_subset_of_support included Prod.fst _ truncated l).trans (leftZero l))
      (fun r => (sum_on_subset_of_support included Prod.snd _ truncated r).trans (rightZero r)) ⟨e, traversed, nonzero⟩
  exact ⟨first, second, leftEq, rightEq,
    fun e he => outside e (fun here => he (Finset.mem_filter.mp here).2), distance⟩

theorem disjoint_laws_of_not_acyclic {edges : Finset (Left × Right)}
    (cycle : ¬ (supportGraph edges).IsAcyclic) :
    ∃ first second : Distribution edges,
      (∀ l, leftMass edges first.mass l = leftMass edges second.mass l) ∧
      (∀ r, rightMass edges first.mass r = rightMass edges second.mass r) ∧
      totalVariation first second = 1 := by
  classical
  unfold SimpleGraph.IsAcyclic at cycle
  push_neg at cycle
  obtain ⟨a, walk, closed⟩ := cycle
  obtain ⟨first, second, leftEq, rightEq, _, distance⟩ := disjoint_laws_of_cycle walk closed
  exact ⟨first, second, leftEq, rightEq, distance⟩

omit [DecidableEq Left] [DecidableEq Right] in
private theorem distance_eq_zero_of_edgewise {edges : Finset (Left × Right)}
    {first second : Distribution edges} (same : ∀ e ∈ edges, first.mass e = second.mass e) :
    totalVariation first second = 0 := by
  unfold totalVariation
  rw [Finset.sum_eq_zero (fun e he => by rw [same e he, sub_self, abs_zero]), zero_div]

theorem leafPeelable_iff_isAcyclic (edges : Finset (Left × Right)) :
    LeafPeelable edges ↔ (supportGraph edges).IsAcyclic := by
  refine ⟨fun peeled => by_contra fun cycle => ?_, leafPeelable_of_isAcyclic⟩
  obtain ⟨first, second, leftEq, rightEq, distance⟩ := disjoint_laws_of_not_acyclic cycle
  have zero := distance_eq_zero_of_edgewise
    (eq_law_masses_of_leafPeelable peeled first second leftEq rightEq)
  rw [distance] at zero
  norm_num at zero

/-- The two marginals and the measured atom probabilities identify every allowed atom. -/
def IdentifiesJoint (edges measured : Finset (Left × Right)) : Prop :=
  ∀ first second : Distribution edges,
    (∀ l, leftMass edges first.mass l = leftMass edges second.mass l) →
    (∀ r, rightMass edges first.mass r = rightMass edges second.mass r) →
    (∀ e ∈ measured, first.mass e = second.mass e) →
    ∀ e ∈ edges, first.mass e = second.mass e

private theorem sum_unmeasured_eq {Edge Side : Type*} [DecidableEq Edge] [DecidableEq Side]
    {edges measured : Finset Edge} (allowed : measured ⊆ edges) (side : Edge → Side)
    {first second : Edge → ℝ} (measuredEq : ∀ e ∈ measured, first e = second e)
    (x : Side) (sumEq : (∑ e ∈ edges.filter (fun e => side e = x), first e) =
      ∑ e ∈ edges.filter (fun e => side e = x), second e) :
    (∑ e ∈ (edges \ measured).filter (fun e => side e = x), first e) =
      ∑ e ∈ (edges \ measured).filter (fun e => side e = x), second e := by
  simp only [Finset.sum_filter] at ⊢ sumEq
  rw [← Finset.sum_sdiff allowed (f := fun e => if side e = x then first e else 0),
      ← Finset.sum_sdiff allowed (f := fun e => if side e = x then second e else 0)] at sumEq
  have agreed : (∑ e ∈ measured, if side e = x then first e else 0) =
      ∑ e ∈ measured, if side e = x then second e else 0 :=
    Finset.sum_congr rfl (fun e he => by rw [measuredEq e he])
  rw [agreed] at sumEq
  exact add_right_cancel sumEq

/-- A set of measured atoms suffices exactly when no cycle remains unmeasured. -/
theorem identifiesJoint_iff_isAcyclic {edges measured : Finset (Left × Right)}
    (allowed : measured ⊆ edges) :
    IdentifiesJoint edges measured ↔ (supportGraph (edges \ measured)).IsAcyclic := by
  constructor
  · intro identifies
    by_contra cycle
    obtain ⟨weights, leftZero, rightZero, nonzero⟩ := exists_balanced_weights_of_not_acyclic cycle
    obtain ⟨first, second, leftEq, rightEq, outside, distance⟩ :=
      disjoint_laws_of_balanced_weights (Finset.sdiff_subset (s := edges) (t := measured))
        leftZero rightZero nonzero
    have measuredEq (e) (he : e ∈ measured) : first.mass e = second.mass e := by
      obtain ⟨z₁, z₂⟩ := outside e (fun mem => (Finset.mem_sdiff.mp mem).2 he)
      exact z₁.trans z₂.symm
    have zero := distance_eq_zero_of_edgewise (identifies first second leftEq rightEq measuredEq)
    rw [distance] at zero
    norm_num at zero
  · intro forest first second leftEq rightEq measuredEq e listed
    by_cases measuredHere : e ∈ measured
    · exact measuredEq e measuredHere
    · exact eq_weights_of_leafPeelable (leafPeelable_of_isAcyclic forest) first.mass second.mass
        (fun x => sum_unmeasured_eq allowed Prod.fst measuredEq x (leftEq x))
        (fun y => sum_unmeasured_eq allowed Prod.snd measuredEq y (rightEq y))
        e (Finset.mem_sdiff.mpr ⟨listed, measuredHere⟩)

/-- With no synchronous atoms revealed, marginals suffice exactly on forests. -/
theorem identifiesJoint_empty_iff_isAcyclic (edges : Finset (Left × Right)) :
    IdentifiesJoint edges ∅ ↔ (supportGraph edges).IsAcyclic := by
  simpa only [Finset.sdiff_empty] using
    (identifiesJoint_iff_isAcyclic (edges := edges) (measured := ∅) (Finset.empty_subset _))

end VerifiedIdent.Branching.JointRecord
