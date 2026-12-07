import VerifiedIdent.Branching.SnapshotCompactness

namespace VerifiedIdent.Examples.SnapshotCompactness

open VerifiedIdent.Branching

abbrev BitSource := Bool × (ℕ → Bool)

noncomputable def prefixView (level : ℕ) (state : BitSource) (index : Fin (level + 1)) : Bool := state.2 index

noncomputable def prefixSnapshot : Bool × ((level : ℕ) → Fin (level + 1) → Bool) :=
  (true, fun _ _ => true)

private noncomputable def finitePrefixSource (levels : Finset ℕ) : BitSource :=
  (true, fun index => decide (index ≤ levels.sup id))

private theorem finite_prefix_source_reads (levels : Finset ℕ) (level : ℕ) (included : level ∈ levels) :
    prefixView level (finitePrefixSource levels) = prefixSnapshot.2 level := by
  funext index
  have before : index.val ≤ levels.sup id :=
    (Nat.le_of_lt_succ index.isLt).trans (Finset.le_sup (f := id) included)
  simp [prefixView, finitePrefixSource, prefixSnapshot, before]

theorem compact_prefix_snapshot_realized :
    ∃ state : BitSource, datedSnapshot Prod.fst prefixView state = prefixSnapshot := by
  have attained := (dated_snapshot_attainable_iff_finite_on_compact_of_continuous Set.univ isCompact_univ
    Prod.fst prefixView prefixSnapshot continuous_fst
    (fun level => continuous_pi fun index : Fin (level + 1) =>
      (continuous_apply index.val).comp continuous_snd)).mpr fun levels =>
        ⟨finitePrefixSource levels, Set.mem_univ _, rfl, finite_prefix_source_reads levels⟩
  obtain ⟨state, _, captured⟩ := attained
  exact ⟨state, captured⟩

theorem finite_prefixes_allow_different_full_snapshot (levels : Finset ℕ) :
    ∃ state : BitSource, state.1 = prefixSnapshot.1 ∧
      (∀ level ∈ levels, prefixView level state = prefixSnapshot.2 level) ∧
      datedSnapshot Prod.fst prefixView state ≠ prefixSnapshot := by
  refine ⟨finitePrefixSource levels, rfl, finite_prefix_source_reads levels, ?_⟩
  intro captured
  have readings := ((dated_snapshot_eq_iff Prod.fst prefixView _ prefixSnapshot).mp captured).2
  have lastBit := congrFun (readings (levels.sup id + 1)) ⟨levels.sup id + 1, Nat.lt_succ_self _⟩
  change decide (levels.sup id + 1 ≤ levels.sup id) = true at lastBit
  exact Nat.not_succ_le_self _ (of_decide_eq_true lastBit)

noncomputable def thresholdView (level state : ℕ) : Bool := decide (level ≤ state)

noncomputable def thresholdSnapshot : Unit × (ℕ → Bool) := ((), fun _ => true)

theorem natural_threshold_snapshot_finite_boundary :
    (¬ IsCompact (Set.univ : Set ℕ)) ∧
      IsClosed {state : ℕ | (fun _ : ℕ => ()) state = thresholdSnapshot.1} ∧
      (∀ level, IsClosed {state | thresholdView level state = thresholdSnapshot.2 level}) ∧
      (∀ levels : Finset ℕ, ∃ state, (fun _ : ℕ => ()) state = thresholdSnapshot.1 ∧
        ∀ level ∈ levels, thresholdView level state = thresholdSnapshot.2 level) ∧
      ¬ ∃ state, datedSnapshot (fun _ : ℕ => ()) thresholdView state = thresholdSnapshot := by
  refine ⟨fun compact => Set.infinite_univ (isCompact_iff_finite.mp compact), isClosed_discrete _,
    fun _ => isClosed_discrete _, ?_, ?_⟩
  · intro levels
    refine ⟨levels.sup id, rfl, fun level included => ?_⟩
    have before : level ≤ levels.sup id := Finset.le_sup (f := id) included
    simp [thresholdView, thresholdSnapshot, before]
  · rintro ⟨state, captured⟩
    have readings := ((dated_snapshot_eq_iff (fun _ : ℕ => ()) thresholdView state thresholdSnapshot).mp captured).2
    have next := readings (state + 1)
    simp [thresholdView, thresholdSnapshot, Nat.not_succ_le_self] at next

end VerifiedIdent.Examples.SnapshotCompactness
