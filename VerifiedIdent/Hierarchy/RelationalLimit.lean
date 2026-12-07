import VerifiedIdent.Hierarchy.RelationalRounds

namespace VerifiedIdent.Hierarchy

private theorem finite_descending_has_common_member {Candidate : Type u} [Finite Candidate]
    (valid : Nat → Candidate → Prop)
    (descends : ∀ {depth later}, depth ≤ later → ∀ candidate, valid later candidate → valid depth candidate)
    (inhabitedAt : ∀ depth, ∃ candidate, valid depth candidate) :
    ∃ candidate, ∀ depth, valid depth candidate := by
  classical
  by_contra! noCommon
  choose excludedAt excluded using noCommon
  letI := Fintype.ofFinite Candidate
  let last := Finset.univ.sup excludedAt
  obtain ⟨candidate, validAtLast⟩ := inhabitedAt last
  exact excluded candidate (descends (Finset.le_sup (Finset.mem_univ candidate)) candidate validAtLast)

theorem all_relational_rounds_iff_branching_of_finite_successors
    {State : Type u} {Action : Type v} {Observation : Type w}
    (step : Action → State → State → Prop) (observe : State → Observation)
    (finiteSuccessors : ∀ action start, Finite { finish // step action start finish }) (first second : State) :
    (∀ depth, relationalRound step observe depth first second) ↔
      branchingReadout step observe first = branchingReadout step observe second := by
  constructor
  · intro rounds
    let partition := ⨅ depth, relationalRound step observe depth
    have inEveryRound {start other : State} :
        partition start other ↔ ∀ depth, relationalRound step observe depth start other := by
      simp only [partition, iInf, Setoid.sInf_iff, Set.forall_mem_range]
    have descends : Antitone (relationalRound step observe) :=
      antitone_nat_of_succ_le (relational_round_succ_le step observe)
    have matchAll {start other : State} (same : partition start other) :
        MatchesSuccessors step partition start other := by
      intro action finish moves
      letI := finiteSuccessors action other
      have matchAt (depth : Nat) :
          ∃ next : { next // step action other next }, relationalRound step observe depth finish next.val := by
        have later : successorPartition step observe (relationalRound step observe depth) start other :=
          inEveryRound.mp same (depth + 1)
        obtain ⟨next, movesNext, related⟩ := later.2.1 action finish moves
        exact ⟨⟨next, movesNext⟩, related⟩
      obtain ⟨next, related⟩ := finite_descending_has_common_member
        (fun depth (next : { next // step action other next }) => relationalRound step observe depth finish next.val)
        (fun within _ later => descends within later) matchAt
      exact ⟨next.val, next.property, inEveryRound.mpr related⟩
    have stable : SameSuccessorReadings step (Quotient.mk partition) := by
      intro action start other same reading
      have related := Quotient.exact same
      exact ((successor_partition_iff_classes step observe partition start other).mp
        ⟨inEveryRound.mp related 0, matchAll related, matchAll (partition.symm' related)⟩).2 action reading
    have retains : Refines (Quotient.mk partition) observe :=
      fun _ _ same => inEveryRound.mp (Quotient.exact same) 0
    exact ((stable_readout_refines_branching_iff step observe _ stable).mpr retains)
      first second (Quotient.sound (inEveryRound.mpr rounds))
  · intro same depth
    exact branching_kernel_le_relational_round step observe depth same

end VerifiedIdent.Hierarchy
