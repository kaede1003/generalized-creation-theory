import VerifiedIdent.Hierarchy.RelationalRefinement
import VerifiedIdent.Hierarchy.FinitePartition

namespace VerifiedIdent.Hierarchy

variable {State : Type u} {Action : Type v} {Observation : Type w}

def MatchesSuccessors (step : Action → State → State → Prop) (partition : Setoid State)
    (start other : State) : Prop :=
  ∀ action finish, step action start finish → ∃ next, step action other next ∧ partition finish next

private theorem matches_trans {step : Action → State → State → Prop} {partition : Setoid State}
    {first middle last : State} (left : MatchesSuccessors step partition first middle)
    (right : MatchesSuccessors step partition middle last) : MatchesSuccessors step partition first last := by
  intro action finish moves
  obtain ⟨next, movesNext, sameNext⟩ := left action finish moves
  obtain ⟨lastFinish, movesLast, sameLast⟩ := right action next movesNext
  exact ⟨lastFinish, movesLast, partition.trans' sameNext sameLast⟩

noncomputable def successorPartition (step : Action → State → State → Prop)
    (observe : State → Observation) (partition : Setoid State) : Setoid State where
  r first second := observe first = observe second ∧
    MatchesSuccessors step partition first second ∧ MatchesSuccessors step partition second first
  iseqv := by
    have self (start : State) : MatchesSuccessors step partition start start :=
      fun _ finish moves => ⟨finish, moves, partition.refl' finish⟩
    refine ⟨fun start => ⟨rfl, self start, self start⟩, ?_, ?_⟩
    · rintro _ _ ⟨same, forward, backward⟩
      exact ⟨same.symm, backward, forward⟩
    · rintro _ _ _ ⟨firstSame, firstForward, firstBackward⟩ ⟨secondSame, secondForward, secondBackward⟩
      exact ⟨firstSame.trans secondSame, matches_trans firstForward secondForward,
        matches_trans secondBackward firstBackward⟩

theorem successor_partition_iff_classes (step : Action → State → State → Prop)
    (observe : State → Observation) (partition : Setoid State) (first second : State) :
    successorPartition step observe partition first second ↔
    observe first = observe second ∧ ∀ action (reading : Quotient partition),
      (∃ finish, step action first finish ∧ Quotient.mk partition finish = reading) ↔
        ∃ finish, step action second finish ∧ Quotient.mk partition finish = reading := by
  constructor
  · rintro ⟨same, forward, backward⟩
    refine ⟨same, fun action reading => ?_⟩
    have transfer {start other : State} (follows : MatchesSuccessors step partition start other) :
        (∃ finish, step action start finish ∧ Quotient.mk partition finish = reading) →
          ∃ finish, step action other finish ∧ Quotient.mk partition finish = reading := by
      rintro ⟨finish, moves, arrives⟩
      obtain ⟨next, movesNext, agrees⟩ := follows action finish moves
      exact ⟨next, movesNext, (Quotient.sound agrees).symm.trans arrives⟩
    exact ⟨transfer forward, transfer backward⟩
  · rintro ⟨same, classes⟩
    have transfer {start other : State} (follows : ∀ action (reading : Quotient partition),
        (∃ finish, step action start finish ∧ Quotient.mk partition finish = reading) →
          ∃ finish, step action other finish ∧ Quotient.mk partition finish = reading) :
        MatchesSuccessors step partition start other := by
      intro action finish moves
      obtain ⟨next, movesNext, agrees⟩ := follows action (Quotient.mk partition finish) ⟨finish, moves, rfl⟩
      exact ⟨next, movesNext, Quotient.exact agrees.symm⟩
    exact ⟨same, transfer (fun action reading => (classes action reading).mp),
      transfer (fun action reading => (classes action reading).mpr)⟩

theorem successor_partition_mono (step : Action → State → State → Prop) (observe : State → Observation)
    {fine coarse : Setoid State} (coarsens : fine ≤ coarse) :
    successorPartition step observe fine ≤ successorPartition step observe coarse := by
  have transfer {start other : State} (follows : MatchesSuccessors step fine start other) :
      MatchesSuccessors step coarse start other := by
    intro action finish moves
    obtain ⟨next, movesNext, agrees⟩ := follows action finish moves
    exact ⟨next, movesNext, coarsens agrees⟩
  rintro _ _ ⟨same, forward, backward⟩
  exact ⟨same, transfer forward, transfer backward⟩

noncomputable def relationalRound (step : Action → State → State → Prop)
    (observe : State → Observation) : Nat → Setoid State
  | 0 => Setoid.ker observe
  | horizon + 1 => successorPartition step observe (relationalRound step observe horizon)

theorem relational_round_succ_le (step : Action → State → State → Prop) (observe : State → Observation)
    (horizon : Nat) : relationalRound step observe (horizon + 1) ≤ relationalRound step observe horizon := by
  induction horizon with
  | zero =>
    intro _ _ related
    exact related.1
  | succ horizon ih => exact successor_partition_mono step observe ih

theorem branching_kernel_le_relational_round (step : Action → State → State → Prop)
    (observe : State → Observation) (horizon : Nat) :
    Setoid.ker (branchingReadout step observe) ≤ relationalRound step observe horizon := by
  have retains := branching_readout_refines_observation step observe
  have stable := branching_readout_stable step observe
  induction horizon with
  | zero => exact (refines_iff_kernel_le _ _).mp retains
  | succ horizon ih =>
    intro first second same
    have transfer (start other : State) (equal : branchingReadout step observe start = branchingReadout step observe other) :
        MatchesSuccessors step (relationalRound step observe horizon) start other := by
      intro action finish moves
      obtain ⟨next, movesNext, agrees⟩ :=
        (stable action start other equal (branchingReadout step observe finish)).mp ⟨finish, moves, rfl⟩
      exact ⟨next, movesNext, ih agrees.symm⟩
    exact ⟨retains first second same, transfer first second same, transfer second first same.symm⟩

theorem settled_round_eq_branching_kernel (step : Action → State → State → Prop) (observe : State → Observation)
    (horizon : Nat) (settled : relationalRound step observe (horizon + 1) = relationalRound step observe horizon) :
    relationalRound step observe horizon = Setoid.ker (branchingReadout step observe) := by
  let partition := relationalRound step observe horizon
  have gathered {first second : State} (same : partition first second) :
      successorPartition step observe partition first second := by
    change relationalRound step observe (horizon + 1) first second
    rw [settled]
    exact same
  have retains : Refines (Quotient.mk partition) observe := by
    intro _ _ same
    exact (gathered (Quotient.exact same)).1
  have stable : SameSuccessorReadings step (Quotient.mk partition) := by
    intro action first second same reading
    exact ((successor_partition_iff_classes step observe partition first second).mp
      (gathered (Quotient.exact same))).2 action reading
  have refines := (stable_readout_refines_branching_iff step observe (Quotient.mk partition) stable).mpr retains
  apply le_antisymm _ (branching_kernel_le_relational_round step observe horizon)
  intro first second same
  exact refines first second (Quotient.sound same)

theorem relational_round_eq_add_of_settled (step : Action → State → State → Prop) (observe : State → Observation)
    (horizon extra : Nat) (settled : relationalRound step observe (horizon + 1) = relationalRound step observe horizon) :
    relationalRound step observe (horizon + extra) = relationalRound step observe horizon := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change successorPartition step observe (relationalRound step observe (horizon + extra)) = _
    rw [ih]
    exact settled

theorem relational_round_eq_branching_of_enough (step : Action → State → State → Prop)
    (observe : State → Observation) [Finite State] (horizon : Nat)
    (enough : Nat.card State - Nat.card (Quotient (Setoid.ker observe)) ≤ horizon) :
    relationalRound step observe horizon = Setoid.ker (branchingReadout step observe) := by
  obtain ⟨settledAt, within, settled⟩ := finite_partitions_settle_within_class_bound (relationalRound step observe)
    (relational_round_succ_le step observe)
  have withinHorizon : settledAt ≤ horizon := Nat.le_trans within enough
  calc
    relationalRound step observe horizon = relationalRound step observe (settledAt + (horizon - settledAt)) :=
      congrArg (relationalRound step observe) (Nat.add_sub_of_le withinHorizon).symm
    _ = relationalRound step observe settledAt :=
      relational_round_eq_add_of_settled step observe settledAt (horizon - settledAt) settled
    _ = Setoid.ker (branchingReadout step observe) := settled_round_eq_branching_kernel step observe settledAt settled

theorem relational_round_eq_branching_at_class_bound (step : Action → State → State → Prop)
    (observe : State → Observation) [Finite State] :
    relationalRound step observe (Nat.card State - Nat.card (Quotient (Setoid.ker observe))) =
      Setoid.ker (branchingReadout step observe) :=
  relational_round_eq_branching_of_enough step observe _ (Nat.le_refl _)

end VerifiedIdent.Hierarchy
