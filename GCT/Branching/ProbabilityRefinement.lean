import GCT.Branching.ObservationLaw
import GCT.Hierarchy.FinitePartition

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Observation : Type w} [Fintype State]

noncomputable def classProbability (weights : Distribution (Finset.univ : Finset State))
    (partition : Setoid State) (representative : State) : ℝ := by
  classical
  exact ∑ finish ∈ Finset.univ with partition finish representative, weights.mass finish

theorem class_probability_kernel_eq_reading_probability [DecidableEq Observation]
    (weights : Distribution (Finset.univ : Finset State)) (observe : State → Observation) (representative : State) :
    classProbability weights (Setoid.ker observe) representative =
      readingProbability weights observe (observe representative) := by
  classical
  unfold classProbability readingProbability
  congr 1
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

private theorem class_probability_agrees_on_coarsening
    {firstWeights secondWeights : Distribution (Finset.univ : Finset State)} {fine coarse : Setoid State}
    (coarsens : fine ≤ coarse)
    (agrees : ∀ representative, classProbability firstWeights fine representative =
      classProbability secondWeights fine representative) (representative : State) :
    classProbability firstWeights coarse representative = classProbability secondWeights coarse representative := by
  classical
  letI := Fintype.ofFinite (Quotient fine)
  let event : Finset (Quotient fine) :=
    Finset.univ.filter (fun reading => Setoid.map_of_le coarsens reading = Quotient.mk coarse representative)
  have eventMass (weights : Distribution (Finset.univ : Finset State)) :
      classProbability weights coarse representative = eventProbability weights (Quotient.mk fine) event := by
    unfold classProbability eventProbability
    congr 1
    apply Finset.filter_congr
    intro finish _
    simp only [event, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Quotient.sound, Quotient.exact⟩
  have classMass (weights : Distribution (Finset.univ : Finset State)) (start : State) :
      classProbability weights fine start =
        readingProbability weights (Quotient.mk fine) (Quotient.mk fine start) := by
    unfold classProbability readingProbability
    congr 1
    exact Finset.filter_congr (fun _ _ => ⟨Quotient.sound, Quotient.exact⟩)
  rw [eventMass firstWeights, eventMass secondWeights]
  apply (event_probabilities_agree_iff firstWeights (Quotient.mk fine) secondWeights (Quotient.mk fine)).mpr _ event
  intro reading
  induction reading using Quotient.inductionOn with
  | _ start => simpa only [classMass firstWeights, classMass secondWeights] using agrees start

noncomputable def probabilitySuccessorPartition (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (partition : Setoid State) : Setoid State where
  r first second := observe first = observe second ∧ ∀ action representative,
    classProbability (transition action first) partition representative =
      classProbability (transition action second) partition representative
  iseqv := ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩,
    fun same => ⟨same.1.symm, fun action representative => (same.2 action representative).symm⟩,
    fun left right => ⟨left.1.trans right.1, fun action representative =>
      (left.2 action representative).trans (right.2 action representative)⟩⟩

def ProbabilityStable (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) : Prop :=
  ∀ action first second, partition first second → ∀ representative,
    classProbability (transition action first) partition representative =
      classProbability (transition action second) partition representative

theorem probability_successor_partition_mono
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (observe : State → Observation)
    {fine coarse : Setoid State} (coarsens : fine ≤ coarse) :
    probabilitySuccessorPartition transition observe fine ≤ probabilitySuccessorPartition transition observe coarse := by
  intro _ _ same
  exact ⟨same.1, fun action => class_probability_agrees_on_coarsening coarsens (same.2 action)⟩

noncomputable def probabilityRound (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) : Nat → Setoid State
  | 0 => Setoid.ker observe
  | round + 1 => probabilitySuccessorPartition transition observe (probabilityRound transition observe round)

theorem probability_round_succ_le (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (round : Nat) :
    probabilityRound transition observe (round + 1) ≤ probabilityRound transition observe round := by
  induction round with
  | zero => exact fun _ _ same => same.1
  | succ _ ih => exact probability_successor_partition_mono transition observe ih

theorem stable_le_probability_round (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (candidate : Setoid State) (retains : candidate ≤ Setoid.ker observe)
    (stable : ProbabilityStable transition candidate) (round : Nat) :
    candidate ≤ probabilityRound transition observe round := by
  induction round with
  | zero => exact retains
  | succ _ ih =>
    have candidateLe : candidate ≤ probabilitySuccessorPartition transition observe candidate :=
      fun _ _ same => ⟨retains same, fun action => stable action _ _ same⟩
    exact le_trans candidateLe (probability_successor_partition_mono transition observe ih)

private theorem probability_round_eq_add_of_settled
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (observe : State → Observation)
    (round extra : Nat) (settled : probabilityRound transition observe (round + 1) = probabilityRound transition observe round) :
    probabilityRound transition observe (round + extra) = probabilityRound transition observe round := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change probabilitySuccessorPartition transition observe (probabilityRound transition observe (round + extra)) = _
    rw [ih]
    exact settled

theorem probability_round_coarsest_stable (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) :
    let partition := probabilityRound transition observe (Nat.card State - Nat.card (Quotient (Setoid.ker observe)))
    partition ≤ Setoid.ker observe ∧ ProbabilityStable transition partition ∧
      ∀ finer : Setoid State, finer ≤ Setoid.ker observe → ProbabilityStable transition finer → finer ≤ partition := by
  dsimp only
  obtain ⟨settledAt, within, settled⟩ :=
    GCT.Hierarchy.finite_partitions_settle_within_class_bound (probabilityRound transition observe)
      (probability_round_succ_le transition observe)
  let bound := Nat.card State - Nat.card (Quotient (Setoid.ker observe))
  change settledAt ≤ bound at within
  have atBound : probabilityRound transition observe bound = probabilityRound transition observe settledAt := by
    calc
      probabilityRound transition observe bound =
          probabilityRound transition observe (settledAt + (bound - settledAt)) :=
        congrArg (probabilityRound transition observe) (Nat.add_sub_of_le within).symm
      _ = probabilityRound transition observe settledAt :=
        probability_round_eq_add_of_settled transition observe settledAt (bound - settledAt) settled
  rw [atBound]
  have gathered {first second : State} (same : probabilityRound transition observe settledAt first second) :
      probabilitySuccessorPartition transition observe (probabilityRound transition observe settledAt) first second := by
    change probabilityRound transition observe (settledAt + 1) first second
    rw [settled]
    exact same
  exact ⟨fun _ _ same => (gathered same).1, fun action _ _ same => (gathered same).2 action,
    fun finer retains stable => stable_le_probability_round transition observe finer retains stable settledAt⟩

theorem probability_round_eq_coarsest_of_enough
    (transition : Action → State → Distribution (Finset.univ : Finset State)) (observe : State → Observation)
    (round : Nat) (enough : Nat.card State - Nat.card (Quotient (Setoid.ker observe)) ≤ round) :
    probabilityRound transition observe round =
      probabilityRound transition observe (Nat.card State - Nat.card (Quotient (Setoid.ker observe))) := by
  let bound := Nat.card State - Nat.card (Quotient (Setoid.ker observe))
  obtain ⟨retains, stable, _⟩ := probability_round_coarsest_stable transition observe
  have settled : probabilityRound transition observe (bound + 1) = probabilityRound transition observe bound := by
    refine le_antisymm (probability_round_succ_le transition observe bound) ?_
    intro first second same
    exact ⟨retains same, fun action => stable action first second same⟩
  calc
    probabilityRound transition observe round =
        probabilityRound transition observe (bound + (round - bound)) :=
      congrArg (probabilityRound transition observe) (Nat.add_sub_of_le enough).symm
    _ = probabilityRound transition observe bound :=
      probability_round_eq_add_of_settled transition observe bound (round - bound) settled

end GCT.Branching
