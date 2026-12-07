import VerifiedIdent.Branching.StoppedFluxProjection
import VerifiedIdent.Hierarchy.FinitePartition

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Observation : Type w} {Flux : Type x} [Fintype State]

noncomputable def classFluxProbability (weights : Distribution (Finset.univ : Finset State))
    (partition : Setoid State) (labelOf : State → Flux) (representative : State) (label : Flux) : ℝ := by
  classical
  exact ∑ finish ∈ Finset.univ with partition finish representative ∧ labelOf finish = label, weights.mass finish

theorem class_flux_probability_eq_quotient_reading (weights : Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)] [DecidableEq Flux]
    (labelOf : State → Flux) (representative : State) (label : Flux) :
    classFluxProbability weights partition labelOf representative label =
      readingProbability weights (fun finish => (Quotient.mk partition finish, labelOf finish))
        (Quotient.mk partition representative, label) := by
  classical
  unfold classFluxProbability readingProbability
  congr 1
  ext finish
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact and_congr ⟨Quotient.sound, Quotient.exact⟩ Iff.rfl

private theorem class_flux_probability_agrees_on_coarsening
    {firstWeights secondWeights : Distribution (Finset.univ : Finset State)}
    {firstLabel secondLabel : State → Flux} {fine coarse : Setoid State} (coarsens : fine ≤ coarse)
    (agrees : ∀ representative label,
      classFluxProbability firstWeights fine firstLabel representative label =
        classFluxProbability secondWeights fine secondLabel representative label)
    (representative : State) (label : Flux) :
    classFluxProbability firstWeights coarse firstLabel representative label =
      classFluxProbability secondWeights coarse secondLabel representative label := by
  classical
  letI := Fintype.ofFinite (Quotient fine)
  let classes : Finset (Quotient fine) :=
    Finset.univ.filter (fun reading => Setoid.map_of_le coarsens reading = Quotient.mk coarse representative)
  let event : Finset (Quotient fine × Flux) := classes ×ˢ {label}
  have eventMass (weights : Distribution (Finset.univ : Finset State)) (labelOf : State → Flux) :
      classFluxProbability weights coarse labelOf representative label =
        eventProbability weights (fun finish => (Quotient.mk fine finish, labelOf finish)) event := by
    unfold classFluxProbability eventProbability
    congr 1
    apply Finset.filter_congr
    intro finish _
    simp only [event, classes, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact and_congr ⟨Quotient.sound, Quotient.exact⟩ Iff.rfl
  rw [eventMass firstWeights firstLabel, eventMass secondWeights secondLabel]
  apply (event_probabilities_agree_iff firstWeights _ secondWeights _).mpr _ event
  rintro ⟨reading, value⟩
  induction reading using Quotient.inductionOn with
  | _ finish => simpa only [class_flux_probability_eq_quotient_reading] using agrees finish value

def FluxProbabilityStable (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) : Prop :=
  ∀ action first second, partition first second → ∀ representative label,
    classFluxProbability (transition action first) partition (flux action first) representative label =
      classFluxProbability (transition action second) partition (flux action second) representative label

noncomputable def fluxProbabilitySuccessorPartition
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (flux : Action → State → State → Flux) (partition : Setoid State) : Setoid State where
  r first second := observe first = observe second ∧ ∀ action representative label,
    classFluxProbability (transition action first) partition (flux action first) representative label =
      classFluxProbability (transition action second) partition (flux action second) representative label
  iseqv := ⟨fun _ => ⟨rfl, fun _ _ _ => rfl⟩,
    fun same => ⟨same.1.symm, fun action representative label => (same.2 action representative label).symm⟩,
    fun left right => ⟨left.1.trans right.1, fun action representative label =>
      (left.2 action representative label).trans (right.2 action representative label)⟩⟩

theorem flux_probability_successor_partition_mono
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (flux : Action → State → State → Flux) :
    Monotone (fluxProbabilitySuccessorPartition transition observe flux) := by
  intro fine coarse coarsens _ _ same
  exact ⟨same.1, fun action => class_flux_probability_agrees_on_coarsening coarsens (same.2 action)⟩

noncomputable def fluxProbabilityRound (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (flux : Action → State → State → Flux) : Nat → Setoid State
  | 0 => Setoid.ker observe
  | round + 1 => fluxProbabilitySuccessorPartition transition observe flux (fluxProbabilityRound transition observe flux round)

theorem flux_probability_round_succ_le
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (flux : Action → State → State → Flux) (round : Nat) :
    fluxProbabilityRound transition observe flux (round + 1) ≤ fluxProbabilityRound transition observe flux round := by
  induction round with
  | zero => exact fun _ _ same => same.1
  | succ _ ih => exact flux_probability_successor_partition_mono transition observe flux ih

theorem flux_probability_round_coarsest_stable
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (flux : Action → State → State → Flux) :
    let partition := fluxProbabilityRound transition observe flux
      (Nat.card State - Nat.card (Quotient (Setoid.ker observe)))
    partition ≤ Setoid.ker observe ∧ FluxProbabilityStable transition flux partition ∧
      ∀ finer : Setoid State, finer ≤ Setoid.ker observe → FluxProbabilityStable transition flux finer →
        finer ≤ partition := by
  obtain ⟨retains, settled, maximal⟩ := VerifiedIdent.Hierarchy.finite_partition_iteration_coarsest
    (fluxProbabilityRound transition observe flux) (fluxProbabilitySuccessorPartition transition observe flux)
    (fun _ => rfl) (fun _ _ _ same => same.1) (flux_probability_successor_partition_mono transition observe flux)
  refine ⟨retains, ?_, fun finer hRetains stable =>
    maximal finer hRetains (fun _ _ same => ⟨hRetains same, fun action => stable action _ _ same⟩)⟩
  intro action first second same
  exact (settled.ge same).2 action

theorem flux_probability_round_eq_coarsest_of_enough
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Observation) (flux : Action → State → State → Flux) (round : Nat)
    (enough : Nat.card State - Nat.card (Quotient (Setoid.ker observe)) ≤ round) :
    fluxProbabilityRound transition observe flux round =
      fluxProbabilityRound transition observe flux (Nat.card State - Nat.card (Quotient (Setoid.ker observe))) := by
  let bound := Nat.card State - Nat.card (Quotient (Setoid.ker observe))
  obtain ⟨retains, stable, _⟩ := flux_probability_round_coarsest_stable transition observe flux
  have settled : fluxProbabilityRound transition observe flux (bound + 1) =
      fluxProbabilityRound transition observe flux bound := by
    refine le_antisymm (flux_probability_round_succ_le transition observe flux bound) ?_
    intro first second same
    exact ⟨retains same, fun action => stable action first second same⟩
  calc
    _ = fluxProbabilityRound transition observe flux (bound + (round - bound)) :=
      congrArg (fluxProbabilityRound transition observe flux) (Nat.add_sub_of_le enough).symm
    _ = _ := VerifiedIdent.Hierarchy.partition_iteration_eq_add_of_settled
      (fluxProbabilityRound transition observe flux) (fluxProbabilitySuccessorPartition transition observe flux)
      (fun _ => rfl) bound (round - bound) settled

theorem flux_probability_stable_iff_joint_readout
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State)
    [DecidableEq (Quotient partition)] [DecidableEq Flux] :
    FluxProbabilityStable transition flux partition ↔
      SameNextReadoutFluxProbabilities transition (Quotient.mk partition) flux := by
  constructor
  · rintro stable action first second same ⟨reading, label⟩
    induction reading using Quotient.inductionOn with
    | _ finish =>
      simpa only [class_flux_probability_eq_quotient_reading] using
        stable action first second (Quotient.exact same) finish label
  · intro stable action first second same finish label
    simpa only [class_flux_probability_eq_quotient_reading] using
      stable action first second (Quotient.sound same) (Quotient.mk partition finish, label)

theorem flux_probability_stable_iff_stopped_probabilities [Fintype Action] [AddZeroClass Flux]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State)
    [DecidableEq (Quotient partition)] [DecidableEq Flux] :
    FluxProbabilityStable transition flux partition ↔
      ∀ policy stop cap history first second, partition first second → ∀ target,
        stoppedReadoutFluxProbability transition (Quotient.mk partition) flux policy stop cap history first 0 target =
          stoppedReadoutFluxProbability transition (Quotient.mk partition) flux policy stop cap history second 0 target := by
  rw [flux_probability_stable_iff_joint_readout,
    same_next_readout_flux_iff_stopped_probabilities]
  constructor
  · intro agrees policy stop cap history first second same
    exact agrees policy stop cap history first second (Quotient.sound same)
  · intro agrees policy stop cap history first second same
    exact agrees policy stop cap history first second (Quotient.exact same)

end VerifiedIdent.Branching
