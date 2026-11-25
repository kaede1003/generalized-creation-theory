import Examples.Integrated
import GCT.Branching.ControlledObservationCoupling
import GCT.Branching.DeterministicTrace
import GCT.Causality.BinaryReturn

namespace GCT.Examples.IntegratedGeneration

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.Integrated (model)

noncomputable instance finiteIntegratedState : Fintype model.State := Fintype.ofFinite _

noncomputable def leftView (state : model.State) : Bool × Bool :=
  (state.val.1, state.val.2.1)

noncomputable def rightView (state : model.State) : Bool × Bool :=
  (state.val.2.1, state.val.2.2)

theorem exists_shared_state_iff (left right : Bool × Bool) :
    (∃ state : model.State, leftView state = left ∧ rightView state = right) ↔ left.2 = right.1 := by
  constructor
  · rintro ⟨state, readsLeft, readsRight⟩
    exact (congrArg Prod.snd readsLeft).symm.trans (congrArg Prod.fst readsRight)
  · intro agrees
    exact ⟨⟨(left.1, left.2, right.2), True.intro⟩, Prod.ext rfl rfl, Prod.ext agrees rfl⟩

noncomputable def noisyCommand (command : Bool) : BinaryLaw :=
  binaryDistribution (if command then 3 / 4 else 1 / 4)
    (by cases command <;> norm_num) (by cases command <;> norm_num)

theorem noisy_command_match_mass (command : Bool) : (noisyCommand command).mass command = 3 / 4 := by
  cases command <;> norm_num [noisyCommand, binaryDistribution]

/-- Sample the command that the shared source model actually applies. -/
noncomputable def generationTransition (actuator : Bool → BinaryLaw)
    (command : Bool) (start : model.State) :
    Distribution (Finset.univ : Finset model.State) :=
  pushforwardDistribution (actuator command) (fun sampled => model.act sampled start)
    Finset.univ (fun _ _ => Finset.mem_univ _)

noncomputable def stochasticTransition := generationTransition noisyCommand

noncomputable def leftTransition (actuator : Bool → BinaryLaw)
    (command : Bool) (start : Bool × Bool) : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  pushforwardDistribution (actuator command) (fun sampled => (start.2, sampled))
    Finset.univ (fun _ _ => Finset.mem_univ _)

noncomputable def rightTransition (actuator : Bool → BinaryLaw)
    (command : Bool) (start : Bool × Bool) : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  pushforwardDistribution (actuator command) (fun sampled => (sampled, start.2))
    Finset.univ (fun _ _ => Finset.mem_univ _)

theorem left_row_projection (actuator : Bool → BinaryLaw) (command : Bool) (start : model.State)
    (next : Bool × Bool) :
    readingProbability (generationTransition actuator command start) leftView next =
      (leftTransition actuator command (leftView start)).mass next := by
  unfold generationTransition
  rw [reading_probability_pushforward]
  rfl

theorem right_row_projection (actuator : Bool → BinaryLaw) (command : Bool) (start : model.State)
    (next : Bool × Bool) :
    readingProbability (generationTransition actuator command start) rightView next =
      (rightTransition actuator command (rightView start)).mass next := by
  unfold generationTransition
  rw [reading_probability_pushforward]
  rfl

theorem local_overlap_readings_agree (actuator : Bool → BinaryLaw) (command : Bool)
    (left right : Bool × Bool) (reading : Bool) :
    readingProbability (leftTransition actuator command left) Prod.snd reading =
      readingProbability (rightTransition actuator command right) Prod.fst reading := by
  unfold leftTransition rightTransition
  rw [reading_probability_pushforward, reading_probability_pushforward]
  rfl

theorem trace_probability_left_projection {Readout : Type u} [DecidableEq Readout]
    (actuator : Bool → BinaryLaw) (observe : Bool × Bool → Readout)
    (start : model.State) (trace : List (Bool × Readout)) :
    traceProbability (generationTransition actuator) (observe ∘ leftView) start trace =
      traceProbability (leftTransition actuator) observe (leftView start) trace :=
  trace_probability_eq_of_transition_projection (generationTransition actuator) (leftTransition actuator)
    leftView (left_row_projection actuator) observe start trace

theorem trace_probability_right_projection {Readout : Type u} [DecidableEq Readout]
    (actuator : Bool → BinaryLaw) (observe : Bool × Bool → Readout)
    (start : model.State) (trace : List (Bool × Readout)) :
    traceProbability (generationTransition actuator) (observe ∘ rightView) start trace =
      traceProbability (rightTransition actuator) observe (rightView start) trace :=
  trace_probability_eq_of_transition_projection (generationTransition actuator) (rightTransition actuator)
    rightView (right_row_projection actuator) observe start trace

theorem generation_transition_point_eq_deterministic :
    generationTransition pointDistribution = deterministicTransition model := by
  funext command start
  apply distribution_eq_of_mass
  funext next
  change readingProbability (pointDistribution command) (fun sampled => model.act sampled start) next =
    (pointDistribution (model.act command start)).mass next
  rw [point_distribution_reading_probability]
  by_cases same : next = model.act command start
  · rw [same, if_pos rfl, point_distribution_mass_self]
  · rw [if_neg (Ne.symm same), point_distribution_mass_of_ne _ _ same]

end GCT.Examples.IntegratedGeneration
