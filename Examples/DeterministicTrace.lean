import Examples.SourceState
import GCT.Branching.DeterministicTrace
import GCT.Causality.BinaryReturn

namespace GCT.Examples.DeterministicTrace

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.SourceState (model)

private noncomputable instance : Fintype model.State := Fintype.ofFinite _

noncomputable def initial : model.State := ⟨(false, true), rfl⟩

theorem legal_toggle_trace :
    deterministicTrace model model.observe initial [true, true] = [(true, true), (true, false)] := rfl

theorem matching_and_wrong_prefix_probabilities :
    let matching : List (Bool × Bool) := [(true, true), (true, false)]
    let wrongPrefix : List (Bool × Bool) := [(true, false), (true, false)]
    matching.map Prod.fst = wrongPrefix.map Prod.fst ∧ matching.getLast? = wrongPrefix.getLast? ∧
      traceProbability (deterministicTransition model) model.observe initial matching = 1 ∧
      traceProbability (deterministicTransition model) model.observe initial wrongPrefix = 0 := by
  intro matching wrongPrefix
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact (trace_probability_deterministic_transition model model.observe initial matching).trans (if_pos rfl)
  · refine (trace_probability_deterministic_transition model model.observe initial wrongPrefix).trans (if_neg ?_)
    change ([(true, true), (true, false)] : List (Bool × Bool)) ≠ [(true, false), (true, false)]
    decide

noncomputable def randomTransition (_ : Unit) (_ : Bool) : BinaryLaw :=
  binaryDistribution (1 / 2) (by norm_num) (by norm_num)

theorem fair_random_row_and_path_are_nonbinary :
    traceProbability randomTransition id false [((), true)] = 1 / 2 ∧
      traceProbability randomTransition id false [((), true), ((), false)] = 1 / 4 := by
  constructor <;>
    norm_num [traceProbability, randomTransition, binaryDistribution, Finset.filter_insert, Finset.filter_singleton]

end GCT.Examples.DeterministicTrace
