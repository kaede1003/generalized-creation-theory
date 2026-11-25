import Examples.IntegratedGenerationBoundary
import GCT.Entropy.Expectation

namespace GCT.Examples.IntegratedInformation

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.Integrated (model)
open GCT.Examples.IntegratedGeneration
open GCT.Examples.IntegratedGenerationBoundary (initial)
open scoped BigOperators

abbrev History := Bool × Bool

noncomputable def firstTransition := stochasticTransition true initial

noncomputable def firstHistoryLaw : Distribution (Finset.univ : Finset History) :=
  pushforwardDistribution firstTransition leftView Finset.univ (fun _ _ => Finset.mem_univ _)

theorem first_history_law_eq_noisy_memory :
    firstHistoryLaw = pushforwardDistribution (noisyCommand true) (fun memory => (false, memory))
      Finset.univ (fun _ _ => Finset.mem_univ _) := by
  apply distribution_eq_of_mass
  funext history
  exact left_row_projection noisyCommand true initial history

theorem first_memory_mass (reading : Bool) :
    readingProbability firstTransition (fun state => state.val.2.1) reading = (noisyCommand true).mass reading := by
  rw [firstTransition, stochasticTransition, generationTransition, reading_probability_pushforward]
  change readingProbability (noisyCommand true) id reading = _
  rw [readingProbability, Finset.sum_filter]
  exact Fintype.sum_ite_eq' reading (noisyCommand true).mass

theorem first_memory_true_probability :
    readingProbability firstTransition (fun state => state.val.2.1) true = 3 / 4 := by
  rw [first_memory_mass, noisy_command_match_mass]

theorem next_visible_law (command : Bool) (state : model.State) :
    pushforwardDistribution (stochasticTransition command state) model.observe Finset.univ
      (fun _ _ => Finset.mem_univ _) = pointDistribution state.val.2.1 := by
  apply distribution_eq_of_mass
  funext reading
  change readingProbability (stochasticTransition command state) model.observe reading =
    (pointDistribution state.val.2.1).mass reading
  rw [stochasticTransition, generationTransition, reading_probability_pushforward]
  change readingProbability (noisyCommand command) (fun _ => state.val.2.1) reading =
    (pointDistribution state.val.2.1).mass reading
  by_cases same : state.val.2.1 = reading
  · rw [← same, point_distribution_mass_self]
    simpa [readingProbability] using (noisyCommand command).normalized
  · rw [point_distribution_mass_of_ne _ _ (Ne.symm same)]
    simp [readingProbability, same]

noncomputable def firstVisibleLaw : BinaryLaw :=
  pushforwardDistribution firstTransition model.observe Finset.univ (fun _ _ => Finset.mem_univ _)

theorem first_visible_law_eq_point : firstVisibleLaw = pointDistribution false :=
  next_visible_law true initial

/-- Record `(x₁,m₁)` and then the next visible bit, which is `m₁` under every second command. -/
noncomputable def historyAndNextLaw : Distribution (Finset.univ : Finset (History × Bool)) :=
  pushforwardDistribution firstHistoryLaw (fun history => (history, history.2)) Finset.univ
    (fun _ _ => Finset.mem_univ _)

theorem history_and_next_mass (history : History) (next : Bool) :
    historyAndNextLaw.mass (history, next) = firstHistoryLaw.mass history * (pointDistribution history.2).mass next := by
  change readingProbability firstHistoryLaw (fun value => (value, value.2)) (history, next) = _
  rw [readingProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem history (Finset.mem_univ _)]
  · by_cases same : history.2 = next
    · simp [same, pointDistribution]
    · simp [same, Ne.symm same, pointDistribution]
  · intro other _ different
    simp [different]

theorem actual_history_and_next_mass (secondCommand : Bool) (history : History) (next : Bool) :
    (∑ nextMemory : Bool, traceProbability stochasticTransition leftView initial
      [(true, history), (secondCommand, (next, nextMemory))]) = historyAndNextLaw.mass (history, next) := by
  have projected (nextMemory : Bool) :
      traceProbability stochasticTransition leftView initial [(true, history), (secondCommand, (next, nextMemory))] =
        traceProbability (leftTransition noisyCommand) id (leftView initial)
          [(true, history), (secondCommand, (next, nextMemory))] :=
    trace_probability_left_projection noisyCommand id initial _
  simp only [projected, history_and_next_mass, first_history_law_eq_noisy_memory]
  obtain ⟨visible, memory⟩ := history
  cases secondCommand <;> cases visible <;> cases memory <;> cases next <;>
    norm_num [traceProbability, leftTransition, leftView, initial, noisyCommand, binaryDistribution,
      pushforwardDistribution, readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      pointDistribution]

noncomputable def visibleAndNextLaw : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  pushforwardDistribution historyAndNextLaw (fun record => (record.1.1, record.2)) Finset.univ
    (fun _ _ => Finset.mem_univ _)

theorem visible_and_next_mass (visible next : Bool) :
    visibleAndNextLaw.mass (visible, next) = firstVisibleLaw.mass visible * (noisyCommand true).mass next := by
  change readingProbability historyAndNextLaw (fun record => (record.1.1, record.2)) (visible, next) = _
  rw [historyAndNextLaw, reading_probability_pushforward, first_history_law_eq_noisy_memory,
    reading_probability_pushforward, first_visible_law_eq_point]
  cases visible <;> cases next <;>
    norm_num [readingProbability, Finset.sum_filter, Fintype.sum_bool, Function.comp_apply,
      pointDistribution, noisyCommand, binaryDistribution]

theorem actual_visible_two_step_mass (secondCommand visible next : Bool) :
    traceProbability stochasticTransition model.observe initial [(true, visible), (secondCommand, next)] =
      visibleAndNextLaw.mass (visible, next) := by
  change traceProbability (generationTransition noisyCommand) (Prod.fst ∘ leftView) initial
    [(true, visible), (secondCommand, next)] = _
  rw [trace_probability_left_projection, visible_and_next_mass, first_visible_law_eq_point]
  cases secondCommand <;> cases visible <;> cases next <;>
    norm_num [traceProbability, leftTransition, leftView, initial, noisyCommand, binaryDistribution,
      pushforwardDistribution, readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      pointDistribution]

/-- The entropy of the next visible bit conditional on the first visible bit. -/
noncomputable def visibleOnlyEntropy : ℝ :=
  expectation firstVisibleLaw (fun _ => categoricalEntropy (noisyCommand true))

/-- The entropy of the next visible bit conditional on the recorded `(x₁,m₁)`. -/
noncomputable def recordedMemoryEntropy : ℝ :=
  expectation firstHistoryLaw (fun history => categoricalEntropy (pointDistribution history.2))

theorem visible_only_entropy_eq_binary_entropy : visibleOnlyEntropy = Real.binEntropy (3 / 4) := by
  rw [visibleOnlyEntropy, expectation, ← Finset.sum_mul, firstVisibleLaw.normalized, one_mul,
    categoricalEntropy, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num [noisyCommand, binaryDistribution]

theorem visible_only_entropy_positive : 0 < visibleOnlyEntropy := by
  rw [visible_only_entropy_eq_binary_entropy]
  exact Real.binEntropy_pos (by norm_num) (by norm_num)

theorem recorded_memory_entropy_zero : recordedMemoryEntropy = 0 := by
  have pointEntropy (bit : Bool) : categoricalEntropy (pointDistribution bit) = 0 := by
    cases bit <;> norm_num [categoricalEntropy, Fintype.sum_bool, pointDistribution, Real.negMulLog]
  simp [recordedMemoryEntropy, expectation, pointEntropy]

end GCT.Examples.IntegratedInformation
