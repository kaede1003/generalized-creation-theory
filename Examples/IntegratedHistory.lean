import Examples.IntegratedGenerationBoundary
import GCT.Branching.SnapshotInitialization

namespace GCT.Examples.IntegratedHistory

open GCT.Branching GCT.Causality
open GCT.Examples.Integrated (model)
open GCT.Examples.IntegratedGeneration
open GCT.Examples.IntegratedGenerationBoundary (initial)

abbrev FullTrace := List (Bool × model.State)

/-- A legal record is a full source history with positive probability from the initial state. -/
abbrev LegalHistory := {trace : FullTrace // 0 < traceProbability stochasticTransition id initial trace}

noncomputable def historyTick (history : LegalHistory) : Nat := history.val.length

noncomputable def historyState (history : LegalHistory) : model.State :=
  (history.val.getLast?).elim initial Prod.snd

theorem history_tick_strict_extension (first second : LegalHistory) (entry : Bool × model.State)
    (extension : second.val = first.val ++ [entry]) : historyTick first < historyTick second := by
  simp [historyTick, extension]

private theorem full_trace_probability_cons (start : model.State) (command : Bool)
    (finish : model.State) (rest : FullTrace) :
    traceProbability stochasticTransition id start ((command, finish) :: rest) =
      (stochasticTransition command start).mass finish * traceProbability stochasticTransition id finish rest := by
  rw [traceProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem finish (Finset.mem_univ _)]
  · simp
  · intro other _ different
    simp [different]

private theorem sampled_transition_mass (start : model.State) (command sampled : Bool) :
    (stochasticTransition command start).mass (model.act sampled start) =
      (noisyCommand command).mass sampled := by
  change readingProbability (noisyCommand command) (fun bit => model.act bit start) (model.act sampled start) = _
  rw [readingProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem sampled (Finset.mem_univ _)]
  · simp
  · intro other _ different
    have differentStates : model.act other start ≠ model.act sampled start :=
      fun equal => different (congrArg (fun state : model.State => state.val.2.1) equal)
    simp [differentStates]

theorem deterministic_path_probability_stochastic (start : model.State) (actions : List Bool) :
    traceProbability stochasticTransition id start (deterministicTrace model id start actions) =
      (3 / 4 : ℝ) ^ actions.length := by
  induction actions generalizing start with
  | nil => simp [traceProbability, deterministicTrace]
  | cons command rest ih =>
    simp only [deterministicTrace, id_eq, full_trace_probability_cons, sampled_transition_mass,
      noisy_command_match_mass, ih, List.length_cons, pow_succ']

noncomputable def initialHistory : LegalHistory :=
  ⟨[], by norm_num [traceProbability]⟩

theorem return_path_probability :
    traceProbability stochasticTransition id initial
      (deterministicTrace model id initial [true, false, false]) = 27 / 64 := by
  rw [deterministic_path_probability_stochastic]
  norm_num

noncomputable def returnHistory : LegalHistory :=
  ⟨deterministicTrace model id initial [true, false, false], by rw [return_path_probability]; norm_num⟩

theorem deterministic_return_state : model.run [true, false, false] initial = initial := rfl

theorem same_source_different_ticks :
    historyState initialHistory = historyState returnHistory ∧
      historyTick initialHistory = 0 ∧ historyTick returnHistory = 3 :=
  ⟨rfl, rfl, rfl⟩

theorem no_source_clock_recovers_history_tick :
    ¬ ∃ clock : model.State → Nat, ∀ history : LegalHistory,
      clock (historyState history) = historyTick history := by
  rintro ⟨clock, correct⟩
  have same := (correct initialHistory).symm.trans
    ((congrArg clock same_source_different_ticks.1).trans (correct returnHistory))
  rw [same_source_different_ticks.2.1, same_source_different_ticks.2.2] at same
  norm_num at same

theorem saved_first_trace_probability :
    traceProbability stochasticTransition id initial [(true, model.act true initial)] = 3 / 4 := by
  simpa only [deterministicTrace, id_eq, List.length_cons, List.length_nil, Nat.zero_add, pow_one]
    using deterministic_path_probability_stochastic initial [true]

theorem alternate_first_trace_probability :
    traceProbability stochasticTransition id initial [(true, model.act false initial)] = 1 / 4 := by
  rw [full_trace_probability_cons, sampled_transition_mass]
  norm_num [traceProbability, noisyCommand, binaryDistribution]

noncomputable def savedHistory : LegalHistory :=
  ⟨[(true, model.act true initial)], by rw [saved_first_trace_probability]; norm_num⟩

noncomputable def alternateHistory : LegalHistory :=
  ⟨[(true, model.act false initial)], by rw [alternate_first_trace_probability]; norm_num⟩

noncomputable def historyViews (level : Bool) (history : LegalHistory) : Bool × Bool :=
  if level then rightView (historyState history) else leftView (historyState history)

noncomputable def savedSnapshot : Nat × (Bool → Bool × Bool) :=
  (1, fun level => if level then (true, true) else (false, true))

theorem saved_snapshot_realized : datedSnapshot historyTick historyViews savedHistory = savedSnapshot := rfl

noncomputable def splicedSnapshot : Nat × (Bool → Bool × Bool) :=
  (1, fun _ => (false, true))

theorem same_tick_views_available_separately :
    historyTick savedHistory = 1 ∧ historyTick alternateHistory = 1 ∧
      historyViews false savedHistory = splicedSnapshot.2 false ∧
      historyViews true alternateHistory = splicedSnapshot.2 true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem spliced_snapshot_unrealizable :
    ¬ ∃ history, datedSnapshot historyTick historyViews history = splicedSnapshot := by
  rintro ⟨history, attains⟩
  have views := ((dated_snapshot_eq_iff historyTick historyViews history splicedSnapshot).mp attains).2
  have overlap := (exists_shared_state_iff (false, true) (false, true)).mp
    ⟨historyState history, views false, views true⟩
  exact (by decide : true ≠ false) overlap

private theorem visible_trace_from_saved (trace : List (Bool × Bool)) :
    traceProbability stochasticTransition model.observe (historyState savedHistory) trace =
      traceProbability (leftTransition noisyCommand) Prod.fst (false, true) trace :=
  trace_probability_left_projection noisyCommand Prod.fst (historyState savedHistory) trace

theorem snapshot_fork_visible_probabilities :
    traceProbability stochasticTransition model.observe (historyState savedHistory) [(true, true)] = 1 ∧
    traceProbability stochasticTransition model.observe (historyState savedHistory) [(false, true)] = 1 ∧
    traceProbability stochasticTransition model.observe (historyState savedHistory)
      [(true, true), (false, true)] = 3 / 4 ∧
    traceProbability stochasticTransition model.observe (historyState savedHistory)
      [(false, true), (false, true)] = 1 / 4 := by
  simp only [visible_trace_from_saved]
  norm_num [traceProbability, leftTransition, noisyCommand, binaryDistribution, pushforwardDistribution,
    readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

end GCT.Examples.IntegratedHistory
