import VerifiedIdent.Branching.ProbabilityRefinement
import Examples.ProbabilisticProjection

namespace VerifiedIdent.Examples.ProbabilityRefinement

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

abbrev State := Fin 7

namespace State

noncomputable abbrev p : State := ⟨0, by decide⟩
noncomputable abbrev q : State := ⟨1, by decide⟩
noncomputable abbrev x : State := ⟨2, by decide⟩
noncomputable abbrev y : State := ⟨3, by decide⟩
noncomputable abbrev z : State := ⟨4, by decide⟩
noncomputable abbrev a : State := ⟨5, by decide⟩
noncomputable abbrev b : State := ⟨6, by decide⟩

end State

attribute [local simp] State.p State.q State.x State.y State.z State.a State.b Fin.coe_ofNat_eq_mod

private theorem all_states : (Finset.univ : Finset State) = {.p, .q, .x, .y, .z, .a, .b} := by decide

private theorem sum_states (f : State → ℝ) :
    ∑ state : State, f state = f .p + (f .q + (f .x + (f .y + (f .z + (f .a + f .b))))) := by
  rw [all_states,
    Finset.sum_insert (by decide : State.p ∉ ({.q, .x, .y, .z, .a, .b} : Finset State)),
    Finset.sum_insert (by decide : State.q ∉ ({.x, .y, .z, .a, .b} : Finset State)),
    Finset.sum_insert (by decide : State.x ∉ ({.y, .z, .a, .b} : Finset State)),
    Finset.sum_insert (by decide : State.y ∉ ({.z, .a, .b} : Finset State)),
    Finset.sum_insert (by decide : State.z ∉ ({.a, .b} : Finset State)),
    Finset.sum_insert (by decide : State.a ∉ ({.b} : Finset State)), Finset.sum_singleton]

noncomputable def observe (state : State) : Fin 4 :=
  if state.val ≤ 1 then 0 else if state.val ≤ 4 then 1 else if state.val = 5 then 2 else 3

private noncomputable def edgeMass (start finish : State) : ℝ :=
  if start.val = State.p.val then if finish.val = State.x.val ∨ finish.val = State.y.val then 1 / 2 else 0
  else if start.val = State.q.val then if finish.val = State.z.val then 1 else 0
  else if start.val = State.x.val then if finish.val = State.a.val then 1 else 0
  else if start.val = State.y.val then if finish.val = State.b.val then 1 else 0
  else if start.val = State.z.val then if finish.val = State.a.val ∨ finish.val = State.b.val then 1 / 2 else 0
  else if start.val = State.a.val then if finish.val = State.a.val then 1 else 0
  else if finish.val = State.b.val then 1 else 0

noncomputable def transition (_ : Unit) (start : State) : Distribution (Finset.univ : Finset State) where
  mass := edgeMass start
  nonnegative := by
    intro finish _
    unfold edgeMass
    split_ifs <;> norm_num
  normalized := by
    rw [sum_states]
    fin_cases start <;> norm_num [edgeMass]

private theorem middle_trace_is_mixture (trace : List (Unit × Fin 4)) :
    traceProbability transition observe .z trace =
      (traceProbability transition observe .x trace + traceProbability transition observe .y trace) / 2 := by
  cases trace with
  | nil => norm_num [traceProbability]
  | cons event tail =>
    obtain ⟨action, reading⟩ := event
    simp only [traceProbability, Finset.sum_filter, sum_states]
    by_cases left : (2 : Fin 4) = reading <;> by_cases right : (3 : Fin 4) = reading <;>
      simp [transition, edgeMass, observe, left, right] <;>
      ring

theorem roots_agree_on_finite_traces (trace : List (Unit × Fin 4)) :
    traceProbability transition observe .p trace = traceProbability transition observe .q trace := by
  cases trace with
  | nil => rfl
  | cons event tail =>
    obtain ⟨action, reading⟩ := event
    simp only [traceProbability, Finset.sum_filter, sum_states]
    by_cases middle : (1 : Fin 4) = reading <;>
      simp [transition, edgeMass, observe, middle]
    have mixture : traceProbability transition observe (4 : State) tail =
        (traceProbability transition observe (2 : State) tail + traceProbability transition observe (3 : State) tail) / 2 :=
      middle_trace_is_mixture tail
    rw [mixture]
    ring

theorem roots_agree_in_first_probability_round : probabilityRound transition observe 1 .p .q := by
  refine ⟨rfl, ?_⟩
  intro action representative
  change classProbability (transition action .p) (Setoid.ker observe) representative =
    classProbability (transition action .q) (Setoid.ker observe) representative
  simp only [class_probability_kernel_eq_reading_probability, readingProbability, Finset.sum_filter, sum_states]
  simp [transition, edgeMass]
  change ((if (1 : Fin 4) = observe representative then (2 : ℝ)⁻¹ else 0) +
      if (1 : Fin 4) = observe representative then (2 : ℝ)⁻¹ else 0) =
    if (1 : Fin 4) = observe representative then 1 else 0
  split_ifs <;> norm_num

private theorem left_reading_masses :
    classProbability (transition () .x) (Setoid.ker observe) .a = 1 ∧
      classProbability (transition () .y) (Setoid.ker observe) .a = 0 ∧
      classProbability (transition () .z) (Setoid.ker observe) .a = 1 / 2 := by
  have distinct : (3 : Fin 4) ≠ 2 := by decide
  simp only [class_probability_kernel_eq_reading_probability, readingProbability, Finset.sum_filter, sum_states]
  simp [transition, edgeMass, observe, distinct]

theorem roots_split_in_second_probability_round : ¬ probabilityRound transition observe 2 .p .q := by
  intro related
  let round := probabilityRound transition observe 1
  have includes : round (2 : State) 2 := round.refl' _
  obtain ⟨fromX, fromY, fromZ⟩ := left_reading_masses
  have excludesY : ¬ round (3 : State) 2 := by
    intro same
    have equal := same.2 () .a
    change classProbability (transition () .y) (Setoid.ker observe) .a =
      classProbability (transition () .x) (Setoid.ker observe) .a at equal
    rw [fromY, fromX] at equal
    norm_num at equal
  have excludesZ : ¬ round (4 : State) 2 := by
    intro same
    have equal := same.2 () .a
    change classProbability (transition () .z) (Setoid.ker observe) .a =
      classProbability (transition () .x) (Setoid.ker observe) .a at equal
    rw [fromZ, fromX] at equal
    norm_num at equal
  have equal := related.2 () .x
  change classProbability (transition () .p) round .x = classProbability (transition () .q) round .x at equal
  simp only [classProbability, Finset.sum_filter, sum_states] at equal
  simp [transition, edgeMass, includes, excludesY, excludesZ] at equal

theorem stable_refinements_separate_roots (partition : Setoid State)
    (retains : partition ≤ Setoid.ker observe) (stable : ProbabilityStable transition partition) :
    ¬ partition .p .q := by
  intro same
  exact roots_split_in_second_probability_round
    (stable_le_probability_round transition observe partition retains stable 2 same)

end VerifiedIdent.Examples.ProbabilityRefinement

namespace VerifiedIdent.Examples.ProbabilisticProjection

open VerifiedIdent.Branching

theorem fair_observation_partition_stable : ProbabilityStable fairStep (Setoid.ker observe) := by
  intro action first second same representative
  rw [class_probability_kernel_eq_reading_probability, class_probability_kernel_eq_reading_probability]
  exact fair_step_has_same_next_reading_probabilities action first second same (observe representative)

theorem fair_stable_refinement_is_observation_partition :
    probabilityRound fairStep observe (Nat.card State - Nat.card (Quotient (Setoid.ker observe))) =
      Setoid.ker observe := by
  obtain ⟨retains, _, coarsest⟩ := probability_round_coarsest_stable fairStep observe
  exact le_antisymm retains (coarsest _ le_rfl fair_observation_partition_stable)

end VerifiedIdent.Examples.ProbabilisticProjection
