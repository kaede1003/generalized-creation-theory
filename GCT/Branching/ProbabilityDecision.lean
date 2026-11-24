import GCT.Branching.ProbabilityRefinement

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {actionCount stateCount : Nat} {Observation : Type u}

private def selectPairRow (first : State) (keep : State → State → Bool) : List State → List (State × State)
  | [] => []
  | second :: rest =>
    let remaining := selectPairRow first keep rest
    if keep first second then (first, second) :: remaining else remaining

private def selectPairs (seconds : List State) (keep : State → State → Bool) : List State → List (State × State)
  | [] => []
  | first :: rest => selectPairRow first keep seconds ++ selectPairs seconds keep rest

private theorem select_pair_row_eq_filter (first : State) (keep : State → State → Bool) (seconds : List State) :
    selectPairRow first keep seconds =
      (seconds.map fun second => (first, second)).filter (fun pair => keep pair.1 pair.2) := by
  induction seconds with
  | nil => rfl
  | cons second rest ih =>
    by_cases kept : keep first second = true <;> simp [selectPairRow, kept, ih]

private theorem select_pairs_eq_filter (firsts seconds : List State) (keep : State → State → Bool) :
    selectPairs seconds keep firsts =
      (firsts.flatMap fun first => seconds.map fun second => (first, second)).filter (fun pair => keep pair.1 pair.2) := by
  induction firsts with
  | nil => rfl
  | cons first rest ih => simp [selectPairs, select_pair_row_eq_filter, ih]

private theorem mem_select_pairs_iff (firsts seconds : List State) (keep : State → State → Bool)
    (first second : State) :
    (first, second) ∈ selectPairs seconds keep firsts ↔
      first ∈ firsts ∧ second ∈ seconds ∧ keep first second = true := by
  rw [select_pairs_eq_filter]
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, listedFirst, _, listedSecond, rfl, rfl⟩, kept⟩
    exact ⟨listedFirst, listedSecond, kept⟩
  · rintro ⟨listedFirst, listedSecond, kept⟩
    exact ⟨⟨first, listedFirst, second, listedSecond, rfl, rfl⟩, kept⟩

@[noinline, nospecialize] private def containsPair [BEq State] (first second : State) :
    List (State × State) → Bool
  | [] => false
  | (left, right) :: rest => ((first == left) && (second == right)) || containsPair first second rest

private theorem contains_pair_iff [BEq State] [LawfulBEq State] (first second : State)
    (pairs : List (State × State)) : containsPair first second pairs = true ↔ (first, second) ∈ pairs := by
  induction pairs with
  | nil => simp [containsPair]
  | cons pair rest ih =>
    rcases pair with ⟨left, right⟩
    simp [containsPair, Prod.mk.injEq, ih]

@[noinline, nospecialize] private def sumMatching [Add Weight] [Zero Weight] (weight : State → Weight)
    (inClass : State → Bool) :
    List State → Weight
  | [] => 0
  | state :: rest => (if inClass state then weight state else 0) + sumMatching weight inClass rest

private theorem sum_matching_eq_sum [AddMonoid Weight] (weight : State → Weight) (inClass : State → Bool)
    (states : List State) :
    sumMatching weight inClass states = (states.map fun state => if inClass state then weight state else 0).sum := by
  induction states with
  | nil => rfl
  | cons state rest ih => simp [sumMatching, ih]

@[noinline, nospecialize] private def agreesOnClasses [BEq State] (actions : List Action) (states : List State)
    (weights : Action → State → State → ℚ) (previous : List (State × State)) (first second : State) : Bool :=
  actions.all fun action => states.all fun representative =>
    let inClass := fun finish => containsPair finish representative previous
    decide (sumMatching (weights action first) inClass states = sumMatching (weights action second) inClass states)

@[noinline, nospecialize] private def probabilityPairTable [BEq State] [DecidableEq Observation]
    (actions : List Action) (states : List State)
    (weights : Action → State → State → ℚ) (observe : State → Observation) : Nat → List (State × State)
  | 0 => selectPairs states (fun first second => decide (observe first = observe second)) states
  | depth + 1 =>
    let previous := probabilityPairTable actions states weights observe depth
    selectPairs states (fun first second =>
      decide (observe first = observe second) && agreesOnClasses actions states weights previous first second) states

def checkProbabilityRound [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (depth : Nat) (first second : Fin stateCount) : Bool :=
  let table := probabilityPairTable (List.finRange actionCount) (List.finRange stateCount) weights observe depth
  containsPair first second table

def checkProbabilityEquivalence [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (first second : Fin stateCount) : Bool :=
  checkProbabilityRound weights observe (stateCount - 1) first second

noncomputable def rationalKernel (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1)
    (action : Fin actionCount) (start : Fin stateCount) : Distribution (Finset.univ : Finset (Fin stateCount)) where
  mass finish := weights action start finish
  nonnegative finish _ := Rat.cast_nonneg.mpr (nonnegative action start finish)
  normalized := by
    simpa only [Rat.cast_sum, Rat.cast_one] using congrArg (fun value : ℚ => (value : ℝ)) (normalized action start)

private theorem sum_matching_cast_eq_class_probability (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1) (action : Fin actionCount)
    (start representative : Fin stateCount) (partition : Setoid (Fin stateCount)) (inClass : Fin stateCount → Bool)
    (correct : ∀ finish, inClass finish = true ↔ partition finish representative) :
    (sumMatching (Weight := ℚ) (weights action start) inClass (List.finRange stateCount) : ℝ) =
      classProbability (rationalKernel weights nonnegative normalized action start) partition representative := by
  classical
  rw [sum_matching_eq_sum, ← Fin.sum_univ_def, Rat.cast_sum, classProbability, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro finish _
  by_cases related : partition finish representative
  · simp [rationalKernel, related, (correct finish).mpr related]
  · have notInClass : inClass finish ≠ true := fun kept => related ((correct finish).mp kept)
    simp [rationalKernel, related, notInClass]

theorem check_probability_round_correct [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1)
    (depth : Nat) (first second : Fin stateCount) :
    checkProbabilityRound weights observe depth first second = true ↔
      probabilityRound (rationalKernel weights nonnegative normalized) observe depth first second := by
  induction depth generalizing first second with
  | zero =>
    simp [checkProbabilityRound, probabilityPairTable, contains_pair_iff, mem_select_pairs_iff,
      probabilityRound, Setoid.ker_def]
  | succ depth ih =>
    let actions := List.finRange actionCount
    let states := List.finRange stateCount
    let previous := probabilityPairTable actions states weights observe depth
    let transition := rationalKernel weights nonnegative normalized
    let partition := probabilityRound transition observe depth
    change containsPair first second (probabilityPairTable actions states weights observe (depth + 1)) = true ↔
      observe first = observe second ∧ ∀ action representative,
        classProbability (transition action first) partition representative =
          classProbability (transition action second) partition representative
    have observationAndClasses :
        containsPair first second (probabilityPairTable actions states weights observe (depth + 1)) = true ↔
          observe first = observe second ∧
          agreesOnClasses actions states weights previous first second = true := by
      simp [probabilityPairTable, contains_pair_iff, mem_select_pairs_iff, actions, states, previous]
    rw [observationAndClasses]
    refine and_congr Iff.rfl ?_
    simp only [agreesOnClasses, List.all_eq_true, decide_eq_true_eq, actions, states, List.mem_finRange, true_implies]
    have compare (action : Fin actionCount) (representative : Fin stateCount) :
        sumMatching (weights action first) (fun finish => containsPair finish representative previous)
          (List.finRange stateCount) =
          sumMatching (weights action second) (fun finish => containsPair finish representative previous)
            (List.finRange stateCount) ↔
        classProbability (transition action first) partition representative =
          classProbability (transition action second) partition representative := by
      have correct (finish : Fin stateCount) :
          containsPair finish representative previous = true ↔ partition finish representative := ih finish representative
      have classMass (start : Fin stateCount) :=
        sum_matching_cast_eq_class_probability weights nonnegative normalized action start representative partition _ correct
      rw [← classMass first, ← classMass second, Rat.cast_inj]
    exact ⟨fun agree action representative => (compare action representative).mp (agree action representative),
      fun agree action representative => (compare action representative).mpr (agree action representative)⟩

theorem check_probability_equivalence_correct [DecidableEq Observation]
    (weights : Fin actionCount → Fin stateCount → Fin stateCount → ℚ) (observe : Fin stateCount → Observation)
    (nonnegative : ∀ action start finish, 0 ≤ weights action start finish)
    (normalized : ∀ action start, ∑ finish, weights action start finish = 1) (first second : Fin stateCount) :
    checkProbabilityEquivalence weights observe first second = true ↔
      probabilityRound (rationalKernel weights nonnegative normalized) observe
        (Nat.card (Fin stateCount) - Nat.card (Quotient (Setoid.ker observe))) first second := by
  letI : Nonempty (Quotient (Setoid.ker observe)) := ⟨Quotient.mk _ first⟩
  have positive : 0 < Nat.card (Quotient (Setoid.ker observe)) := Finite.card_pos
  have count : Nat.card (Fin stateCount) = stateCount := by simp [Nat.card_eq_fintype_card]
  have enough : Nat.card (Fin stateCount) - Nat.card (Quotient (Setoid.ker observe)) ≤ stateCount - 1 := by omega
  unfold checkProbabilityEquivalence
  rw [check_probability_round_correct weights observe nonnegative normalized,
    probability_round_eq_coarsest_of_enough (rationalKernel weights nonnegative normalized) observe _ enough]

end GCT.Branching
