import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Branching.ProbabilityTable

open scoped BigOperators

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

@[noinline, nospecialize] private def pairTable [BEq State] (states : List State)
    (initial : State → State → Bool) (step : (State → State → Bool) → State → State → Bool) :
    Nat → List (State × State)
  | 0 => selectPairs states initial states
  | depth + 1 =>
    let previous := pairTable states initial step depth
    selectPairs states (step fun first second => containsPair first second previous) states

@[noinline, nospecialize] def check [BEq State] (states : List State) (initial : State → State → Bool)
    (step : (State → State → Bool) → State → State → Bool) (depth : Nat) (first second : State) : Bool :=
  containsPair first second (pairTable states initial step depth)

theorem check_zero_iff [BEq State] [LawfulBEq State] (states : List State) (initial : State → State → Bool)
    (step : (State → State → Bool) → State → State → Bool) (covers : ∀ state, state ∈ states)
    (first second : State) : check states initial step 0 first second = true ↔ initial first second = true := by
  simp [check, pairTable, contains_pair_iff, mem_select_pairs_iff, covers]

theorem check_succ_iff [BEq State] [LawfulBEq State] (states : List State) (initial : State → State → Bool)
    (step : (State → State → Bool) → State → State → Bool) (covers : ∀ state, state ∈ states)
    (depth : Nat) (first second : State) : check states initial step (depth + 1) first second = true ↔
      step (check states initial step depth) first second = true := by
  simp [check, pairTable, contains_pair_iff, mem_select_pairs_iff, covers]
  rfl

@[noinline, nospecialize] def sumMatching [Add Weight] [Zero Weight] (weight : State → Weight)
    (test : State → Bool) : List State → Weight
  | [] => 0
  | state :: rest => (if test state then weight state else 0) + sumMatching weight test rest

private theorem sum_matching_eq_sum [AddMonoid Weight] (weight : State → Weight) (test : State → Bool)
    (states : List State) :
    sumMatching weight test states = (states.map fun state => if test state then weight state else 0).sum := by
  induction states with
  | nil => rfl
  | cons state rest ih => simp [sumMatching, ih]

theorem cast_sum_matching_eq_filter_mass {n : Nat} (weight : Fin n → ℚ) (test : Fin n → Bool)
    (holds : Fin n → Prop) [DecidablePred holds] (correct : ∀ finish, test finish = true ↔ holds finish) :
    (sumMatching (Weight := ℚ) weight test (List.finRange n) : ℝ) =
      ∑ finish ∈ Finset.univ with holds finish, (weight finish : ℝ) := by
  rw [sum_matching_eq_sum, ← Fin.sum_univ_def, Rat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro finish _
  by_cases kept : holds finish
  · simp [kept, (correct finish).mpr kept]
  · have rejected : test finish ≠ true := fun accepted => kept ((correct finish).mp accepted)
    simp [kept, rejected]

end VerifiedIdent.Branching.ProbabilityTable
