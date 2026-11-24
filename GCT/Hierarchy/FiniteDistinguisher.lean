import GCT.Hierarchy.FiniteHorizon

namespace GCT.Hierarchy

private def prependWords (action : Action) : List (List Action) → List (List Action)
  | [] => []
  | word :: rest => (action :: word) :: prependWords action rest

private theorem prependWords_eq_map (action : Action) (words : List (List Action)) :
    prependWords action words = words.map (List.cons action) := by
  induction words with
  | nil => rfl
  | cons word rest ih => simp [prependWords, ih]

private def extendWords (suffixes : List (List Action)) : List Action → List (List Action)
  | [] => []
  | action :: rest => prependWords action suffixes ++ extendWords suffixes rest

private theorem extendWords_eq_flatMap (alphabet : List Action) (suffixes : List (List Action)) :
    extendWords suffixes alphabet = alphabet.flatMap (fun action => suffixes.map (List.cons action)) := by
  induction alphabet with
  | nil => rfl
  | cons action rest ih => simp [extendWords, prependWords_eq_map, ih]

def wordsThrough (alphabet : List Action) : Nat → List (List Action)
  | 0 => [[]]
  | horizon + 1 => [] :: extendWords (wordsThrough alphabet horizon) alphabet

theorem mem_words_through_iff (alphabet : List Action) (horizon : Nat) (word : List Action) :
    word ∈ wordsThrough alphabet horizon ↔
      word.length ≤ horizon ∧ ∀ action ∈ word, action ∈ alphabet := by
  induction horizon generalizing word with
  | zero => cases word <;> simp [wordsThrough]
  | succ horizon ih =>
    cases word with
    | nil => simp [wordsThrough]
    | cons action rest =>
      constructor
      · intro included
        rw [wordsThrough, extendWords_eq_flatMap, List.mem_cons] at included
        rcases included with impossible | included
        · cases impossible
        obtain ⟨head, listed, prefixed⟩ := List.mem_flatMap.mp included
        obtain ⟨tail, inShorter, equal⟩ := List.mem_map.mp prefixed
        obtain ⟨rfl, rfl⟩ := List.cons.inj equal
        obtain ⟨within, usesAlphabet⟩ := (ih _).mp inShorter
        refine ⟨Nat.succ_le_succ within, ?_⟩
        intro a member
        rcases List.mem_cons.mp member with rfl | later
        · exact listed
        · exact usesAlphabet a later
      · rintro ⟨within, usesAlphabet⟩
        rw [wordsThrough, extendWords_eq_flatMap]
        apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨action, usesAlphabet action (by simp), ?_⟩
        apply List.mem_map_of_mem
        exact (ih rest).mpr ⟨Nat.le_of_succ_le_succ within,
          fun later member => usesAlphabet later (List.mem_cons_of_mem action member)⟩

def findDifference [DecidableEq Observation] (alphabet : List Action) (horizon : Nat)
    (first second : List Action → Observation) : Option (List Action) :=
  (wordsThrough alphabet horizon).find? fun word => decide (first word ≠ second word)

theorem find_difference_sound [DecidableEq Observation] (alphabet : List Action) (horizon : Nat)
    (first second : List Action → Observation) (word : List Action)
    (found : findDifference alphabet horizon first second = some word) :
    word.length ≤ horizon ∧ (∀ action ∈ word, action ∈ alphabet) ∧ first word ≠ second word := by
  obtain ⟨within, usesAlphabet⟩ := (mem_words_through_iff alphabet horizon word).mp
    (List.mem_of_find?_eq_some found)
  have differs := List.find?_some (p := fun candidate => decide (first candidate ≠ second candidate)) found
  exact ⟨within, usesAlphabet, of_decide_eq_true differs⟩

theorem find_difference_none_iff [DecidableEq Observation] (alphabet : List Action) (horizon : Nat)
    (first second : List Action → Observation) :
    findDifference alphabet horizon first second = none ↔
      ∀ word, word.length ≤ horizon → (∀ action ∈ word, action ∈ alphabet) → first word = second word := by
  simp only [findDifference, List.find?_eq_none, mem_words_through_iff, decide_eq_true_eq, not_not]
  exact ⟨fun agrees word within listed => agrees word ⟨within, listed⟩,
    fun agrees word ⟨within, listed⟩ => agrees word within listed⟩

theorem find_difference_none_iff_response_eq [DecidableEq Observation]
    (model : SourceModel Raw Action Observation) [Finite model.State]
    (alphabet : List Action) (alphabetCovers : ∀ action, action ∈ alphabet)
    (horizon : Nat) (enough : Nat.card model.State - 2 ≤ horizon) (first second : model.State) :
    findDifference alphabet horizon (model.response first) (model.response second) = none ↔
      model.response first = model.response second := by
  rw [find_difference_none_iff]
  constructor
  · intro agrees
    classical
    by_contra different
    obtain ⟨word, short, separates⟩ := distinguishing_word_within_state_bound model first second different
    exact separates (agrees word (Nat.le_trans short enough) (fun action _ => alphabetCovers action))
  · intro equal word _ _
    exact congrFun equal word

theorem find_difference_none_iff_response_eq_of_lists [DecidableEq Observation]
    (model : SourceModel Raw Action Observation)
    (alphabet : List Action) (alphabetCovers : ∀ action, action ∈ alphabet)
    (states : List model.State) (statesCover : ∀ state, state ∈ states) (first second : model.State) :
    findDifference alphabet (states.length - 2) (model.response first) (model.response second) = none ↔
      model.response first = model.response second := by
  let fromIndex (index : Fin states.length) := states[index.val]'index.isLt
  have surjective : Function.Surjective fromIndex := by
    intro state
    obtain ⟨index, within, reads⟩ := List.mem_iff_getElem.mp (statesCover state)
    exact ⟨⟨index, within⟩, reads⟩
  letI : Finite model.State := Finite.of_surjective fromIndex surjective
  have stateCount : Nat.card model.State ≤ states.length := by
    simpa only [Nat.card_eq_fintype_card (α := Fin states.length), Fintype.card_fin] using
      Nat.card_le_card_of_surjective fromIndex surjective
  exact find_difference_none_iff_response_eq model alphabet alphabetCovers _ (Nat.sub_le_sub_right stateCount 2)
    first second

end GCT.Hierarchy
