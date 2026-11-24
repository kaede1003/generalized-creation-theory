import GCT.Branching.History

namespace GCT.Examples.Branching

open GCT.Branching

noncomputable def model : SourceModel (Bool × Bool) Bool Bool where
  admissible := fun _ => True
  act := fun action state =>
    ⟨(if action then !state.val.1 else false, state.val.2), True.intro⟩
  observe := fun state => state.val.1

private noncomputable def origin : model.State := ⟨(false, true), True.intro⟩
private abbrev left : List Bool := [false, false]
private abbrev right : List Bool := [true, false]

theorem tag_inherited (history : List Bool) : (model.run history origin).val.2 = true := by
  exact law_inherited model (fun state => state.val.2 = true)
    (fun _ _ holds => holds) history origin rfl

example : origin.val.1 = false ∧ (model.run [true] origin).val.1 ≠ false :=
  ⟨rfl, by decide⟩

theorem distinct_histories_can_merge :
    left ≠ right ∧
      model.run [false] origin ≠ model.run [true] origin ∧
      model.run left origin = model.run right origin := by
  refine ⟨by decide, ?_, rfl⟩
  intro equal
  have impossible : false = true := congrArg model.observe equal
  cases impossible

example (suffix : List Bool) :
    model.run (left ++ suffix) origin = model.run (right ++ suffix) origin :=
  (same_continuations_iff model origin left right).2 distinct_histories_can_merge.2.2 suffix

def selectLeft (history : List Bool) : Prop := history = left

def selectBoth (history : List Bool) : Prop := history = left ∨ history = right

example : selectLeft left ∧ ¬ selectLeft right ∧ selectBoth left ∧ selectBoth right :=
  ⟨rfl, distinct_histories_can_merge.1.symm, Or.inl rfl, Or.inr rfl⟩

end GCT.Examples.Branching
