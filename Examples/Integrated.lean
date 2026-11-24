import Examples.Invariants
import GCT.Branching.Projected
import GCT.Hierarchy.Dynamics

namespace GCT.Examples.Integrated

open GCT.Examples.Invariants (bitWeight)

noncomputable def model : SourceModel (Bool × Bool × Bool) Bool Bool where
  admissible := fun _ => True
  act := fun control state => ⟨(state.val.2.1, control, state.val.2.2), True.intro⟩
  observe := fun state => state.val.1

noncomputable def joint (state : model.State) : Bool × Nat :=
  (state.val.1, bitWeight state.val.1 + bitWeight state.val.2.1)

private noncomputable def origin : model.State := ⟨(false, false, false), True.intro⟩

example (first second : Bool) :
    (model.run [first, second] origin).val = (first, second, false) := rfl

theorem joint_reachable_iff (bit : Bool) (count : Nat) :
    (∃ state : model.State, joint state = (bit, count)) ↔
      count = bitWeight bit ∨ count = bitWeight bit + 1 := by
  constructor
  · intro ⟨state, equal⟩
    have sameBit : state.val.1 = bit := congrArg Prod.fst equal
    have sameCount : bitWeight state.val.1 + bitWeight state.val.2.1 = count :=
      congrArg Prod.snd equal
    rw [sameBit] at sameCount
    cases memory : state.val.2.1 with
    | false =>
      rw [memory] at sameCount
      exact Or.inl sameCount.symm
    | true =>
      rw [memory] at sameCount
      exact Or.inr sameCount.symm
  · intro reachable
    rcases reachable with rfl | rfl
    · exact ⟨⟨(bit, false, false), True.intro⟩, rfl⟩
    · exact ⟨⟨(bit, true, false), True.intro⟩, rfl⟩

example : ∃ state : model.State, (joint state).1 = true :=
  ⟨⟨(true, false, false), True.intro⟩, rfl⟩

example : ∃ state : model.State, (joint state).2 = 0 :=
  ⟨⟨(false, false, false), True.intro⟩, rfl⟩

example : ¬ ∃ state : model.State, joint state = (true, 0) := by
  intro reached
  have impossible : (0 : Nat) = 1 ∨ (0 : Nat) = 2 := (joint_reachable_iff true 0).1 reached
  rcases impossible with zeroOne | zeroTwo
  · cases zeroOne
  · cases zeroTwo

theorem delayed_difference_then_merge :
    model.observe (model.run [false] origin) = model.observe (model.run [true] origin) ∧
    model.observe (model.run [false, false] origin) ≠
      model.observe (model.run [true, false] origin) ∧
    model.run [false, false, false] origin = model.run [true, false, false] origin :=
  ⟨rfl, by decide, rfl⟩

private theorem weight_separates (first second : Bool)
    (equal : bitWeight first = bitWeight second) : first = second := by
  cases first <;> cases second <;> simp [bitWeight] at equal ⊢

theorem joint_preserved_by_step (control : Bool) (first second : model.State)
    (equal : joint first = joint second) :
    joint (model.act control first) = joint (model.act control second) := by
  have sameVisible : first.val.1 = second.val.1 := congrArg (fun view : Bool × Nat => view.1) equal
  have sameCount : bitWeight first.val.1 + bitWeight first.val.2.1 =
      bitWeight second.val.1 + bitWeight second.val.2.1 := congrArg Prod.snd equal
  rw [sameVisible] at sameCount
  have sameMemory := weight_separates _ _ (Nat.add_left_cancel sameCount)
  change (first.val.2.1, bitWeight first.val.2.1 + bitWeight control) =
    (second.val.2.1, bitWeight second.val.2.1 + bitWeight control)
  rw [sameMemory]

example (control : Bool) :
    ∃ step : GCT.Clock.Reading joint → GCT.Clock.Reading joint,
      ∀ state, step (GCT.Clock.read joint state) = GCT.Clock.read joint (model.act control state) := by
  obtain ⟨step, correct, _⟩ :=
    (GCT.Hierarchy.step_descends_iff model joint control).2 (joint_preserved_by_step control)
  exact ⟨step, correct⟩

theorem tag_preserved (actions : List Bool) (state : model.State) :
    (model.run actions state).val.2.2 = state.val.2.2 :=
  (GCT.Energy.preserves_runs_iff model (fun state => state.val.2.2)).2 (fun _ _ => rfl)
    actions state

theorem joint_futures_can_hide_conserved_tag :
    ∃ first second : model.State, ∀ suffix,
      joint (model.run suffix first) = joint (model.run suffix second) ∧
        (model.run suffix first).val.2.2 ≠ (model.run suffix second).val.2.2 := by
  let other : model.State := ⟨(false, false, true), True.intro⟩
  refine ⟨origin, other, fun suffix => ⟨?_, ?_⟩⟩
  · exact GCT.Branching.run_preserves_projection model joint joint_preserved_by_step
      suffix origin other rfl
  · rw [tag_preserved, tag_preserved]
    change false ≠ true
    decide

end GCT.Examples.Integrated
