import VerifiedIdent.Generator.Basic

namespace VerifiedIdent.Examples.SnapshotBranchingBoundary

abbrev Command := Bool × Bool

/-- The original reads the old child bit. The child command writes the next child bit. -/
noncomputable def model : SourceModel (Bool × Bool) Command Bool where
  admissible := fun _ => True
  act := fun command state =>
    ⟨(if command.1 then !state.val.2 else state.val.2, command.2), True.intro⟩
  observe := fun state => state.val.1

noncomputable def copiedSnapshot : model.State := ⟨(false, false), True.intro⟩

theorem delayed_original_interference :
    let first : List Command := [(false, false), (false, false)]
    let second : List Command := [(false, true), (false, false)]
    first.map Prod.fst = second.map Prod.fst ∧ first.tail = second.tail ∧
      model.observe (model.run (first.take 1) copiedSnapshot) = model.observe copiedSnapshot ∧
      model.observe (model.run (second.take 1) copiedSnapshot) = model.observe copiedSnapshot ∧
      model.observe (model.run first copiedSnapshot) ≠ model.observe (model.run second copiedSnapshot) :=
  ⟨rfl, rfl, rfl, rfl, (by decide : false ≠ true)⟩

theorem same_original_and_command_can_give_different_successor_readings :
    let first := model.act (false, false) copiedSnapshot
    let second := model.act (false, true) copiedSnapshot
    model.observe first = model.observe second ∧ first.val.2 ≠ second.val.2 ∧
      model.observe (model.act (false, false) first) ≠ model.observe (model.act (false, false) second) :=
  ⟨rfl, (by decide : false ≠ true), (by decide : false ≠ true)⟩

theorem no_compatible_original_update :
    ¬ ∃ next : Command → Bool → Bool, ∀ command state,
      next command (model.observe state) = model.observe (model.act command state) := by
  rintro ⟨next, compatible⟩
  have first : next (false, false) false = false :=
    compatible (false, false) (model.act (false, false) copiedSnapshot)
  have second : next (false, false) false = true :=
    compatible (false, false) (model.act (false, true) copiedSnapshot)
  exact (by decide : false ≠ true) (first.symm.trans second)

end VerifiedIdent.Examples.SnapshotBranchingBoundary
