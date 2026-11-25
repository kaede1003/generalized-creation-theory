import GCT.Branching.ForkIndependence

namespace GCT.Examples.SnapshotBranching

noncomputable def model : SourceModel (Bool × Bool) (Bool × Bool) (Bool × Bool) where
  admissible := fun _ => True
  act command state :=
    ⟨(if command.1 then !state.val.1 else state.val.1,
      if command.2 then !state.val.2 else state.val.2), True.intro⟩
  observe state := state.val

noncomputable def originalReadout (state : model.State) : Bool := state.val.1

noncomputable def branchReadout (state : model.State) : Bool := state.val.2

noncomputable def savedState : model.State := ⟨(false, true), True.intro⟩

noncomputable def currentState : model.State := ⟨(true, false), True.intro⟩

/-- Keep the current original component and initialize the branch from the saved component. -/
noncomputable def forkAtSnapshot (current saved : model.State) : model.State :=
  ⟨(originalReadout current, branchReadout saved), True.intro⟩

theorem fork_at_snapshot_readouts (current saved : model.State) :
    originalReadout (forkAtSnapshot current saved) = originalReadout current ∧
      branchReadout (forkAtSnapshot current saved) = branchReadout saved :=
  ⟨rfl, rfl⟩

theorem concrete_fork_readout :
    model.observe (forkAtSnapshot currentState savedState) = (true, true) := rfl

theorem original_step_noninterference (command firstBranch secondBranch : Bool)
    (first second : model.State) (same : originalReadout first = originalReadout second) :
    originalReadout (model.act (command, firstBranch) first) =
      originalReadout (model.act (command, secondBranch) second) :=
  congrArg (fun bit => if command then !bit else bit) same

theorem branch_step_noninterference (command firstOriginal secondOriginal : Bool)
    (first second : model.State) (same : branchReadout first = branchReadout second) :
    branchReadout (model.act (firstOriginal, command) first) =
      branchReadout (model.act (secondOriginal, command) second) :=
  congrArg (fun bit => if command then !bit else bit) same

theorem original_runs_noninterfering (first second : List (Bool × Bool))
    (sameCommands : first.map Prod.fst = second.map Prod.fst)
    (left right : model.State) (sameOriginal : originalReadout left = originalReadout right) :
    originalReadout (model.run first left) = originalReadout (model.run second right) :=
  (GCT.Branching.original_run_noninterference_iff model originalReadout).mpr original_step_noninterference
    first second sameCommands left right sameOriginal

theorem changed_branch_command_preserves_original :
    let start := forkAtSnapshot currentState savedState
    originalReadout (model.run [(true, false)] start) = originalReadout (model.run [(true, true)] start) ∧
      branchReadout (model.run [(true, false)] start) ≠ branchReadout (model.run [(true, true)] start) :=
  ⟨original_runs_noninterfering _ _ rfl _ _ rfl, by decide⟩

theorem changed_original_command_can_change_original :
    let start := forkAtSnapshot currentState savedState
    originalReadout (model.run [(false, false)] start) ≠ originalReadout (model.run [(true, false)] start) ∧
      branchReadout (model.run [(false, false)] start) = branchReadout (model.run [(true, false)] start) :=
  ⟨by decide, branch_step_noninterference false false true _ _ rfl⟩

end GCT.Examples.SnapshotBranching
