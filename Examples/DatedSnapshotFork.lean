import VerifiedIdent.Branching.SnapshotInitialization

namespace VerifiedIdent.Examples.DatedSnapshotFork

open VerifiedIdent.Branching (datedSnapshot)

private noncomputable def advance (stage : Fin 3) : Fin 3 :=
  if stage = 0 then 1 else 2

noncomputable def model : SourceModel (Fin 3 × Fin 3) (Bool × Bool) (Fin 3 × Fin 3) where
  admissible := fun _ => True
  act command state :=
    ⟨(if command.1 then advance state.val.1 else state.val.1,
      if command.2 then advance state.val.2 else state.val.2), True.intro⟩
  observe state := state.val

noncomputable def savedHistoryState : model.State := ⟨(0, 0), True.intro⟩

noncomputable def currentHistoryState : model.State := ⟨(1, 1), True.intro⟩

noncomputable def futureCandidate : model.State := ⟨(2, 2), True.intro⟩

theorem candidate_continues_the_original_history :
    model.run [(true, true)] savedHistoryState = currentHistoryState ∧
      model.run [(true, true)] currentHistoryState = futureCandidate :=
  ⟨rfl, rfl⟩

noncomputable def stageDate (stage : Fin 3) : Nat :=
  if stage = 0 then 1750 else if stage = 1 then 2026 else 3100

noncomputable def originalDate (state : model.State) : Nat := stageDate state.val.1

noncomputable def localDate (state : model.State) : Nat := stageDate state.val.2

noncomputable def LevelView : Bool → Type
  | false => Bool
  | true => Fin 3

noncomputable def localObservation (level : Bool) (state : model.State) : LevelView level :=
  match level with
  | false => decide (state.val.2 = 2)
  | true => state.val.2

noncomputable def forkAtSnapshot (current initializer : model.State) : model.State :=
  ⟨(current.val.1, initializer.val.2), True.intro⟩

noncomputable def earlierFork : model.State := forkAtSnapshot currentHistoryState savedHistoryState

noncomputable def laterFork : model.State := forkAtSnapshot currentHistoryState futureCandidate

theorem fork_keeps_initializer_dated_snapshot (current initializer : model.State) :
    datedSnapshot localDate localObservation (forkAtSnapshot current initializer) =
      datedSnapshot localDate localObservation initializer := by
  apply Prod.ext rfl
  funext level
  cases level <;> rfl

theorem historical_original_dates :
    originalDate savedHistoryState = 1750 ∧ originalDate currentHistoryState = 2026 ∧
      originalDate futureCandidate = 3100 :=
  ⟨rfl, rfl, rfl⟩

theorem forks_share_current_original_seed :
    earlierFork.val.1 = currentHistoryState.val.1 ∧ laterFork.val.1 = currentHistoryState.val.1 :=
  ⟨rfl, rfl⟩

theorem earlier_and_later_fork_snapshots :
    let earlier := datedSnapshot localDate localObservation earlierFork
    let later := datedSnapshot localDate localObservation laterFork
    (earlier.1 = 1750 ∧ earlier.2 false = false ∧ earlier.2 true = (0 : Fin 3)) ∧
      (later.1 = 3100 ∧ later.2 false = true ∧ later.2 true = (2 : Fin 3)) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem forks_continue_under_one_shared_command :
    let earlier := model.run [(true, true)] earlierFork
    let later := model.run [(true, true)] laterFork
    originalDate earlier = 3100 ∧ originalDate later = 3100 ∧
      localDate earlier = 2026 ∧ localDate later = 3100 :=
  ⟨rfl, rfl, rfl, rfl⟩

noncomputable def firstCreation : Nat × model.State := (1, laterFork)

noncomputable def secondCreation : Nat × model.State := (2, earlierFork)

theorem creation_order_reverses_local_date_order :
    firstCreation.1 < secondCreation.1 ∧
      (datedSnapshot localDate localObservation secondCreation.2).1 <
        (datedSnapshot localDate localObservation firstCreation.2).1 := by
  change (1 : Nat) < 2 ∧ (1750 : Nat) < 3100
  decide

end VerifiedIdent.Examples.DatedSnapshotFork
