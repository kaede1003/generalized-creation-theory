import VerifiedIdent.Branching.SnapshotInitialization
import VerifiedIdent.SourceState.Response

namespace VerifiedIdent.Examples.DatedSnapshotBoundary

open VerifiedIdent.Branching

noncomputable def model : SourceModel (Bool × Bool) Unit Bool where
  admissible := fun _ => True
  act := fun _ state => ⟨(state.val.2, state.val.1), True.intro⟩
  observe := fun state => state.val.1

private noncomputable def stateOf (visible memory : Bool) : model.State := ⟨(visible, memory), True.intro⟩

noncomputable def date (_ : model.State) : Nat := 1750

abbrev View : Bool → Type
  | false => Bool
  | true => Nat

noncomputable def twoScaleReadout : (level : Bool) → model.State → View level
  | false, state => state.val.1
  | true, state => if state.val.1 then 1 else 0

noncomputable def incompatibleRecord : (level : Bool) → View level
  | false => false
  | true => 1

theorem separately_attainable_dated_readings_need_not_combine :
    (∀ level, ∃ state : model.State, date state = 1750 ∧
      twoScaleReadout level state = incompatibleRecord level) ∧
      ¬ ∃ state : model.State, datedSnapshot date twoScaleReadout state = (1750, incompatibleRecord) := by
  constructor
  · intro level
    cases level
    · exact ⟨stateOf false false, rfl, rfl⟩
    · exact ⟨stateOf true false, rfl, rfl⟩
  · rintro ⟨state, snapshot⟩
    have visible := congrFun (congrArg Prod.snd snapshot) false
    have count := congrFun (congrArg Prod.snd snapshot) true
    change state.val.1 = false at visible
    change (if state.val.1 then 1 else 0) = (1 : Nat) at count
    simp [visible] at count

noncomputable def coarseReadout (_ : Unit) (state : model.State) : Bool := state.val.1

theorem coarse_dated_snapshot_has_distinct_same_action_responses :
    ∃ left right : model.State,
      datedSnapshot date coarseReadout left = (1750, fun _ => false) ∧
      datedSnapshot date coarseReadout right = (1750, fun _ => false) ∧
      model.response left [()] ≠ model.response right [()] := by
  refine ⟨stateOf false false, stateOf false true, rfl, rfl, ?_⟩
  change false ≠ true
  decide

noncomputable def fineReadout (level : Bool) (state : model.State) : Bool :=
  if level then state.val.2 else state.val.1

theorem fine_dated_snapshot_determines_response (left right : model.State)
    (same : datedSnapshot date fineReadout left = datedSnapshot date fineReadout right) :
    model.response left = model.response right := by
  have visible : left.val.1 = right.val.1 := congrFun (congrArg Prod.snd same) false
  have memory : left.val.2 = right.val.2 := congrFun (congrArg Prod.snd same) true
  exact congrArg model.response (Subtype.ext (Prod.ext visible memory))

end VerifiedIdent.Examples.DatedSnapshotBoundary
