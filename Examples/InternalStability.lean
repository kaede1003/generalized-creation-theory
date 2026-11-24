import GCT.Branching.History
import GCT.Energy.Invariant
import GCT.SourceState.Response

namespace GCT.Examples.InternalStability

noncomputable def model : SourceModel (Bool × Bool × Bool) Unit Bool where
  admissible := fun _ => True
  act := fun _ state =>
    ⟨(false, if state.val.2.2 then !state.val.2.1 else state.val.2.1, state.val.2.2),
      True.intro⟩
  observe := fun state => state.val.1

private noncomputable def fixedStart : model.State := ⟨(true, false, false), True.intro⟩
private noncomputable def cyclingStart : model.State := ⟨(true, false, true), True.intro⟩

def probe (state : model.State) : Bool := state.val.2.1

private theorem indicator_cleared (action : Unit) (rest : List Unit) (state : model.State) :
    model.observe (model.run (action :: rest) state) = false :=
  GCT.Branching.law_inherited model (fun point => model.observe point = false)
    (fun _ _ _ => rfl) rest (model.act action state) rfl

theorem coarse_responses_agree :
    model.response fixedStart = model.response cyclingStart := by
  funext actions
  cases actions with
  | nil => rfl
  | cons action rest =>
    exact (indicator_cleared action rest fixedStart).trans
      (indicator_cleared action rest cyclingStart).symm

theorem fixed_state_stays (actions : List Unit) :
    model.run actions (model.act () fixedStart) = model.act () fixedStart := by
  induction actions with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem cycling_step_changes_state (actions : List Unit) :
    model.act () (model.run actions cyclingStart) ≠ model.run actions cyclingStart := by
  let point := model.run actions cyclingStart
  have cycles : point.val.2.2 = true :=
    (GCT.Energy.preserves_runs_iff model (fun state => state.val.2.2)).2
      (fun _ _ => rfl) actions cyclingStart
  intro equal
  have sameMemory := congrArg probe equal
  change (if point.val.2.2 then !point.val.2.1 else point.val.2.1) = point.val.2.1 at sameMemory
  rw [cycles] at sameMemory
  cases bit : point.val.2.1 <;> simp [bit] at sameMemory

theorem one_step_probe_distinguishes :
    probe (model.run [()] fixedStart) = false ∧ probe (model.run [()] cyclingStart) = true :=
  ⟨rfl, rfl⟩

example : probe (model.run [(), ()] fixedStart) = probe (model.run [(), ()] cyclingStart) := rfl

theorem next_memory_not_decodable_from_coarse_response :
    ¬ ∃ decode : model.ResponseClass → Bool,
      ∀ state, decode (model.responseClass state) = probe (model.act () state) := by
  intro ⟨decode, correct⟩
  have sameClass : model.responseClass fixedStart = model.responseClass cyclingStart :=
    Quotient.sound coarse_responses_agree
  have impossible : false = true :=
    (correct fixedStart).symm.trans ((congrArg decode sameClass).trans (correct cyclingStart))
  cases impossible

end GCT.Examples.InternalStability
