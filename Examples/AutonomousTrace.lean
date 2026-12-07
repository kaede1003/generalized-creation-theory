import VerifiedIdent.Causality.AutonomousTrace
import Mathlib.Tactic.FinCases

namespace VerifiedIdent.Examples.AutonomousTrace

open VerifiedIdent.Causality

def alternatingTrace : Unit → ℕ → Bool
  | _, 0 => false
  | scenario, time + 1 => !(alternatingTrace scenario time)

noncomputable def alternatingModel : AutonomousModel Bool Unit Bool where
  step := Bool.not
  read := id
  start := fun _ => false

theorem alternating_model_realizes : alternatingModel.Realizes alternatingTrace := by
  intro scenario time
  induction time with
  | zero => rfl
  | succ time ih =>
    simpa [AutonomousModel.stateAt, Function.iterate_succ_apply', alternatingModel,
      alternatingTrace] using congrArg Bool.not ih

/-- The two starting readings distinguish the two suffixes of the alternating trace. -/
theorem alternating_requires_two_states {State : Type*} [Finite State]
    (model : AutonomousModel State Unit Bool) (realizes : model.Realizes alternatingTrace) :
    2 ≤ Nat.card State := by
  apply state_card_lower_bound_of_distinguishing_suffixes model realizes
    (fun index : Fin 2 => ((), index.val))
  intro first second different
  refine ⟨0, ?_⟩
  fin_cases first <;> fin_cases second <;> simp [traceSuffix, alternatingTrace] at different ⊢

def delayedTrace (_ : Unit) (time : ℕ) : Bool := decide (3 ≤ time)

private noncomputable def saturatedStep (state : Fin 4) : Fin 4 :=
  ⟨min (state.val + 1) 3, by omega⟩

noncomputable def delayedModel : AutonomousModel (Fin 4) Unit Bool where
  step := saturatedStep
  read := fun state => decide (3 ≤ state.val)
  start := fun _ => 0

private theorem delayed_state (scenario : Unit) (time : ℕ) :
    (delayedModel.stateAt scenario time).val = min time 3 := by
  induction time with
  | zero => rfl
  | succ time ih =>
    unfold AutonomousModel.stateAt at ih ⊢
    rw [Function.iterate_succ_apply']
    change min (((delayedModel.step^[time]) (delayedModel.start scenario)).val + 1) 3 = _
    rw [ih]
    omega

theorem delayed_model_realizes : delayedModel.Realizes delayedTrace := by
  intro scenario time
  change decide (3 ≤ (delayedModel.stateAt scenario time).val) = decide (3 ≤ time)
  rw [delayed_state]
  have same : (3 ≤ min time 3) = (3 ≤ time) := propext (by omega)
  simp only [same]

/-- Among times 0 through 3, the later continuation first turns true at a smaller offset. -/
theorem delayed_requires_four_states {State : Type*} [Finite State]
    (model : AutonomousModel State Unit Bool) (realizes : model.Realizes delayedTrace) :
    4 ≤ Nat.card State := by
  apply state_card_lower_bound_of_distinguishing_suffixes model realizes
    (fun index : Fin 4 => ((), index.val))
  intro first second different
  have distinct : first.val ≠ second.val := fun equal => different (Fin.ext equal)
  refine ⟨3 - max first.val second.val, ?_⟩
  rcases lt_or_gt_of_ne distinct with earlier | later
  · have notYet : ¬3 ≤ first.val + (3 - max first.val second.val) := by omega
    have now : 3 ≤ second.val + (3 - max first.val second.val) := by omega
    simp [traceSuffix, delayedTrace, notYet, now]
  · have now : 3 ≤ first.val + (3 - max first.val second.val) := by omega
    have notYet : ¬3 ≤ second.val + (3 - max first.val second.val) := by omega
    simp [traceSuffix, delayedTrace, notYet, now]

def scenarioTrace (scenario : Bool) (_time : ℕ) : Bool := scenario

/-- A fixed full starting state cannot realize both constant scenario traces. -/
theorem different_scenarios_require_different_starts {State : Type*}
    (model : AutonomousModel State Bool Bool) (realizes : model.Realizes scenarioTrace) :
    model.start false ≠ model.start true := by
  intro sameStart
  have same := traces_eq_of_same_start model realizes sameStart
  exact Bool.false_ne_true (congrFun same 0)

end VerifiedIdent.Examples.AutonomousTrace
