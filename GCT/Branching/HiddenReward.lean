import GCT.Branching.StoppedReward

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Readout : Type w} {Label : Type x}
variable [Fintype Action]

/-- Evaluate a stopped payoff with the joint law of successor, public label, and sampled reward. -/
noncomputable def expectedAtJointHiddenRewardStop {ModelState : Type y}
    (cells : Action → Finset (ModelState × (Label × ℝ)))
    (kernel : (action : Action) → ModelState → Distribution (cells action)) (read : ModelState → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ) :
    Nat → List (Action × (Readout × Label)) → ModelState → ℝ → ℝ
  | 0, _, start, carried => payoff (read start, carried)
  | cap + 1, history, start, carried =>
    if stop history (read start) then payoff (read start, carried)
    else
      ∑ action, (policy history (read start)).mass action *
        (∑ cell ∈ cells action, (kernel action start).mass cell *
          expectedAtJointHiddenRewardStop cells kernel read policy stop payoff cap
            (history ++ [(action, (read cell.1, cell.2.1))]) cell.1 (carried + cell.2.2))

theorem expected_at_joint_hidden_reward_stop_eq_of_projection [Fintype State]
    {CoarseState : Type y} [DecidableEq (CoarseState × (Label × ℝ))]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (project : State → CoarseState) (labels : Action → State → State → Label)
    (fineReward : Action → State → State → ℝ) (cells : Action → Finset (CoarseState × (Label × ℝ)))
    (coarseKernel : (action : Action) → CoarseState → Distribution (cells action))
    (covers : ∀ action start finish, (project finish, (labels action start finish, fineReward action start finish)) ∈
      cells action)
    (rows : ∀ action start cell, cell ∈ cells action → (coarseKernel action (project start)).mass cell =
      readingProbability (transition action start)
        (fun finish => (project finish, (labels action start finish, fineReward action start finish))) cell)
    (read : CoarseState → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition (read ∘ project) labels fineReward policy stop payoff cap history start carried =
      expectedAtJointHiddenRewardStop cells coarseKernel read policy stop payoff cap history (project start) carried := by
  induction cap generalizing history start carried with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop history (read (project start)) = true
    · simp only [expectedAtObservedRewardStop, expectedAtJointHiddenRewardStop, Function.comp_apply, if_pos stopped]
    · simp only [expectedAtObservedRewardStop, expectedAtJointHiddenRewardStop, Function.comp_apply, if_neg stopped, ih]
      apply Finset.sum_congr rfl
      intro action _
      congr 1
      let continuation (cell : CoarseState × (Label × ℝ)) : ℝ :=
        expectedAtJointHiddenRewardStop cells coarseKernel read policy stop payoff cap
          (history ++ [(action, (read cell.1, cell.2.1))]) cell.1 (carried + cell.2.2)
      calc
        _ = ∑ cell ∈ cells action, readingProbability (transition action start)
              (fun finish => (project finish, (labels action start finish, fineReward action start finish))) cell *
                continuation cell :=
          sum_weighted_by_reading (transition action start) _ continuation (cells action)
            (fun finish _ => covers action start finish)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro cell listed
          rw [← rows action start cell listed]

end GCT.Branching
