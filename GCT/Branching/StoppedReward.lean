import GCT.Branching.ObservationLaw

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Readout : Type w} {Label : Type x}
variable [Fintype Action]

/-- Evaluate a bounded stopped payoff from public observations and accumulated edge rewards. -/
noncomputable def expectedAtObservedRewardStop [Fintype State]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (labels : Action → State → State → Label)
    (fineReward : Action → State → State → ℝ)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ) :
    Nat → List (Action × (Readout × Label)) → State → ℝ → ℝ
  | 0, _, start, carried => payoff (observe start, carried)
  | cap + 1, history, start, carried =>
    if stop history (observe start) then payoff (observe start, carried)
    else
      ∑ action, (policy history (observe start)).mass action *
        (∑ finish, (transition action start).mass finish *
          expectedAtObservedRewardStop transition observe labels fineReward policy stop payoff cap
            (history ++ [(action, (observe finish, labels action start finish))])
            finish (carried + fineReward action start finish))

/-- Evaluate the stopped reward using a joint successor-state and public-label kernel. -/
noncomputable def expectedAtJointRewardStop {ModelState : Type y}
    (cells : Action → Finset (ModelState × Label))
    (kernel : (action : Action) → ModelState → Distribution (cells action)) (read : ModelState → Readout)
    (coarseReward : Action → ModelState → ModelState → Label → ℝ)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ) :
    Nat → List (Action × (Readout × Label)) → ModelState → ℝ → ℝ
  | 0, _, start, carried => payoff (read start, carried)
  | cap + 1, history, start, carried =>
    if stop history (read start) then payoff (read start, carried)
    else
      ∑ action, (policy history (read start)).mass action *
        (∑ cell ∈ cells action, (kernel action start).mass cell *
          expectedAtJointRewardStop cells kernel read coarseReward policy stop payoff cap
            (history ++ [(action, (read cell.1, cell.2))]) cell.1 (carried + coarseReward action start cell.1 cell.2))

theorem expected_at_joint_reward_stop_eq_of_projection [Fintype State]
    {CoarseState : Type y} [DecidableEq (CoarseState × Label)]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (project : State → CoarseState) (labels : Action → State → State → Label)
    (cells : Action → Finset (CoarseState × Label))
    (coarseKernel : (action : Action) → CoarseState → Distribution (cells action))
    (covers : ∀ action start finish, (project finish, labels action start finish) ∈ cells action)
    (rows : ∀ action start cell, cell ∈ cells action → (coarseKernel action (project start)).mass cell =
      readingProbability (transition action start) (fun finish => (project finish, labels action start finish)) cell)
    (fineReward : Action → State → State → ℝ) (coarseReward : Action → CoarseState → CoarseState → Label → ℝ)
    (agrees : ∀ action start finish, 0 < (transition action start).mass finish →
      fineReward action start finish = coarseReward action (project start) (project finish) (labels action start finish))
    (read : CoarseState → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition (read ∘ project) labels fineReward policy stop payoff cap history start carried =
      expectedAtJointRewardStop cells coarseKernel read coarseReward policy stop payoff cap history (project start) carried := by
  induction cap generalizing history start carried with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop history (read (project start)) = true
    · simp only [expectedAtObservedRewardStop, expectedAtJointRewardStop, Function.comp_apply, if_pos stopped]
    · simp only [expectedAtObservedRewardStop, expectedAtJointRewardStop, Function.comp_apply, if_neg stopped]
      apply Finset.sum_congr rfl
      intro action _
      congr 1
      let continuation (cell : CoarseState × Label) : ℝ :=
        expectedAtJointRewardStop cells coarseKernel read coarseReward policy stop payoff cap
          (history ++ [(action, (read cell.1, cell.2))]) cell.1
          (carried + coarseReward action (project start) cell.1 cell.2)
      calc
        _ = ∑ finish, (transition action start).mass finish * continuation (project finish, labels action start finish) := by
          apply Finset.sum_congr rfl
          intro finish listed
          by_cases positive : 0 < (transition action start).mass finish
          · rw [ih, agrees action start finish positive]
          · have zero := le_antisymm (le_of_not_gt positive) ((transition action start).nonnegative finish listed)
            simp only [zero, zero_mul]
        _ = ∑ cell ∈ cells action,
              readingProbability (transition action start) (fun finish => (project finish, labels action start finish)) cell *
                continuation cell :=
          sum_weighted_by_reading (transition action start) _ continuation (cells action)
            (fun finish _ => covers action start finish)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro cell listed
          rw [← rows action start cell listed]

end GCT.Branching
