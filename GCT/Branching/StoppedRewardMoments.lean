import GCT.Branching.HiddenReward
import GCT.Branching.RewardMoments

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Readout : Type w} {Label : Type x}
variable [Fintype Action]

private theorem quadratic_add (constant linear quadratic base increment : ℝ) :
    constant + linear * (base + increment) + quadratic * (base + increment) ^ 2 =
      (constant + linear * base + quadratic * base ^ 2) +
        (linear + 2 * quadratic * base) * increment + quadratic * increment ^ 2 := by
  ring

theorem expected_at_joint_hidden_reward_stop_is_quadratic {ModelState : Type y}
    (cells : Action → Finset (ModelState × (Label × ℝ)))
    (kernel : (action : Action) → ModelState → Distribution (cells action)) (read : ModelState → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (constant linear quadratic : Readout → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : ModelState) :
    ∃ c l q : ℝ, ∀ carried,
      expectedAtJointHiddenRewardStop cells kernel read policy stop
        (fun outcome => constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2)
        cap history start carried = c + l * carried + q * carried ^ 2 := by
  let payoff (outcome : Readout × ℝ) : ℝ :=
    constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2
  change ∃ c l q : ℝ, ∀ carried,
    expectedAtJointHiddenRewardStop cells kernel read policy stop payoff cap history start carried =
      c + l * carried + q * carried ^ 2
  induction cap generalizing history start with
  | zero => exact ⟨constant (read start), linear (read start), quadratic (read start), fun _ => rfl⟩
  | succ cap ih =>
    by_cases stopped : stop history (read start) = true
    · refine ⟨constant (read start), linear (read start), quadratic (read start), ?_⟩
      intro carried
      simp only [expectedAtJointHiddenRewardStop, if_pos stopped, payoff]
    · have future (action : Action) (cell : ModelState × (Label × ℝ)) :
          ∃ c l q : ℝ, ∀ carried,
            expectedAtJointHiddenRewardStop cells kernel read policy stop payoff cap
              (history ++ [(action, (read cell.1, cell.2.1))]) cell.1 carried = c + l * carried + q * carried ^ 2 :=
          ih _ _
      choose c l q computes using future
      let average (coefficient : Action → ModelState × (Label × ℝ) → ℝ) : ℝ :=
        ∑ action, (policy history (read start)).mass action *
          ∑ cell ∈ cells action, (kernel action start).mass cell * coefficient action cell
      let shiftedConstant (action : Action) (cell : ModelState × (Label × ℝ)) : ℝ :=
        c action cell + l action cell * cell.2.2 + q action cell * cell.2.2 ^ 2
      let shiftedLinear (action : Action) (cell : ModelState × (Label × ℝ)) : ℝ :=
        l action cell + 2 * q action cell * cell.2.2
      refine ⟨average shiftedConstant, average shiftedLinear, average q, ?_⟩
      intro carried
      simp only [expectedAtJointHiddenRewardStop, if_neg stopped]
      calc
        _ = average (fun action cell => shiftedConstant action cell + shiftedLinear action cell * carried +
              q action cell * carried ^ 2) := by
          unfold average
          apply Finset.sum_congr rfl
          intro action _
          congr 1
          apply Finset.sum_congr rfl
          intro cell _
          rw [computes action cell, add_comm carried cell.2.2, quadratic_add]
        _ = _ := by
          simp only [average, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

theorem expected_at_joint_hidden_reward_stop_eq_of_moments [Fintype State]
    {CoarseState : Type y} [DecidableEq (CoarseState × Label)]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (project : State → CoarseState) (labels : Action → State → State → Label)
    (fineReward : Action → State → State → ℝ) (cells : Action → Finset (CoarseState × (Label × ℝ)))
    (coarseKernel : (action : Action) → CoarseState → Distribution (cells action))
    (moments : ∀ action start (target : CoarseState × Label) (k : Nat), k ≤ 2 →
      rewardMomentAt (transition action start) (fun finish => (project finish, labels action start finish))
          (fineReward action start) target k =
        rewardMomentAt (coarseKernel action (project start)) (fun cell => (cell.1, cell.2.1))
          (fun cell => cell.2.2) target k)
    (read : CoarseState → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (constant linear quadratic : Readout → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition (read ∘ project) labels fineReward policy stop
        (fun outcome => constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2)
        cap history start carried =
      expectedAtJointHiddenRewardStop cells coarseKernel read policy stop
        (fun outcome => constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2)
        cap history (project start) carried := by
  let payoff (outcome : Readout × ℝ) : ℝ :=
    constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2
  change expectedAtObservedRewardStop transition (read ∘ project) labels fineReward policy stop payoff
      cap history start carried =
    expectedAtJointHiddenRewardStop cells coarseKernel read policy stop payoff cap history (project start) carried
  induction cap generalizing history start carried with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop history (read (project start)) = true
    · simp only [expectedAtObservedRewardStop, expectedAtJointHiddenRewardStop, Function.comp_apply, if_pos stopped]
    · simp only [expectedAtObservedRewardStop, expectedAtJointHiddenRewardStop, Function.comp_apply, if_neg stopped, ih]
      apply Finset.sum_congr rfl
      intro action _
      congr 1
      let continuation (target : CoarseState × Label) (value : ℝ) : ℝ :=
        expectedAtJointHiddenRewardStop cells coarseKernel read policy stop payoff cap
          (history ++ [(action, (read target.1, target.2))]) target.1 value
      have future (target : CoarseState × Label) : ∃ c l q : ℝ, ∀ value,
          continuation target value = c + l * value + q * value ^ 2 :=
        expected_at_joint_hidden_reward_stop_is_quadratic cells coarseKernel read policy stop constant linear quadratic
          cap (history ++ [(action, (read target.1, target.2))]) target.1
      choose c l q computes using future
      let shiftedConstant (target : CoarseState × Label) : ℝ :=
        c target + l target * carried + q target * carried ^ 2
      let shiftedLinear (target : CoarseState × Label) : ℝ := l target + 2 * q target * carried
      have expand (target : CoarseState × Label) (reward : ℝ) : continuation target (carried + reward) =
          shiftedConstant target + shiftedLinear target * reward + q target * reward ^ 2 := by
        rw [computes target, quadratic_add]
      change (∑ finish, (transition action start).mass finish *
          continuation (project finish, labels action start finish) (carried + fineReward action start finish)) =
        ∑ cell ∈ cells action, (coarseKernel action (project start)).mass cell *
          continuation (cell.1, cell.2.1) (carried + cell.2.2)
      simp only [expand]
      exact sum_weighted_quadratics_eq_of_moments (transition action start) (coarseKernel action (project start))
        (fun finish => (project finish, labels action start finish)) (fun cell => (cell.1, cell.2.1))
        (fineReward action start) (fun cell => cell.2.2) (moments action start) shiftedConstant shiftedLinear q

end GCT.Branching
