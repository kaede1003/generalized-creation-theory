import GCT.Energy.StoppedLedgerMoments
import GCT.Causality.ProbabilisticFeedback

namespace GCT.Examples.StoppedRewardMomentReplay

open GCT.Branching GCT.Causality GCT.Energy GCT.Entropy
open scoped BigOperators

abbrev State := Fin 3
abbrev History := List (Unit × (Unit × Unit))

noncomputable local instance : DecidableEq ℝ := Classical.decEq _

noncomputable def weights (start finish : State) : ℝ :=
  if start.val = 1 then if finish.val = 1 then 3 / 4 else 1 / 8
  else if finish.val = 1 then 0 else 1 / 2

noncomputable def transition (_ : Unit) (start : State) : Distribution (Finset.univ : Finset State) where
  mass := weights start
  nonnegative finish _ := by unfold weights; split_ifs <;> norm_num
  normalized := by
    by_cases middle : start.val = 1 <;>
      norm_num [weights, middle, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

noncomputable def signedReward (start finish : State) : ℝ :=
  let magnitude : ℝ := if start.val = 1 then 2 else 1
  if finish.val = 0 then -magnitude else if finish.val = 2 then magnitude else 0

noncomputable def ledgerFlux (_ : Unit) (start finish : State) : ℝ := -signedReward start finish

noncomputable def residual : Unit → State → State → ℝ := ledgerResidual (fun _ => 0) ledgerFlux

theorem residual_is_signed_reward (action : Unit) (start finish : State) :
    residual action start finish = signedReward start finish := by
  simp [residual, ledgerResidual, ledgerFlux]

def project (_ : State) : Unit := ()

def publicLabel (_ : Unit) (_ _ : State) : Unit := ()

noncomputable def coarseCells (_ : Unit) : Finset (Unit × (Unit × ℝ)) := {((), ((), -1)), ((), ((), 1))}

noncomputable def coarseKernel (action : Unit) (_ : Unit) : Distribution (coarseCells action) where
  mass cell := if cell.2.2 = -1 ∨ cell.2.2 = 1 then 1 / 2 else 0
  nonnegative _ _ := by split <;> norm_num
  normalized := by norm_num [coarseCells]

theorem fine_moment_values (action : Unit) (start : State) (degree : ℕ) (bounded : degree ≤ 2) :
    rewardMomentAt (transition action start) (fun finish => (project finish, publicLabel action start finish))
      (residual action start) ((), ()) degree = if degree = 1 then 0 else 1 := by
  have twoNonzero : (2 : State) ≠ 0 := by decide
  interval_cases degree <;> by_cases middle : start.val = 1 <;>
    norm_num [rewardMomentAt, transition, weights, middle, project, publicLabel, residual_is_signed_reward,
      signedReward, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, twoNonzero]

theorem coarse_moment_values (action : Unit) (degree : ℕ) (bounded : degree ≤ 2) :
    rewardMomentAt (coarseKernel action ()) (fun cell => (cell.1, cell.2.1)) (fun cell => cell.2.2)
      ((), ()) degree = if degree = 1 then 0 else 1 := by
  interval_cases degree <;> norm_num [rewardMomentAt, coarseKernel, coarseCells]

theorem conditional_moments_agree (action : Unit) (start : State) (target : Unit × Unit) (degree : ℕ)
    (bounded : degree ≤ 2) :
    rewardMomentAt (transition action start) (fun finish => (project finish, publicLabel action start finish))
        (residual action start) target degree =
      rewardMomentAt (coarseKernel action (project start)) (fun cell => (cell.1, cell.2.1))
        (fun cell => cell.2.2) target degree := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := target
  change _ = rewardMomentAt (coarseKernel action ()) (fun cell => (cell.1, cell.2.1))
    (fun cell => cell.2.2) ((), ()) degree
  rw [fine_moment_values action start degree bounded, coarse_moment_values action degree bounded]

noncomputable def publicPartition : Setoid State := Setoid.ker project

noncomputable local instance : DecidableEq (Quotient publicPartition) := Classical.decEq _

theorem ledger_reward_moments_stable :
    LedgerRewardMomentStable transition publicPartition (fun _ => 0) ledgerFlux (fun _ => ()) := by
  intro action first second _ target degree bounded
  obtain ⟨targetClass, ⟨⟩⟩ := target
  refine Quotient.inductionOn targetClass ?_
  intro representative
  have sameClass (finish : State) : Quotient.mk publicPartition finish = Quotient.mk publicPartition representative :=
    @Quotient.sound _ publicPartition finish representative rfl
  have value (start : State) : rewardMomentAt (transition action start)
      (fun finish => (Quotient.mk publicPartition finish, ())) (ledgerResidual (fun _ => 0) ledgerFlux action start)
      (Quotient.mk publicPartition representative, ()) degree = if degree = 1 then 0 else 1 := by
    simpa [rewardMomentAt, sameClass, project, publicLabel, residual] using
      fine_moment_values action start degree bounded
  exact (value first).trans (value second).symm

theorem bounded_quadratic_replay
    (policy : History → Unit → Distribution (Finset.univ : Finset Unit)) (stop : History → Unit → Bool)
    (constant linear quadratic : Unit → ℝ) (cap : ℕ) (history : History) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition project publicLabel residual policy stop
      (fun outcome => constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2)
      cap history start carried =
    expectedAtJointHiddenRewardStop coarseCells coarseKernel id policy stop
      (fun outcome => constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2)
      cap history () carried :=
  expected_at_joint_hidden_reward_stop_eq_of_moments transition project publicLabel residual coarseCells coarseKernel
    conditional_moments_agree id policy stop constant linear quadratic cap history start carried

noncomputable def fixedAction (_ : History) (_ : Unit) : Distribution (Finset.univ : Finset Unit) :=
  pointDistribution ()

theorem exact_augmented_laws_differ :
    readingProbability (transition () 0) (fun finish => (project finish, publicLabel () 0 finish, residual () 0 finish))
        ((), (), 1) = 1 / 2 ∧
    readingProbability (transition () 1) (fun finish => (project finish, publicLabel () 1 finish, residual () 1 finish))
        ((), (), 1) = 0 := by
  have twoNonzero : (2 : State) ≠ 0 := by decide
  norm_num [readingProbability, Finset.sum_filter, Fin.sum_univ_three, transition, weights, project, publicLabel,
    residual_is_signed_reward, signedReward, Fin.coe_ofNat_eq_mod, twoNonzero]

theorem quartic_stopped_payoff_distinguishes :
    expectedAtObservedRewardStop transition project publicLabel residual fixedAction (fun _ _ => false)
        (fun outcome => outcome.2 ^ 4) 1 [] 0 0 = 1 ∧
    expectedAtObservedRewardStop transition project publicLabel residual fixedAction (fun _ _ => false)
        (fun outcome => outcome.2 ^ 4) 1 [] 1 0 = 4 := by
  norm_num [expectedAtObservedRewardStop, fixedAction, Fintype.sum_unique, Fin.sum_univ_three, transition, weights,
    residual_is_signed_reward, signedReward, Fin.coe_ofNat_eq_mod]

end GCT.Examples.StoppedRewardMomentReplay
