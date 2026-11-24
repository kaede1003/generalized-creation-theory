import GCT.Branching.StoppedRewardMoments
import GCT.Energy.HiddenLedgerReplay

namespace GCT.Energy

open GCT.Branching GCT.Entropy

variable {State : Type u} {Action : Type v} {Label : Type w} {Readout : Type x} [Fintype State] [DecidableEq Label]

/-- Equality of the probability-weighted ledger moments in each successor and label cell. -/
def LedgerRewardMomentStable
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label) : Prop :=
  ∀ action first second, partition first second →
    ∀ (target : Quotient partition × Label) (k : ℕ), k ≤ 2 →
      rewardMomentAt (transition action first) (fun finish => (Quotient.mk partition finish, encode (flux action first finish)))
        (ledgerResidual stock flux action first) target k =
      rewardMomentAt (transition action second) (fun finish => (Quotient.mk partition finish, encode (flux action second finish)))
        (ledgerResidual stock flux action second) target k

variable [DecidableEq ℝ]

/-- Sample the joint row of a representative of the current quotient state. -/
noncomputable def representativeLedgerRewardKernel
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (action : Action) (start : Quotient partition) :
    Distribution (quotientFluxCells partition (ledgerRewardLabel stock flux encode) action) :=
  pushforwardDistribution (transition action start.out)
    (fun finish => (Quotient.mk partition finish, ledgerRewardLabel stock flux encode action start.out finish))
    (quotientFluxCells partition (ledgerRewardLabel stock flux encode) action)
    (fun finish _ => mem_quotient_flux_cells partition (ledgerRewardLabel stock flux encode) action start.out finish)

theorem expected_at_quotient_ledger_stop_eq_of_moments [Fintype Action]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (stable : LedgerRewardMomentStable transition partition stock flux encode)
    (read : Quotient partition → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool)
    (constant linear quadratic : Readout → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition (read ∘ Quotient.mk partition)
      (fun action before after => encode (flux action before after)) (ledgerResidual stock flux)
      policy stop (fun outcome => constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2)
      cap history start carried =
    expectedAtJointHiddenRewardStop
      (quotientFluxCells partition (ledgerRewardLabel stock flux encode))
      (representativeLedgerRewardKernel transition partition stock flux encode)
      read policy stop
      (fun outcome => constant outcome.1 + linear outcome.1 * outcome.2 + quadratic outcome.1 * outcome.2 ^ 2)
      cap history (Quotient.mk partition start) carried := by
  apply expected_at_joint_hidden_reward_stop_eq_of_moments
  intro action before target k degree
  rw [representativeLedgerRewardKernel, reward_moment_at_pushforward]
  exact stable action before (Quotient.mk partition before).out
    (partition.symm' (Quotient.mk_out before)) target k degree

end GCT.Energy
