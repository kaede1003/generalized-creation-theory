import GCT.Branching.HiddenReward
import GCT.Branching.QuotientFlux
import GCT.Energy.BoundedResidual

namespace GCT.Energy

open GCT.Branching GCT.Entropy

variable {State : Type u} {Action : Type v} {Label : Type w} {Readout : Type x}

/-- The public flux label together with the private increment to the ledger. -/
noncomputable def ledgerRewardLabel (stock : State → ℝ) (flux : Action → State → State → ℝ)
    (encode : ℝ → Label) (action : Action) (start finish : State) : Label × ℝ :=
  (encode (flux action start finish), ledgerResidual stock flux action start finish)

variable [Fintype State] [DecidableEq Label] [DecidableEq ℝ]

theorem joint_ledger_reward_stable_iff_exists_unique_kernel
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label) :
    FluxProbabilityStable transition (ledgerRewardLabel stock flux encode) partition ↔
      ∃! kernel : (action : Action) → Quotient partition →
          Distribution (quotientFluxCells partition (ledgerRewardLabel stock flux encode) action),
        ∀ action start cell, (kernel action (Quotient.mk partition start)).mass cell =
          readingProbability (transition action start)
            (fun finish => (Quotient.mk partition finish, ledgerRewardLabel stock flux encode action start finish)) cell :=
  flux_probability_stable_iff_exists_unique_quotient_flux_kernel transition
    (ledgerRewardLabel stock flux encode) partition

theorem quotient_ledger_reward_public_probability
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (stable : FluxProbabilityStable transition (ledgerRewardLabel stock flux encode) partition)
    (action : Action) (start : State) (target : Quotient partition × Label) :
    readingProbability
      (quotientFluxKernel transition (ledgerRewardLabel stock flux encode) partition stable action (Quotient.mk partition start))
      (fun cell => (cell.1, cell.2.1)) target =
    readingProbability (transition action start)
      (fun finish => (Quotient.mk partition finish, encode (flux action start finish))) target :=
  reading_probability_pushforward (transition action start)
    (fun finish => (Quotient.mk partition finish, ledgerRewardLabel stock flux encode action start finish))
    (quotientFluxCells partition (ledgerRewardLabel stock flux encode) action)
    (fun finish _ => mem_quotient_flux_cells partition (ledgerRewardLabel stock flux encode) action start finish)
    (fun cell => (cell.1, cell.2.1)) target

theorem expected_at_quotient_hidden_ledger_stop_eq [Fintype Action]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (stable : FluxProbabilityStable transition (ledgerRewardLabel stock flux encode) partition)
    (read : Quotient partition → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition (read ∘ Quotient.mk partition)
      (fun action before after => encode (flux action before after)) (ledgerResidual stock flux)
      policy stop payoff cap history start carried =
    expectedAtJointHiddenRewardStop
      (quotientFluxCells partition (ledgerRewardLabel stock flux encode))
      (quotientFluxKernel transition (ledgerRewardLabel stock flux encode) partition stable)
      read policy stop payoff cap history (Quotient.mk partition start) carried := by
  apply expected_at_joint_hidden_reward_stop_eq_of_projection
  · exact mem_quotient_flux_cells partition (ledgerRewardLabel stock flux encode)
  · intro action before cell _
    exact quotient_flux_kernel_on_representative transition (ledgerRewardLabel stock flux encode)
      partition stable action before cell

end GCT.Energy
