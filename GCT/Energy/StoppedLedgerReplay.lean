import GCT.Branching.StoppedReward
import GCT.Branching.QuotientFlux
import GCT.Energy.LedgerRecovery

namespace GCT.Energy

open GCT.Branching GCT.Entropy

variable {State : Type u} {CoarseState : Type v} {Action : Type w} {Label : Type x} {Readout : Type y}
variable [Fintype State] [Fintype Action]

theorem expected_at_decoded_ledger_stop_eq [DecidableEq (CoarseState × Label)]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (project : State → CoarseState) (stock : State → ℝ)
    (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (cells : Action → Finset (CoarseState × Label))
    (coarseKernel : (action : Action) → CoarseState → Distribution (cells action))
    (covers : ∀ action start finish, (project finish, encode (flux action start finish)) ∈ cells action)
    (rows : ∀ action start cell, cell ∈ cells action →
      (coarseKernel action (project start)).mass cell =
        readingProbability (transition action start) (fun finish => (project finish, encode (flux action start finish))) cell)
    (decode : Clock.Reading (ledgerEdgeReadout project flux encode
      (enabled := fun action start finish => 0 < (transition action start).mass finish)) → ℝ)
    (correct : ∀ edge, decode (Clock.read (ledgerEdgeReadout project flux encode) edge) =
      ledgerResidual stock flux edge.action edge.start edge.finish)
    (read : CoarseState → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition (read ∘ project) (fun action before after => encode (flux action before after))
      (ledgerResidual stock flux) policy stop payoff cap history start carried =
    expectedAtJointRewardStop cells coarseKernel read
      (fun action before after label => totalLedgerResidualDecoder project flux encode decode (action, before, after, label))
      policy stop payoff cap history (project start) carried := by
  apply expected_at_joint_reward_stop_eq_of_projection transition project
    (fun action before after => encode (flux action before after)) cells coarseKernel covers rows
  intro action before after positive
  exact (total_ledger_residual_decoder_on_edge project stock flux encode decode correct
    ⟨action, before, after, positive⟩).symm

theorem expected_at_quotient_decoded_ledger_stop_eq [DecidableEq Label]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (stable : FluxProbabilityStable transition (fun action before after => encode (flux action before after)) partition)
    (decode : Clock.Reading (ledgerEdgeReadout (Quotient.mk partition) flux encode
      (enabled := fun action start finish => 0 < (transition action start).mass finish)) → ℝ)
    (correct : ∀ edge, decode (Clock.read (ledgerEdgeReadout (Quotient.mk partition) flux encode) edge) =
      ledgerResidual stock flux edge.action edge.start edge.finish)
    (read : Quotient partition → Readout)
    (policy : List (Action × (Readout × Label)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Label)) → Readout → Bool) (payoff : Readout × ℝ → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Label))) (start : State) (carried : ℝ) :
    expectedAtObservedRewardStop transition (read ∘ Quotient.mk partition)
      (fun action before after => encode (flux action before after)) (ledgerResidual stock flux)
      policy stop payoff cap history start carried =
    expectedAtJointRewardStop
      (quotientFluxCells partition (fun action before after => encode (flux action before after)))
      (quotientFluxKernel transition (fun action before after => encode (flux action before after)) partition stable)
      read (fun action before after label =>
        totalLedgerResidualDecoder (Quotient.mk partition) flux encode decode (action, before, after, label))
      policy stop payoff cap history (Quotient.mk partition start) carried := by
  apply expected_at_decoded_ledger_stop_eq transition (Quotient.mk partition) stock flux encode
  · exact mem_quotient_flux_cells partition (fun action before after => encode (flux action before after))
  · intro action before cell _
    exact quotient_flux_kernel_on_representative transition
      (fun action before after => encode (flux action before after)) partition stable action before cell
  · exact correct

end GCT.Energy
