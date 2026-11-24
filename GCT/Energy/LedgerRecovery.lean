import GCT.Energy.BoundedResidual
import GCT.Time.Clock

namespace GCT.Energy

open GCT.Entropy

variable {State : Type u} {Action : Type v} {Readout : Type w} {Label : Type x}

structure RealizedLedgerEdge (enabled : Action → State → State → Prop) where
  action : Action
  start : State
  finish : State
  valid : enabled action start finish

noncomputable def ledgerEdgeReadout {enabled : Action → State → State → Prop}
    (observe : State → Readout) (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (edge : RealizedLedgerEdge enabled) : Action × Readout × Readout × Label :=
  (edge.action, observe edge.start, observe edge.finish, encode (flux edge.action edge.start edge.finish))

theorem ledger_residual_decode_iff
    (enabled : Action → State → State → Prop) (observe : State → Readout)
    (stock : State → ℝ) (flux : Action → State → State → ℝ) (encode : ℝ → Label) :
    (∃! decode : Clock.Reading (ledgerEdgeReadout observe flux encode (enabled := enabled)) → ℝ,
      ∀ edge, decode (Clock.read (ledgerEdgeReadout observe flux encode) edge) =
        ledgerResidual stock flux edge.action edge.start edge.finish) ↔
      ∀ first second : RealizedLedgerEdge enabled,
        ledgerEdgeReadout observe flux encode first = ledgerEdgeReadout observe flux encode second →
          (stock first.finish - stock first.start) - (stock second.finish - stock second.start) =
            flux first.action first.start first.finish - flux second.action second.start second.finish := by
  unfold ExistsUnique
  rw [Clock.decode_iff]
  constructor
  · intro sameResidual first second sameReadout
    have equal := sameResidual first second sameReadout
    unfold ledgerResidual at equal
    linarith
  · intro compensated first second sameReadout
    have equal := compensated first second sameReadout
    unfold ledgerResidual
    linarith

theorem ledger_residual_eq_coarse_iff_hidden_balance
    (observe : State → Readout) (stock : State → ℝ) (coarseStock : Readout → ℝ)
    (flux : Action → State → State → ℝ) (encode : ℝ → Label) (decodeFlux : Label → ℝ)
    (action : Action) (start finish : State) :
    ledgerResidual stock flux action start finish =
      coarseStock (observe finish) - coarseStock (observe start) - decodeFlux (encode (flux action start finish)) ↔
    (stock finish - coarseStock (observe finish)) - (stock start - coarseStock (observe start)) =
      flux action start finish - decodeFlux (encode (flux action start finish)) := by
  unfold ledgerResidual
  constructor <;> intro equal <;> linarith

theorem ledger_residual_eq_coarse_of_recovered_components
    (observe : State → Readout) (stock : State → ℝ) (coarseStock : Readout → ℝ)
    (flux : Action → State → State → ℝ) (encode : ℝ → Label) (decodeFlux : Label → ℝ)
    (action : Action) (start finish : State)
    (before : coarseStock (observe start) = stock start) (after : coarseStock (observe finish) = stock finish)
    (recorded : decodeFlux (encode (flux action start finish)) = flux action start finish) :
    ledgerResidual stock flux action start finish =
      coarseStock (observe finish) - coarseStock (observe start) - decodeFlux (encode (flux action start finish)) := by
  rw [before, after, recorded, ledgerResidual]

noncomputable def totalLedgerResidualDecoder {enabled : Action → State → State → Prop}
    (observe : State → Readout) (flux : Action → State → State → ℝ) (encode : ℝ → Label)
    (decode : Clock.Reading (ledgerEdgeReadout observe flux encode (enabled := enabled)) → ℝ)
    (reading : Action × Readout × Readout × Label) : ℝ := by
  classical
  exact if realized : ∃ edge, ledgerEdgeReadout observe flux encode edge = reading
    then decode ⟨reading, realized⟩ else 0

theorem total_ledger_residual_decoder_on_edge {enabled : Action → State → State → Prop}
    (observe : State → Readout) (stock : State → ℝ) (flux : Action → State → State → ℝ)
    (encode : ℝ → Label)
    (decode : Clock.Reading (ledgerEdgeReadout observe flux encode (enabled := enabled)) → ℝ)
    (correct : ∀ edge, decode (Clock.read (ledgerEdgeReadout observe flux encode) edge) =
      ledgerResidual stock flux edge.action edge.start edge.finish)
    (edge : RealizedLedgerEdge enabled) :
    totalLedgerResidualDecoder observe flux encode decode (ledgerEdgeReadout observe flux encode edge) =
      ledgerResidual stock flux edge.action edge.start edge.finish := by
  rw [totalLedgerResidualDecoder, dif_pos ⟨edge, rfl⟩]
  exact correct edge

variable [Fintype State] [Fintype Action]

theorem expected_squared_ledger_residual_eq_recovered
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (stock : State → ℝ) (flux : Action → State → State → ℝ)
    (encode : ℝ → Label)
    (decode : Clock.Reading (ledgerEdgeReadout observe flux encode
      (enabled := fun action start finish => 0 < (transition action start).mass finish)) → ℝ)
    (correct : ∀ edge, decode (Clock.read (ledgerEdgeReadout observe flux encode) edge) =
      ledgerResidual stock flux edge.action edge.start edge.finish)
    (policy : List (Action × State) → State → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × State) → State → Bool) (cap : Nat) (history : List (Action × State))
    (start : State) (carried : ℝ) :
    expectedSquaredResidualAtBoundedStop transition
      (fun action before after => totalLedgerResidualDecoder observe flux encode decode
        (action, observe before, observe after, encode (flux action before after)))
      policy stop cap history start carried =
    expectedSquaredResidualAtBoundedStop transition (ledgerResidual stock flux)
      policy stop cap history start carried := by
  apply expected_squared_residual_at_bounded_stop_congr_on_support
  intro action before after positive
  exact total_ledger_residual_decoder_on_edge observe stock flux encode decode correct ⟨action, before, after, positive⟩

end GCT.Energy
