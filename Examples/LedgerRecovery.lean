import GCT.Energy.LedgerRecovery
import GCT.Branching.StoppedFluxProjection
import Examples.BoundedStopping

namespace GCT.Examples.LedgerRecovery

open GCT.Energy GCT.Time
open GCT.Examples.ExpectedInvariant (Stock fairTransition)
open scoped BigOperators

private theorem fair_mass (action : Unit) (start finish : Stock) : (fairTransition action start).mass finish =
    if start.val = 1 then
      if finish.val = 0 then 1 / 2 else if finish.val = 2 then 1 - 1 / 2 else 0
    else if finish = start then 1 else 0 := rfl

def enabled (action : Unit) (start finish : Stock) : Prop := 0 < (fairTransition action start).mass finish

def phase (state : Stock) : Bool := decide (state.val ≠ 1)

noncomputable def stock (state : Stock) : ℝ := if state.val = 0 then 0 else if state.val = 1 then 1 else 4

noncomputable def exitFlux (_ : Unit) (start _ : Stock) : ℝ := if start.val = 1 then 1 else 0

noncomputable def coarseStock (afterExit : Bool) : ℝ := if afterExit then 2 else 1

theorem exact_readout_flux_rows_agree : Branching.SameNextReadoutFluxProbabilities fairTransition phase exitFlux := by
  intro action first second same target
  have afterLaw (start : Stock) (afterExit : phase start = true) :
      Branching.readingProbability (fairTransition action start)
        (fun finish => (phase finish, exitFlux action start finish)) target =
        if (true, (0 : ℝ)) = target then 1 else 0 := by
    have outside : start.val ≠ 1 := by simpa [phase] using afterExit
    rw [Branching.readingProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem start (Finset.mem_univ start)]
    · simp [fair_mass, outside, afterExit, exitFlux]
    · intro other _ different
      simp [fair_mass, outside, different]
  by_cases afterExit : phase first = true
  · rw [afterLaw first afterExit, afterLaw second (same.symm.trans afterExit)]
  · have before : phase first = false := by cases tag : phase first <;> simp_all
    have firstCenter : first.val = 1 := by simpa [phase] using before
    have secondCenter : second.val = 1 := by simpa [phase] using same.symm.trans before
    rw [show first = second from Fin.ext (firstCenter.trans secondCenter.symm)]

theorem coarse_ledger_balances_on_support (action : Unit) (start finish : Stock)
    (positive : enabled action start finish) :
    ledgerResidual (coarseStock ∘ phase) exitFlux action start finish = 0 := by
  fin_cases start <;> fin_cases finish <;>
    norm_num [enabled, fair_mass, ledgerResidual, coarseStock, phase, exitFlux, Fin.coe_ofNat_eq_mod] at positive ⊢

theorem fine_ledger_balances_in_expectation (action : Unit) (start : Stock) :
    (∑ finish : Stock, (fairTransition action start).mass finish * stock finish) =
      stock start + ∑ finish : Stock, (fairTransition action start).mass finish * exitFlux action start finish := by
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  have twoValue : (2 : Stock) = ⟨2, by decide⟩ := rfl
  fin_cases start <;> norm_num [fair_mass, Fin.sum_univ_three, stock, exitFlux, Fin.coe_ofNat_eq_mod,
    twoNonzero, ← twoValue]
  decide

theorem fine_bounded_ledger_balances_in_expectation
    (policy : List (Unit × Stock) → Stock → GCT.Entropy.Distribution (Finset.univ : Finset Unit))
    (stop : List (Unit × Stock) → Stock → Bool) (cap : Nat) (history : List (Unit × Stock)) (start : Stock) :
    expectedAtBoundedStop fairTransition stock policy stop cap history start =
      stock start + expectedBoundaryFluxAtBoundedStop fairTransition exitFlux policy stop cap history start :=
  (expected_bounded_stop_balance_iff fairTransition stock exitFlux).mpr
    fine_ledger_balances_in_expectation policy stop cap history start

theorem hidden_exit_residual_has_squared_expectation_four :
    expectedSquaredResidualAtBoundedStop fairTransition (ledgerResidual stock exitFlux)
      BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1 0 = 4 := by
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  norm_num [expectedSquaredResidualAtBoundedStop, BoundedStopping.fixedAction, Fintype.sum_unique,
    Fin.sum_univ_three, fair_mass, ledgerResidual, stock, exitFlux, Fin.coe_ofNat_eq_mod, twoNonzero]

noncomputable def downward : RealizedLedgerEdge enabled :=
  ⟨(), 1, 0, by norm_num [enabled, fair_mass, Fin.coe_ofNat_eq_mod]⟩

noncomputable def upward : RealizedLedgerEdge enabled :=
  ⟨(), 1, 2, by norm_num [enabled, fair_mass, Fin.coe_ofNat_eq_mod]⟩

noncomputable def exactRecord : RealizedLedgerEdge enabled → Unit × Bool × Bool × ℝ :=
  ledgerEdgeReadout phase exitFlux id

theorem exact_flux_public_collision :
    exactRecord downward = ((), false, true, 1) ∧ exactRecord upward = ((), false, true, 1) ∧
    ledgerResidual stock exitFlux downward.action downward.start downward.finish = -2 ∧
    ledgerResidual stock exitFlux upward.action upward.start upward.finish = 2 := by
  norm_num [exactRecord, ledgerEdgeReadout, downward, upward, ledgerResidual, stock, phase, exitFlux,
    Fin.coe_ofNat_eq_mod]

theorem exact_flux_residual_not_decodable :
    ¬ ∃ decode : Clock.Reading exactRecord → ℝ, ∀ edge,
      decode (Clock.read exactRecord edge) = ledgerResidual stock exitFlux edge.action edge.start edge.finish := by
  rintro ⟨decode, correct⟩
  obtain ⟨downRecord, upRecord, downResidual, upResidual⟩ := exact_flux_public_collision
  have publicEqual : Clock.read exactRecord downward = Clock.read exactRecord upward :=
    Subtype.ext (downRecord.trans upRecord.symm)
  have residualEqual := (correct downward).symm.trans ((congrArg decode publicEqual).trans (correct upward))
  rw [downResidual, upResidual] at residualEqual
  norm_num at residualEqual

noncomputable def cancellingFlux (_ : Unit) (start finish : Stock) : ℝ :=
  if start.val = 1 then if finish.val = 0 then -2 else 2 else 0

noncomputable def magnitudeRecord : RealizedLedgerEdge enabled → Unit × Bool × Bool × ℝ :=
  ledgerEdgeReadout phase cancellingFlux abs

theorem cancelling_residual_reads_phase (edge : RealizedLedgerEdge enabled) :
    ledgerResidual stock cancellingFlux edge.action edge.start edge.finish =
      if phase edge.start then 0 else 1 := by
  obtain ⟨action, start, finish, positive⟩ := edge
  fin_cases start <;> fin_cases finish <;>
    norm_num [enabled, fair_mass, ledgerResidual, stock, cancellingFlux, phase, Fin.coe_ofNat_eq_mod] at positive ⊢

theorem cancelling_residual_exactly_decodable :
    ∃! decode : Clock.Reading magnitudeRecord → ℝ, ∀ edge,
      decode (Clock.read magnitudeRecord edge) =
        ledgerResidual stock cancellingFlux edge.action edge.start edge.finish := by
  apply (ledger_residual_decode_iff enabled phase stock cancellingFlux abs).mpr
  intro first second same
  have sameResidual : ledgerResidual stock cancellingFlux first.action first.start first.finish =
      ledgerResidual stock cancellingFlux second.action second.start second.finish := by
    rw [cancelling_residual_reads_phase, cancelling_residual_reads_phase]
    exact congrArg (fun record => if record.2.1 then 0 else (1 : ℝ)) same
  unfold ledgerResidual at sameResidual
  linarith

theorem cancellation_hides_both_components :
    magnitudeRecord downward = magnitudeRecord upward ∧
    stock downward.finish - stock downward.start ≠ stock upward.finish - stock upward.start ∧
    cancellingFlux downward.action downward.start downward.finish ≠
      cancellingFlux upward.action upward.start upward.finish ∧
    ledgerResidual stock cancellingFlux downward.action downward.start downward.finish = 1 ∧
    ledgerResidual stock cancellingFlux upward.action upward.start upward.finish = 1 := by
  norm_num [magnitudeRecord, ledgerEdgeReadout, downward, upward, ledgerResidual, stock, phase, cancellingFlux,
    Fin.coe_ofNat_eq_mod]

theorem recovered_cancellation_square_at_one :
    ∃ decode : Clock.Reading magnitudeRecord → ℝ,
      expectedSquaredResidualAtBoundedStop fairTransition
        (fun action before after => totalLedgerResidualDecoder phase cancellingFlux abs decode
          (action, phase before, phase after, abs (cancellingFlux action before after)))
        BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1 0 = 1 := by
  obtain ⟨decode, correct, _⟩ := cancelling_residual_exactly_decodable
  refine ⟨decode, ?_⟩
  calc
    _ = expectedSquaredResidualAtBoundedStop fairTransition (ledgerResidual stock cancellingFlux)
          BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1 0 :=
      expected_squared_ledger_residual_eq_recovered fairTransition phase stock cancellingFlux abs decode correct
        BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1 0
    _ = 1 := by
      have twoNonzero : (2 : Stock) ≠ 0 := by decide
      norm_num [expectedSquaredResidualAtBoundedStop, BoundedStopping.fixedAction, Fintype.sum_unique,
        Fin.sum_univ_three, fair_mass, ledgerResidual, stock, cancellingFlux, Fin.coe_ofNat_eq_mod, twoNonzero]

end GCT.Examples.LedgerRecovery
