import GCT.Energy.StoppedLedgerReplay
import Examples.LedgerRecovery

namespace GCT.Examples.StoppedLedgerReplay

open GCT.Branching GCT.Causality GCT.Energy GCT.Entropy GCT.Time
open GCT.Examples.ExpectedInvariant (Stock fairTransition)
open GCT.Examples.LedgerRecovery (cancellingFlux coarseStock enabled exitFlux phase stock)
open scoped BigOperators

noncomputable local instance : DecidableEq ℝ := Classical.decEq _

private theorem fair_mass (action : Unit) (start finish : Stock) : (fairTransition action start).mass finish =
    if start.val = 1 then
      if finish.val = 0 then 1 / 2 else if finish.val = 2 then 1 - 1 / 2 else 0
    else if finish = start then 1 else 0 := rfl

noncomputable def runningFlux (action : Unit) (start finish : Stock) : ℝ :=
  if phase start then -1 else cancellingFlux action start finish

theorem logged_flux_by_phase (action : Unit) (start finish : Stock) :
    abs (runningFlux action start finish) = if phase start then 1 else 2 := by
  by_cases middle : start.val = 1
  · by_cases down : finish.val = 0 <;> norm_num [runningFlux, phase, cancellingFlux, middle, down]
  · norm_num [runningFlux, phase, middle]

noncomputable def phaseCells (_ : Unit) : Finset (Bool × ℝ) :=
  {(true, 1), (true, 2), (false, 1), (false, 2)}

noncomputable def phaseOutcome (before : Bool) : Bool × ℝ := (true, if before then 1 else 2)

private theorem phase_outcome_listed (action : Unit) (before : Bool) : phaseOutcome before ∈ phaseCells action := by
  cases before <;> simp [phaseCells, phaseOutcome]

noncomputable def phaseKernel (action : Unit) (before : Bool) : Distribution (phaseCells action) where
  mass cell := if phaseOutcome before = cell then 1 else 0
  nonnegative _ _ := by split <;> norm_num
  normalized := by
    rw [Finset.sum_eq_single_of_mem (phaseOutcome before) (phase_outcome_listed action before)]
    · simp
    · intro other _ different
      simp [Ne.symm different]

theorem every_logged_cell_listed (action : Unit) (start finish : Stock) :
    (phase finish, abs (runningFlux action start finish)) ∈ phaseCells action := by
  rw [logged_flux_by_phase]
  cases phase start <;> cases phase finish <;> simp [phaseCells]

theorem phase_kernel_exact (action : Unit) (start : Stock) (cell : Bool × ℝ) :
    (phaseKernel action (phase start)).mass cell =
      readingProbability (fairTransition action start)
        (fun finish => (phase finish, abs (runningFlux action start finish))) cell := by
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  have zeroNeTwo : (0 : Stock) ≠ 2 := Ne.symm twoNonzero
  have oneNeTwo : (1 : Stock) ≠ 2 := by decide
  have twoValue : (2 : Stock) = ⟨2, by decide⟩ := rfl
  simp only [phaseKernel, phaseOutcome, readingProbability, Finset.sum_filter, Fin.sum_univ_three, logged_flux_by_phase]
  fin_cases start <;>
    norm_num [fair_mass, phase, Fin.coe_ofNat_eq_mod, twoNonzero, zeroNeTwo, oneNeTwo, ← twoValue]
  all_goals first | decide | split <;> norm_num

noncomputable def runningDecoder : Clock.Reading (ledgerEdgeReadout phase runningFlux abs (enabled := enabled)) → ℝ :=
  fun _ => 1

theorem running_residual_on_support (action : Unit) (start finish : Stock) (positive : enabled action start finish) :
    ledgerResidual stock runningFlux action start finish = 1 := by
  fin_cases start <;> fin_cases finish <;>
    norm_num [enabled, fair_mass, phase, runningFlux, cancellingFlux, ledgerResidual, stock,
      Fin.coe_ofNat_eq_mod] at positive ⊢

theorem running_decoder_correct (edge : RealizedLedgerEdge enabled) :
    runningDecoder (Clock.read (ledgerEdgeReadout phase runningFlux abs) edge) =
      ledgerResidual stock runningFlux edge.action edge.start edge.finish :=
  (running_residual_on_support edge.action edge.start edge.finish edge.valid).symm

abbrev History := List (Unit × (Bool × ℝ))

noncomputable def fixedAction (_ : History) (_ : Bool) : Distribution (Finset.univ : Finset Unit) :=
  pointDistribution ()

noncomputable def stopOnLoggedTwo (history : History) (_ : Bool) : Bool :=
  history.any fun entry => decide (entry.2.2 = 2)

noncomputable def decodedReward (action : Unit) (before after : Bool) (label : ℝ) : ℝ :=
  totalLedgerResidualDecoder phase runningFlux abs runningDecoder (action, before, after, label)

noncomputable def squareReward (outcome : Bool × ℝ) : ℝ := outcome.2 ^ 2

theorem phase_ledger_replays (stop : History → Bool → Bool) :
    expectedAtObservedRewardStop fairTransition phase (fun action start finish => abs (runningFlux action start finish))
      (ledgerResidual stock runningFlux) fixedAction stop squareReward 2 [] 1 0 =
    expectedAtJointRewardStop phaseCells phaseKernel id decodedReward fixedAction stop squareReward 2 [] false 0 :=
  expected_at_decoded_ledger_stop_eq fairTransition phase stock runningFlux abs phaseCells phaseKernel
    every_logged_cell_listed (fun action start cell _ => phase_kernel_exact action start cell)
    runningDecoder running_decoder_correct id fixedAction stop squareReward 2 [] 1 0

theorem stopping_on_logged_two_squares_one :
    expectedAtJointRewardStop phaseCells phaseKernel id decodedReward fixedAction stopOnLoggedTwo squareReward
      2 [] false 0 = 1 := by
  rw [← phase_ledger_replays]
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  norm_num [expectedAtObservedRewardStop, fixedAction, stopOnLoggedTwo, squareReward, Fintype.sum_unique,
    Fin.sum_univ_three, fair_mass, phase, logged_flux_by_phase, ledgerResidual, stock, runningFlux,
    cancellingFlux, Fin.coe_ofNat_eq_mod, twoNonzero]

theorem continuing_to_cap_squares_four :
    expectedAtJointRewardStop phaseCells phaseKernel id decodedReward fixedAction (fun _ _ => false) squareReward
      2 [] false 0 = 4 := by
  rw [← phase_ledger_replays]
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  norm_num [expectedAtObservedRewardStop, fixedAction, squareReward, Fintype.sum_unique,
    Fin.sum_univ_three, fair_mass, phase, logged_flux_by_phase, ledgerResidual, stock, runningFlux,
    cancellingFlux, Fin.coe_ofNat_eq_mod, twoNonzero]

theorem naive_coarse_square_zero_and_hidden_square_four :
    expectedSquaredResidualAtBoundedStop fairTransition (ledgerResidual (coarseStock ∘ phase) exitFlux)
      BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1 0 = 0 ∧
    expectedSquaredResidualAtBoundedStop fairTransition (ledgerResidual stock exitFlux)
      BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1 0 = 4 :=
  ⟨(expected_squared_residual_at_bounded_stop_zero_iff fairTransition
      (ledgerResidual (coarseStock ∘ phase) exitFlux)).mpr LedgerRecovery.coarse_ledger_balances_on_support
      BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1,
    LedgerRecovery.hidden_exit_residual_has_squared_expectation_four⟩

theorem no_single_exit_reward_matches_both_moments (reward : ℝ) :
    ¬ ((∑ finish : Stock, (fairTransition () 1).mass finish * ledgerResidual stock exitFlux () 1 finish) = reward ∧
      expectedSquaredResidualAtBoundedStop fairTransition (ledgerResidual stock exitFlux)
        BoundedStopping.fixedAction (fun _ _ => false) 1 [] 1 0 = reward ^ 2) := by
  rintro ⟨mean, square⟩
  have meanZero := (zero_mean_ledger_residual_iff fairTransition stock exitFlux () 1).mpr
    (LedgerRecovery.fine_ledger_balances_in_expectation () 1)
  have rewardZero := mean.symm.trans meanZero
  rw [rewardZero, LedgerRecovery.hidden_exit_residual_has_squared_expectation_four] at square
  norm_num at square

end GCT.Examples.StoppedLedgerReplay
