import GCT.Energy.HiddenLedgerReplay
import Examples.StoppedLedgerReplay

namespace GCT.Examples.HiddenRewardReplay

open GCT.Branching GCT.Energy GCT.Entropy
open GCT.Examples.ExpectedInvariant (Stock fairTransition)
open GCT.Examples.LedgerRecovery (exitFlux phase stock)
open GCT.Examples.StoppedLedgerReplay (History fixedAction squareReward)
open scoped BigOperators

noncomputable local instance : DecidableEq ℝ := Classical.decEq _

noncomputable def phasePartition : Setoid Stock := Setoid.ker phase

noncomputable local instance : DecidableEq (Quotient phasePartition) := Classical.decEq _

noncomputable def displayPhase : Quotient phasePartition → Bool := Quotient.lift phase (fun _ _ same => same)

noncomputable def beforeExit : Quotient phasePartition := Quotient.mk phasePartition 1

noncomputable def afterExit : Quotient phasePartition := Quotient.mk phasePartition 0

private theorem fair_mass (action : Unit) (start finish : Stock) : (fairTransition action start).mass finish =
    if start.val = 1 then
      if finish.val = 0 then 1 / 2 else if finish.val = 2 then 1 - 1 / 2 else 0
    else if finish = start then 1 else 0 := rfl

private theorem both_endpoints_same_phase : Quotient.mk phasePartition (2 : Stock) = afterExit :=
  @Quotient.sound _ phasePartition 2 0 rfl

theorem phase_augmented_atom_mass (action : Unit) (start : Stock) (cell : Quotient phasePartition × (ℝ × ℝ)) :
    readingProbability (fairTransition action start)
      (fun finish => (Quotient.mk phasePartition finish, ledgerRewardLabel stock exitFlux id action start finish)) cell =
      if phase start then (if (afterExit, ((0 : ℝ), (0 : ℝ))) = cell then 1 else 0)
      else (if (afterExit, ((1 : ℝ), (-2 : ℝ))) = cell then 1 / 2 else 0) +
        (if (afterExit, ((1 : ℝ), (2 : ℝ))) = cell then 1 / 2 else 0) := by
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  have zeroNeTwo : (0 : Stock) ≠ 2 := Ne.symm twoNonzero
  have oneNeTwo : (1 : Stock) ≠ 2 := by decide
  have twoValue : (2 : Stock) = ⟨2, by decide⟩ := rfl
  simp only [readingProbability, Finset.sum_filter, Fin.sum_univ_three, ledgerRewardLabel, id_eq]
  fin_cases start <;>
    norm_num [fair_mass, phase, ledgerResidual, stock, exitFlux, Fin.coe_ofNat_eq_mod,
      twoNonzero, zeroNeTwo, oneNeTwo, ← twoValue, both_endpoints_same_phase, afterExit]

theorem phase_augmented_rows_stable :
    FluxProbabilityStable fairTransition (ledgerRewardLabel stock exitFlux id) phasePartition := by
  apply (flux_probability_stable_iff_joint_readout fairTransition
    (ledgerRewardLabel stock exitFlux id) phasePartition).mpr
  intro action first second same target
  have phases : phase first = phase second := Quotient.exact same
  rw [phase_augmented_atom_mass, phase_augmented_atom_mass, phases]

noncomputable def sampledLedgerCells := quotientFluxCells phasePartition (ledgerRewardLabel stock exitFlux id)

noncomputable def sampledLedgerKernel := quotientFluxKernel fairTransition (ledgerRewardLabel stock exitFlux id)
  phasePartition phase_augmented_rows_stable

theorem sampled_exit_has_two_hidden_rewards :
    (sampledLedgerKernel () beforeExit).mass (afterExit, (1, -2)) = 1 / 2 ∧
      (sampledLedgerKernel () beforeExit).mass (afterExit, (1, 2)) = 1 / 2 := by
  unfold sampledLedgerKernel beforeExit
  constructor <;> rw [quotient_flux_kernel_on_representative, phase_augmented_atom_mass] <;>
    norm_num [phase, Fin.coe_ofNat_eq_mod]

theorem sampled_exit_has_single_public_label :
    readingProbability (sampledLedgerKernel () beforeExit) (fun cell => (cell.1, cell.2.1)) (afterExit, 1) = 1 := by
  unfold sampledLedgerKernel beforeExit
  rw [quotient_ledger_reward_public_probability, readingProbability, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [fair_mass, exitFlux, both_endpoints_same_phase, afterExit, Fin.coe_ofNat_eq_mod]

noncomputable def stopOnPublicOne (history : History) (_ : Bool) : Bool :=
  history.any fun entry => decide (entry.2.2 = 1)

theorem public_label_triggers_stop :
    stopOnPublicOne [] false = false ∧ stopOnPublicOne [((), (true, 1))] true = true ∧
      stopOnPublicOne [((), (true, -2))] true = false ∧ stopOnPublicOne [((), (true, 2))] true = false := by
  norm_num [stopOnPublicOne]

theorem sampled_ledger_replays (payoff : Bool × ℝ → ℝ) (carried : ℝ) :
    expectedAtObservedRewardStop fairTransition phase exitFlux (ledgerResidual stock exitFlux)
      fixedAction stopOnPublicOne payoff 2 [] 1 carried =
    expectedAtJointHiddenRewardStop sampledLedgerCells sampledLedgerKernel displayPhase
      fixedAction stopOnPublicOne payoff 2 [] beforeExit carried :=
  expected_at_quotient_hidden_ledger_stop_eq fairTransition phasePartition stock exitFlux id
    phase_augmented_rows_stable displayPhase fixedAction stopOnPublicOne payoff 2 [] 1 carried

theorem sampled_mean_keeps_carry (carried : ℝ) :
    expectedAtJointHiddenRewardStop sampledLedgerCells sampledLedgerKernel displayPhase fixedAction stopOnPublicOne
      Prod.snd 2 [] beforeExit carried = carried := by
  rw [← sampled_ledger_replays]
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  norm_num [expectedAtObservedRewardStop, fixedAction, stopOnPublicOne, Fintype.sum_unique, Fin.sum_univ_three,
    fair_mass, phase, ledgerResidual, stock, exitFlux, Fin.coe_ofNat_eq_mod, twoNonzero]
  ring

theorem sampled_square_adds_four (carried : ℝ) :
    expectedAtJointHiddenRewardStop sampledLedgerCells sampledLedgerKernel displayPhase fixedAction stopOnPublicOne
      squareReward 2 [] beforeExit carried = carried ^ 2 + 4 := by
  rw [← sampled_ledger_replays]
  have twoNonzero : (2 : Stock) ≠ 0 := by decide
  norm_num [expectedAtObservedRewardStop, fixedAction, stopOnPublicOne, squareReward, Fintype.sum_unique,
    Fin.sum_univ_three, fair_mass, phase, ledgerResidual, stock, exitFlux, Fin.coe_ofNat_eq_mod, twoNonzero]
  ring

theorem sampled_zero_start_moments :
    expectedAtJointHiddenRewardStop sampledLedgerCells sampledLedgerKernel displayPhase fixedAction stopOnPublicOne
      Prod.snd 2 [] beforeExit 0 = 0 ∧
    expectedAtJointHiddenRewardStop sampledLedgerCells sampledLedgerKernel displayPhase fixedAction stopOnPublicOne
      squareReward 2 [] beforeExit 0 = 4 :=
  ⟨sampled_mean_keeps_carry 0, by simpa using sampled_square_adds_four 0⟩

end GCT.Examples.HiddenRewardReplay
