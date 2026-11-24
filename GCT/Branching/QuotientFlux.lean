import GCT.Branching.FluxProbabilityRefinement

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Readout : Type w} {Flux : Type x}
variable [Fintype State] [DecidableEq Flux]

/-- A finite carrier containing the joint outcomes of every source row of this action. -/
noncomputable def quotientFluxCells (partition : Setoid State) [DecidableEq (Quotient partition)]
    (flux : Action → State → State → Flux) (action : Action) : Finset (Quotient partition × Flux) :=
  Finset.univ.biUnion fun start =>
    Finset.univ.image fun finish => (Quotient.mk partition finish, flux action start finish)

theorem mem_quotient_flux_cells (partition : Setoid State) [DecidableEq (Quotient partition)]
    (flux : Action → State → State → Flux) (action : Action) (start finish : State) :
    (Quotient.mk partition finish, flux action start finish) ∈ quotientFluxCells partition flux action :=
  Finset.mem_biUnion.mpr ⟨start, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ finish)⟩

private theorem distribution_eq_of_mass {cells : Finset Cell} {first second : Distribution cells}
    (same : first.mass = second.mass) : first = second := by
  cases first
  cases second
  cases same
  rfl

private noncomputable def sourceJointFluxRow
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)]
    (action : Action) (start : State) : Distribution (quotientFluxCells partition flux action) where
  mass := readingProbability (transition action start)
    (fun finish => (Quotient.mk partition finish, flux action start finish))
  nonnegative _ _ :=
    Finset.sum_nonneg fun finish _ => (transition action start).nonnegative finish (Finset.mem_univ finish)
  normalized := by
    have grouped := sum_weighted_by_reading (transition action start)
      (fun finish => (Quotient.mk partition finish, flux action start finish))
      (fun _ => 1) (quotientFluxCells partition flux action)
      (fun finish _ => mem_quotient_flux_cells partition flux action start finish)
    simp only [mul_one, (transition action start).normalized] at grouped
    exact grouped.symm

noncomputable def quotientFluxKernel
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stable : FluxProbabilityStable transition flux partition)
    (action : Action) (start : Quotient partition) : Distribution (quotientFluxCells partition flux action) :=
  Quotient.lift (sourceJointFluxRow transition flux partition action)
    (fun first second same => distribution_eq_of_mass (funext fun target =>
      (flux_probability_stable_iff_joint_readout transition flux partition).mp stable
        action first second (Quotient.sound same) target)) start

theorem quotient_flux_kernel_on_representative
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stable : FluxProbabilityStable transition flux partition)
    (action : Action) (start : State) (target : Quotient partition × Flux) :
    (quotientFluxKernel transition flux partition stable action (Quotient.mk partition start)).mass target =
      readingProbability (transition action start)
        (fun finish => (Quotient.mk partition finish, flux action start finish)) target :=
  rfl

theorem quotient_flux_kernel_mass_eq_zero_of_not_mem
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stable : FluxProbabilityStable transition flux partition)
    (action : Action) (start : Quotient partition) (target : Quotient partition × Flux)
    (outside : target ∉ quotientFluxCells partition flux action) :
    (quotientFluxKernel transition flux partition stable action start).mass target = 0 := by
  induction start using Quotient.inductionOn with
  | _ source =>
    rw [quotient_flux_kernel_on_representative, readingProbability]
    apply Finset.sum_eq_zero
    intro finish included
    have reads := (Finset.mem_filter.mp included).2
    exact (outside (reads ▸ mem_quotient_flux_cells partition flux action source finish)).elim

theorem flux_probability_stable_iff_exists_unique_quotient_flux_kernel
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)] :
    FluxProbabilityStable transition flux partition ↔
      ∃! kernel : (action : Action) → Quotient partition → Distribution (quotientFluxCells partition flux action),
        ∀ action start target, (kernel action (Quotient.mk partition start)).mass target =
          readingProbability (transition action start) (fun finish => (Quotient.mk partition finish, flux action start finish))
            target := by
  constructor
  · intro stable
    refine ⟨quotientFluxKernel transition flux partition stable,
      quotient_flux_kernel_on_representative transition flux partition stable, ?_⟩
    intro other agrees
    funext action start
    induction start using Quotient.inductionOn with
    | _ source =>
      apply distribution_eq_of_mass
      funext target
      exact (agrees action source target).trans
        (quotient_flux_kernel_on_representative transition flux partition stable action source target).symm
  · rintro ⟨kernel, agrees, _⟩
    apply (flux_probability_stable_iff_joint_readout transition flux partition).mpr
    intro action first second same target
    rw [← agrees action first target, ← agrees action second target, same]

section Stopping

variable [Fintype Action] [AddZeroClass Flux]

/-- Run a public bounded stopping rule using a joint successor and edge-label kernel. -/
noncomputable def expectedAtJointFluxStop {ModelState : Type*}
    (cells : Action → Finset (ModelState × Flux))
    (kernel : (action : Action) → ModelState → Distribution (cells action))
    (read : ModelState → Readout)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (payoff : Readout × Flux → ℝ) :
    Nat → List (Action × (Readout × Flux)) → ModelState → Flux → ℝ
  | 0, _, start, carried => payoff (read start, carried)
  | cap + 1, history, start, carried =>
    if stop history (read start) then payoff (read start, carried)
    else
      ∑ action, (policy history (read start)).mass action *
        (∑ cell ∈ cells action, (kernel action start).mass cell *
          expectedAtJointFluxStop cells kernel read policy stop payoff cap
            (history ++ [(action, (read cell.1, cell.2))]) cell.1 (carried + cell.2))

theorem expected_at_quotient_flux_stop_eq
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stable : FluxProbabilityStable transition flux partition) (read : Quotient partition → Readout)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (payoff : Readout × Flux → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Flux))) (start : State) (carried : Flux) :
    expectedAtJointFluxStop (quotientFluxCells partition flux) (quotientFluxKernel transition flux partition stable)
      read policy stop payoff cap history (Quotient.mk partition start) carried =
    expectedAtObservedFluxStop transition (fun state => read (Quotient.mk partition state)) flux
      policy stop payoff cap history start carried := by
  induction cap generalizing history start carried with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop history (read (Quotient.mk partition start)) = true
    · simp only [expectedAtJointFluxStop, expectedAtObservedFluxStop, stopped, if_true]
    · simp only [expectedAtJointFluxStop, expectedAtObservedFluxStop, stopped, if_false, ← ih,
        quotient_flux_kernel_on_representative]
      apply Finset.sum_congr rfl
      intro action _
      congr 1
      exact (sum_weighted_by_reading (transition action start)
        (fun finish => (Quotient.mk partition finish, flux action start finish)) _
        (quotientFluxCells partition flux action)
        (fun finish _ => mem_quotient_flux_cells partition flux action start finish)).symm

noncomputable def stoppedJointFluxProbability {ModelState : Type*} [DecidableEq Readout]
    (cells : Action → Finset (ModelState × Flux))
    (kernel : (action : Action) → ModelState → Distribution (cells action))
    (read : ModelState → Readout)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (cap : Nat)
    (history : List (Action × (Readout × Flux))) (start : ModelState) (carried : Flux) (target : Readout × Flux) : ℝ :=
  expectedAtJointFluxStop cells kernel read policy stop
    (fun outcome => if outcome = target then 1 else 0) cap history start carried

theorem stopped_quotient_flux_probability_eq [DecidableEq Readout]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)]
    (stable : FluxProbabilityStable transition flux partition) (read : Quotient partition → Readout)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (cap : Nat)
    (history : List (Action × (Readout × Flux))) (start : State) (carried : Flux) (target : Readout × Flux) :
    stoppedJointFluxProbability (quotientFluxCells partition flux) (quotientFluxKernel transition flux partition stable)
      read policy stop cap history (Quotient.mk partition start) carried target =
    stoppedReadoutFluxProbability transition (fun state => read (Quotient.mk partition state)) flux
      policy stop cap history start carried target :=
  expected_at_quotient_flux_stop_eq transition flux partition stable read policy stop _ cap history start carried

theorem flux_probability_stable_iff_exists_stopped_quotient_replay
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (partition : Setoid State) [DecidableEq (Quotient partition)] :
    FluxProbabilityStable transition flux partition ↔
      ∃ kernel : (action : Action) → Quotient partition → Distribution (quotientFluxCells partition flux action),
        ∀ policy stop cap history start target,
          stoppedJointFluxProbability (quotientFluxCells partition flux) kernel id
            policy stop cap history (Quotient.mk partition start) 0 target =
          stoppedReadoutFluxProbability transition (Quotient.mk partition) flux policy stop cap history start 0 target := by
  constructor
  · intro stable
    exact ⟨quotientFluxKernel transition flux partition stable, fun policy stop cap history start target =>
      stopped_quotient_flux_probability_eq transition flux partition stable id policy stop cap history start 0 target⟩
  · rintro ⟨kernel, agrees⟩
    apply (flux_probability_stable_iff_stopped_probabilities transition flux partition).mpr
    intro policy stop cap history first second same target
    rw [← agrees policy stop cap history first target, ← agrees policy stop cap history second target, Quotient.sound same]

end Stopping

end GCT.Branching
