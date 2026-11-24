import GCT.Branching.QuotientFlux
import Examples.StoppedFluxProjection

namespace GCT.Examples.QuotientFlux

open GCT.Branching GCT.Causality GCT.Entropy
open scoped BigOperators

abbrev State := Bool × Bool
abbrev History := List (Unit × (Bool × ℤ))

def observe : State → Bool := Prod.fst

noncomputable def partition : Setoid State := Setoid.ker observe

noncomputable def read : Quotient partition → Bool := Quotient.lift observe (fun _ _ same => same)

private theorem read_eq_iff (first second : Quotient partition) :
    read first = read second ↔ first = second := by
  refine Quotient.inductionOn₂ first second ?_
  intro first second
  exact ⟨@Quotient.sound _ partition first second, Quotient.exact⟩

noncomputable local instance : DecidableEq (Quotient partition) := fun first second =>
  decidable_of_iff (read first = read second) (read_eq_iff first second)

noncomputable def transition (_ : Unit) (_ : State) : Distribution (Finset.univ : Finset State) where
  mass _ := 1 / 4
  nonnegative _ _ := by norm_num
  normalized := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

def edgeFlux (_ : Unit) (start finish : State) : ℤ := if finish.2 = start.2 then 0 else 1

private theorem concrete_cell_mass (action : Unit) (start : State) (target : Quotient partition × ℤ) :
    readingProbability (transition action start)
      (fun finish => (Quotient.mk partition finish, edgeFlux action start finish)) target =
    (if (0 : ℤ) = target.2 then 1 / 4 else 0) + (if (1 : ℤ) = target.2 then 1 / 4 else 0) := by
  obtain ⟨targetClass, label⟩ := target
  refine Quotient.inductionOn targetClass ?_
  rintro ⟨targetVisible, targetHidden⟩
  obtain ⟨startVisible, startHidden⟩ := start
  have sameClass (first second : State) :
      Quotient.mk partition first = Quotient.mk partition second ↔ first.1 = second.1 :=
    ⟨Quotient.exact, @Quotient.sound _ partition first second⟩
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    Prod.mk.injEq, sameClass, edgeFlux, transition]
  cases targetVisible <;> cases startHidden <;>
    simp [add_comm]

theorem stable : FluxProbabilityStable transition edgeFlux partition := by
  apply (flux_probability_stable_iff_joint_readout transition edgeFlux partition).mpr
  intro action first second _ target
  rw [concrete_cell_mass, concrete_cell_mass]

theorem quotient_cell_mass (action : Unit) (start : Quotient partition) (target : Quotient partition × ℤ) :
    (quotientFluxKernel transition edgeFlux partition stable action start).mass target =
      (if (0 : ℤ) = target.2 then 1 / 4 else 0) + (if (1 : ℤ) = target.2 then 1 / 4 else 0) := by
  refine Quotient.inductionOn start ?_
  intro representative
  rw [quotient_flux_kernel_on_representative, concrete_cell_mass]

theorem one_successor_class_two_fluxes :
    let row := quotientFluxKernel transition edgeFlux partition stable () (Quotient.mk partition (false, false))
    let destination := Quotient.mk partition (true, false)
    row.mass (destination, 0) = 1 / 4 ∧ row.mass (destination, 1) = 1 / 4 := by
  dsimp only
  constructor <;> rw [quotient_cell_mass] <;> norm_num

theorem no_deterministic_flux_for_true_successor :
    let row := quotientFluxKernel transition edgeFlux partition stable () (Quotient.mk partition (false, false))
    let destination := Quotient.mk partition (true, false)
    ¬ ∃ label : ℤ, ∀ other : ℤ, other ≠ label → row.mass (destination, other) = 0 := by
  dsimp only
  rintro ⟨label, supported⟩
  obtain ⟨zeroMass, oneMass⟩ := one_successor_class_two_fluxes
  by_cases labelZero : label = 0
  · have oneIsZero := supported 1 (by simp [labelZero])
    rw [oneMass] at oneIsZero
    norm_num at oneIsZero
  · have zeroIsZero := supported 0 (Ne.symm labelZero)
    rw [zeroMass] at zeroIsZero
    norm_num at zeroIsZero

theorem flux_two_has_zero_mass (action : Unit) (first second : Quotient partition) :
    (quotientFluxKernel transition edgeFlux partition stable action first).mass (second, 2) = 0 := by
  rw [quotient_cell_mass]
  norm_num

noncomputable def fixedAction (_ : History) (_ : Bool) : Distribution (Finset.univ : Finset Unit) :=
  pointDistribution ()

def stopAfterZeroFlux (history : History) (_ : Bool) : Bool :=
  history.any fun entry => entry.2.2 == 0

theorem concrete_stopped_two_positive_fluxes (hidden : Bool) :
    stoppedReadoutFluxProbability transition observe edgeFlux fixedAction stopAfterZeroFlux
      2 [] (false, hidden) 0 (true, 2) = 1 / 8 := by
  cases hidden <;> norm_num [stoppedReadoutFluxProbability, expectedAtObservedFluxStop, fixedAction,
    stopAfterZeroFlux, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool, transition, observe, edgeFlux]

theorem quotient_stopped_two_positive_fluxes (hidden : Bool) :
    stoppedJointFluxProbability (quotientFluxCells partition edgeFlux)
      (quotientFluxKernel transition edgeFlux partition stable) read fixedAction stopAfterZeroFlux
      2 [] (Quotient.mk partition (false, hidden)) 0 (true, 2) = 1 / 8 := by
  rw [stopped_quotient_flux_probability_eq]
  exact concrete_stopped_two_positive_fluxes hidden

theorem hidden_diagonal_partition_not_stable :
    ¬ FluxProbabilityStable StoppedFluxProjection.transition StoppedFluxProjection.hiddenFlux partition := by
  intro stable
  have same : partition (false, false) (false, true) := rfl
  have agrees := stable () (false, false) (false, true) same (true, false) 1
  norm_num [classFluxProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    StoppedFluxProjection.transition, StoppedFluxProjection.hiddenFlux, partition, Setoid.ker, observe,
    Function.onFun] at agrees

theorem hidden_diagonal_has_no_stopped_quotient_replay :
    ¬ ∃ kernel : (action : Unit) → Quotient partition →
        Distribution (quotientFluxCells partition StoppedFluxProjection.hiddenFlux action),
      ∀ policy stop cap history start target,
        stoppedJointFluxProbability (quotientFluxCells partition StoppedFluxProjection.hiddenFlux) kernel id
          policy stop cap history (Quotient.mk partition start) 0 target =
        stoppedReadoutFluxProbability StoppedFluxProjection.transition (Quotient.mk partition)
          StoppedFluxProjection.hiddenFlux policy stop cap history start 0 target := by
  intro replay
  exact hidden_diagonal_partition_not_stable ((flux_probability_stable_iff_exists_stopped_quotient_replay
    StoppedFluxProjection.transition StoppedFluxProjection.hiddenFlux partition).mpr replay)

end GCT.Examples.QuotientFlux
