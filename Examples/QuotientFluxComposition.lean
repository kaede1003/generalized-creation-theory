import GCT.Branching.QuotientFluxComposition
import Examples.QuotientFlux

namespace GCT.Examples.QuotientFluxComposition

open GCT.Branching GCT.Entropy
open scoped BigOperators

abbrev State := QuotientFlux.State

noncomputable def collapsed : Setoid State := ⊤

theorem visible_refines_collapsed : QuotientFlux.partition ≤ collapsed := le_top

noncomputable local instance : DecidableEq (Quotient collapsed) := Classical.decEq _

noncomputable local instance : DecidableEq (Quotient QuotientFlux.partition) := Classical.decEq _

private theorem collapsed_concrete_mass (action : Unit) (start : State)
    (target : Quotient collapsed × ℤ) :
    readingProbability (QuotientFlux.transition action start)
      (fun finish => (Quotient.mk collapsed finish, QuotientFlux.edgeFlux action start finish)) target =
      (if (0 : ℤ) = target.2 then 1 / 2 else 0) + (if (1 : ℤ) = target.2 then 1 / 2 else 0) := by
  obtain ⟨targetClass, label⟩ := target
  refine Quotient.inductionOn targetClass ?_
  intro representative
  obtain ⟨startVisible, startHidden⟩ := start
  have allSame (first second : State) : Quotient.mk collapsed first = Quotient.mk collapsed second :=
    @Quotient.sound _ collapsed first second trivial
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    Prod.mk.injEq, allSame, true_and, QuotientFlux.transition, QuotientFlux.edgeFlux]
  by_cases zeroLabel : label = 0
  · subst label
    cases startHidden <;> norm_num
  · by_cases oneLabel : label = 1
    · subst label
      cases startHidden <;> norm_num
    · cases startHidden <;> simp [Ne.symm zeroLabel, Ne.symm oneLabel]

theorem collapsed_stable : FluxProbabilityStable QuotientFlux.transition QuotientFlux.edgeFlux collapsed := by
  apply (flux_probability_stable_iff_joint_readout QuotientFlux.transition QuotientFlux.edgeFlux collapsed).mpr
  intro action first second _ target
  rw [collapsed_concrete_mass, collapsed_concrete_mass]

private theorem same_visible_class (first second : State) :
    Quotient.mk QuotientFlux.partition first = Quotient.mk QuotientFlux.partition second ↔ first.1 = second.1 :=
  ⟨Quotient.exact, @Quotient.sound _ QuotientFlux.partition first second⟩

theorem fine_flux_one_mass (visible : Bool) :
    (quotientFluxKernel QuotientFlux.transition QuotientFlux.edgeFlux QuotientFlux.partition QuotientFlux.stable
      () (Quotient.mk QuotientFlux.partition (false, false))).mass
      (Quotient.mk QuotientFlux.partition (visible, false), 1) = 1 / 4 := by
  rw [quotient_flux_kernel_on_representative]
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    Prod.mk.injEq, same_visible_class, QuotientFlux.transition, QuotientFlux.edgeFlux]
  cases visible <;> norm_num

theorem collapsed_flux_one_mass :
    (coarsenedFineFluxRow QuotientFlux.transition QuotientFlux.edgeFlux QuotientFlux.partition collapsed
      visible_refines_collapsed QuotientFlux.stable () (Quotient.mk QuotientFlux.partition (false, false))).mass
      (Quotient.mk collapsed (false, false), 1) = 1 / 2 := by
  rw [coarsened_fine_flux_row_on_representative, collapsed_concrete_mass]
  norm_num

theorem collapsed_flux_one_aggregates :
    let fineRow := quotientFluxKernel QuotientFlux.transition QuotientFlux.edgeFlux QuotientFlux.partition
      QuotientFlux.stable () (Quotient.mk QuotientFlux.partition (false, false))
    let coarseRow := coarsenedFineFluxRow QuotientFlux.transition QuotientFlux.edgeFlux QuotientFlux.partition
      collapsed visible_refines_collapsed QuotientFlux.stable () (Quotient.mk QuotientFlux.partition (false, false))
    coarseRow.mass (Quotient.mk collapsed (false, false), 1) =
      fineRow.mass (Quotient.mk QuotientFlux.partition (false, false), 1) +
      fineRow.mass (Quotient.mk QuotientFlux.partition (true, false), 1) := by
  dsimp only
  rw [collapsed_flux_one_mass, fine_flux_one_mass, fine_flux_one_mass]
  norm_num

private abbrev CollapsedHistory := List (Unit × (Unit × ℤ))

private noncomputable def fixedAction (_ : CollapsedHistory) (_ : Unit) :
    Distribution (Finset.univ : Finset Unit) := GCT.Causality.pointDistribution ()

private def stopAfterZeroFlux (history : CollapsedHistory) (_ : Unit) : Bool :=
  history.any fun entry => entry.2.2 == 0

private theorem concrete_collapsed_stopped_flux_two (hidden : Bool) :
    stoppedReadoutFluxProbability QuotientFlux.transition (fun _ => ()) QuotientFlux.edgeFlux
      fixedAction stopAfterZeroFlux 2 [] (false, hidden) 0 ((), 2) = 1 / 4 := by
  cases hidden <;>
    norm_num [stoppedReadoutFluxProbability, expectedAtObservedFluxStop, fixedAction, stopAfterZeroFlux,
      Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool, QuotientFlux.transition, QuotientFlux.edgeFlux]

theorem iterated_collapsed_stopped_flux_two (hidden : Bool) :
    stoppedJointFluxProbability (quotientFluxCells collapsed QuotientFlux.edgeFlux)
      (iteratedQuotientFluxKernel QuotientFlux.transition QuotientFlux.edgeFlux QuotientFlux.partition collapsed
        visible_refines_collapsed QuotientFlux.stable collapsed_stable)
      (fun _ => ()) fixedAction stopAfterZeroFlux 2 []
      (Setoid.map_of_le visible_refines_collapsed (Quotient.mk QuotientFlux.partition (false, hidden))) 0
      ((), 2) = 1 / 4 := by
  unfold stoppedJointFluxProbability
  rw [expected_at_iterated_quotient_flux_stop_eq, expected_at_quotient_flux_stop_eq]
  exact concrete_collapsed_stopped_flux_two hidden

noncomputable def separate : Setoid State := ⊥

theorem separate_refines_visible : separate ≤ QuotientFlux.partition := bot_le

noncomputable local instance : DecidableEq (Quotient separate) := Classical.decEq _

theorem diagonal_separate_stable :
    FluxProbabilityStable StoppedFluxProjection.transition StoppedFluxProjection.hiddenFlux separate := by
  intro action first second same target label
  change first = second at same
  subst second
  rfl

theorem diagonal_start_marginals_agree (reading : Bool) (label : ℤ) :
    readingProbability (StoppedFluxProjection.transition () (false, false)) StoppedFluxProjection.observe reading =
      readingProbability (StoppedFluxProjection.transition () (false, true)) StoppedFluxProjection.observe reading ∧
    readingProbability (StoppedFluxProjection.transition () (false, false))
        (StoppedFluxProjection.hiddenFlux () (false, false)) label =
      readingProbability (StoppedFluxProjection.transition () (false, true))
        (StoppedFluxProjection.hiddenFlux () (false, true)) label :=
  ⟨StoppedFluxProjection.original_readout_rows_agree () (false, false) (false, true) rfl reading,
    StoppedFluxProjection.hidden_flux_marginal_rows_agree () (false, false) (false, true) label⟩

theorem diagonal_coarsened_true_one_mass (hidden : Bool) :
    (coarsenedFineFluxRow StoppedFluxProjection.transition StoppedFluxProjection.hiddenFlux separate
      QuotientFlux.partition separate_refines_visible diagonal_separate_stable ()
      (Quotient.mk separate (false, hidden))).mass (Quotient.mk QuotientFlux.partition (true, false), 1) =
      if hidden then 0 else 1 / 2 := by
  rw [coarsened_fine_flux_row_on_representative]
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    Prod.mk.injEq, same_visible_class, StoppedFluxProjection.transition, StoppedFluxProjection.hiddenFlux]
  cases hidden <;> norm_num

theorem diagonal_coarsened_rows_disagree :
    let first := Quotient.mk separate (false, false)
    let second := Quotient.mk separate (false, true)
    let row := coarsenedFineFluxRow StoppedFluxProjection.transition StoppedFluxProjection.hiddenFlux
      separate QuotientFlux.partition separate_refines_visible diagonal_separate_stable ()
    Setoid.map_of_le separate_refines_visible first = Setoid.map_of_le separate_refines_visible second ∧
      row first ≠ row second := by
  dsimp only
  constructor
  · exact @Quotient.sound _ QuotientFlux.partition (false, false) (false, true) rfl
  · intro sameRow
    have sameMass := congrArg
      (fun row : Distribution (quotientFluxCells QuotientFlux.partition StoppedFluxProjection.hiddenFlux ()) =>
        row.mass (Quotient.mk QuotientFlux.partition (true, false), 1)) sameRow
    dsimp only at sameMass
    norm_num [diagonal_coarsened_true_one_mass] at sameMass

theorem diagonal_second_stage_fails :
    ¬ FluxProbabilityStable StoppedFluxProjection.transition StoppedFluxProjection.hiddenFlux QuotientFlux.partition := by
  intro stable
  have sameRows := (flux_probability_stable_iff_coarsened_fine_rows_agree StoppedFluxProjection.transition
    StoppedFluxProjection.hiddenFlux separate QuotientFlux.partition separate_refines_visible diagonal_separate_stable).mp
      stable
  obtain ⟨sameClass, differentRows⟩ := diagonal_coarsened_rows_disagree
  exact differentRows (sameRows () _ _ sameClass)

end GCT.Examples.QuotientFluxComposition
