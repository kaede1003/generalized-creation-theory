import GCT.Branching.QuotientFlux

namespace GCT.Branching

open GCT.Entropy

variable {State : Type u} {Action : Type v} {Flux : Type w}
variable [Fintype State] [DecidableEq Flux]
variable (fine coarse : Setoid State) [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]

theorem quotient_flux_cells_image_eq (refines : fine ≤ coarse) (flux : Action → State → State → Flux)
    (action : Action) :
    (quotientFluxCells fine flux action).image (Prod.map (Setoid.map_of_le refines) id) =
      quotientFluxCells coarse flux action := by
  ext cell
  constructor
  · intro listed
    obtain ⟨fineCell, within, rfl⟩ := Finset.mem_image.mp listed
    unfold quotientFluxCells at within
    obtain ⟨start, _, inRow⟩ := Finset.mem_biUnion.mp within
    obtain ⟨finish, _, rfl⟩ := Finset.mem_image.mp inRow
    exact mem_quotient_flux_cells coarse flux action start finish
  · intro listed
    unfold quotientFluxCells at listed
    obtain ⟨start, _, inRow⟩ := Finset.mem_biUnion.mp listed
    obtain ⟨finish, _, rfl⟩ := Finset.mem_image.mp inRow
    exact Finset.mem_image.mpr ⟨(Quotient.mk fine finish, flux action start finish),
      mem_quotient_flux_cells fine flux action start finish, rfl⟩

private theorem mapped_flux_cell_mem (refines : fine ≤ coarse) (flux : Action → State → State → Flux)
    (action : Action) (cell : Quotient fine × Flux) (present : cell ∈ quotientFluxCells fine flux action) :
    Prod.map (Setoid.map_of_le refines) id cell ∈ quotientFluxCells coarse flux action := by
  rw [← quotient_flux_cells_image_eq fine coarse refines flux action]
  exact Finset.mem_image_of_mem _ present

noncomputable def coarsenedFineFluxRow
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fine coarse : Setoid State)
    [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]
    (refines : fine ≤ coarse) (fineStable : FluxProbabilityStable transition flux fine)
    (action : Action) (start : Quotient fine) : Distribution (quotientFluxCells coarse flux action) :=
  pushforwardDistribution (quotientFluxKernel transition flux fine fineStable action start)
    (Prod.map (Setoid.map_of_le refines) id) (quotientFluxCells coarse flux action)
    (mapped_flux_cell_mem fine coarse refines flux action)

theorem coarsened_fine_flux_row_on_representative
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fine coarse : Setoid State)
    [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]
    (refines : fine ≤ coarse) (fineStable : FluxProbabilityStable transition flux fine)
    (action : Action) (source : State) (target : Quotient coarse × Flux) :
    (coarsenedFineFluxRow transition flux fine coarse refines fineStable action (Quotient.mk fine source)).mass target =
      readingProbability (transition action source)
        (fun finish => (Quotient.mk coarse finish, flux action source finish)) target := by
  exact reading_probability_pushforward (transition action source)
    (fun finish => (Quotient.mk fine finish, flux action source finish)) (quotientFluxCells fine flux action)
    (fun finish _ => mem_quotient_flux_cells fine flux action source finish)
    (Prod.map (Setoid.map_of_le refines) id) target

theorem flux_probability_stable_iff_coarsened_fine_rows_agree
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fine coarse : Setoid State)
    [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]
    (refines : fine ≤ coarse) (fineStable : FluxProbabilityStable transition flux fine) :
    FluxProbabilityStable transition flux coarse ↔
      ∀ action first second, Setoid.map_of_le refines first = Setoid.map_of_le refines second →
        coarsenedFineFluxRow transition flux fine coarse refines fineStable action first =
          coarsenedFineFluxRow transition flux fine coarse refines fineStable action second := by
  rw [flux_probability_stable_iff_joint_readout transition flux coarse]
  constructor
  · intro stable action first second
    refine Quotient.inductionOn₂ first second ?_
    intro first second same
    apply distribution_eq_of_mass
    funext target
    rw [coarsened_fine_flux_row_on_representative, coarsened_fine_flux_row_on_representative]
    exact stable action first second same target
  · intro agrees action first second same target
    rw [← coarsened_fine_flux_row_on_representative transition flux fine coarse refines fineStable action first target,
      ← coarsened_fine_flux_row_on_representative transition flux fine coarse refines fineStable action second target,
      agrees action (Quotient.mk fine first) (Quotient.mk fine second) same]

noncomputable def iteratedQuotientFluxKernel
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fine coarse : Setoid State)
    [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]
    (refines : fine ≤ coarse) (fineStable : FluxProbabilityStable transition flux fine)
    (coarseStable : FluxProbabilityStable transition flux coarse)
    (action : Action) (start : Quotient coarse) : Distribution (quotientFluxCells coarse flux action) :=
  Quotient.lift
    (fun source => coarsenedFineFluxRow transition flux fine coarse refines fineStable action (Quotient.mk fine source))
    (fun first second same =>
      (flux_probability_stable_iff_coarsened_fine_rows_agree transition flux fine coarse refines fineStable).mp
        coarseStable action (Quotient.mk fine first) (Quotient.mk fine second) (Quotient.sound same))
    start

theorem iterated_quotient_flux_kernel_on_fine_class
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fine coarse : Setoid State)
    [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]
    (refines : fine ≤ coarse) (fineStable : FluxProbabilityStable transition flux fine)
    (coarseStable : FluxProbabilityStable transition flux coarse)
    (action : Action) (start : Quotient fine) :
    iteratedQuotientFluxKernel transition flux fine coarse refines fineStable coarseStable
        action (Setoid.map_of_le refines start) =
      coarsenedFineFluxRow transition flux fine coarse refines fineStable action start := by
  induction start using Quotient.inductionOn with
  | _ source => rfl

theorem iterated_quotient_flux_kernel_eq_direct
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fine coarse : Setoid State)
    [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]
    (refines : fine ≤ coarse) (fineStable : FluxProbabilityStable transition flux fine)
    (coarseStable : FluxProbabilityStable transition flux coarse) :
    iteratedQuotientFluxKernel transition flux fine coarse refines fineStable coarseStable =
      quotientFluxKernel transition flux coarse coarseStable := by
  funext action start
  induction start using Quotient.inductionOn with
  | _ source =>
    apply distribution_eq_of_mass
    funext target
    rw [quotient_flux_kernel_on_representative]
    exact coarsened_fine_flux_row_on_representative transition flux fine coarse refines fineStable action source target

theorem expected_at_iterated_quotient_flux_stop_eq {Readout : Type x} [Fintype Action] [AddZeroClass Flux]
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fine coarse : Setoid State)
    [DecidableEq (Quotient fine)] [DecidableEq (Quotient coarse)]
    (refines : fine ≤ coarse) (fineStable : FluxProbabilityStable transition flux fine)
    (coarseStable : FluxProbabilityStable transition flux coarse) (read : Quotient coarse → Readout)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (payoff : Readout × Flux → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Flux))) (start : Quotient fine) (carried : Flux) :
    expectedAtJointFluxStop (quotientFluxCells coarse flux)
      (iteratedQuotientFluxKernel transition flux fine coarse refines fineStable coarseStable)
      read policy stop payoff cap history (Setoid.map_of_le refines start) carried =
    expectedAtJointFluxStop (quotientFluxCells fine flux) (quotientFluxKernel transition flux fine fineStable)
      (read ∘ Setoid.map_of_le refines) policy stop payoff cap history start carried := by
  induction start using Quotient.inductionOn with
  | _ source =>
    rw [iterated_quotient_flux_kernel_eq_direct]
    exact (expected_at_quotient_flux_stop_eq transition flux coarse coarseStable read
      policy stop payoff cap history source carried).trans
      (expected_at_quotient_flux_stop_eq transition flux fine fineStable (read ∘ Setoid.map_of_le refines)
        policy stop payoff cap history source carried).symm

omit [DecidableEq Flux] in
theorem settled_flux_probability_rounds_ordered {FineReadout : Type x} {CoarseReadout : Type y}
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (flux : Action → State → State → Flux) (fineRead : State → FineReadout) (coarseRead : State → CoarseReadout)
    (refines : Setoid.ker fineRead ≤ Setoid.ker coarseRead) :
    fluxProbabilityRound transition fineRead flux (Nat.card State - Nat.card (Quotient (Setoid.ker fineRead))) ≤
      fluxProbabilityRound transition coarseRead flux (Nat.card State - Nat.card (Quotient (Setoid.ker coarseRead))) := by
  obtain ⟨fineRetains, fineStable, _⟩ := flux_probability_round_coarsest_stable transition fineRead flux
  obtain ⟨_, _, coarseMaximal⟩ := flux_probability_round_coarsest_stable transition coarseRead flux
  exact coarseMaximal _ (le_trans fineRetains refines) fineStable

end GCT.Branching
