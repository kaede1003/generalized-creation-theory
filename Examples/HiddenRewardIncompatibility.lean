import GCT.Energy.HiddenLedgerReplay

namespace GCT.Examples.HiddenRewardIncompatibility

open GCT.Branching GCT.Causality GCT.Energy GCT.Entropy
open scoped BigOperators

abbrev State := Bool × Bool

def observe (state : State) : Bool := state.1

noncomputable def partition : Setoid State := Setoid.ker observe

noncomputable local instance : DecidableEq ℝ := Classical.decEq _

noncomputable local instance : DecidableEq (Quotient partition) := Classical.decEq _

noncomputable def transition (_ : Unit) (_ : State) :
    Distribution (Finset.univ : Finset State) where
  mass _ := 1 / 4
  nonnegative _ _ := by norm_num
  normalized := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

noncomputable def stock (_ : State) : ℝ := 0

noncomputable def magnitude (hidden : Bool) : ℝ := if hidden then 2 else 1

noncomputable def flux (_ : Unit) (start finish : State) : ℝ :=
  if finish.1 = start.2 then -magnitude finish.2 else magnitude finish.2

noncomputable def publicLabel (action : Unit) (start finish : State) : ℝ :=
  |flux action start finish|

noncomputable abbrev jointLabel := ledgerRewardLabel stock flux abs

theorem public_label_eq_magnitude (action : Unit) (start finish : State) :
    publicLabel action start finish = magnitude finish.2 := by
  have nonnegative : 0 ≤ magnitude finish.2 := by
    cases finish.2 <;> norm_num [magnitude]
  by_cases same : finish.1 = start.2 <;> simp [publicLabel, flux, same, abs_of_nonneg nonnegative]

theorem public_row_mass (action : Unit) (start : State) (target : Bool × ℝ) :
    readingProbability (transition action start) (fun finish => (observe finish, publicLabel action start finish)) target =
      (if (1 : ℝ) = target.2 then 1 / 4 else 0) + (if (2 : ℝ) = target.2 then 1 / 4 else 0) := by
  obtain ⟨visible, label⟩ := target
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    public_label_eq_magnitude, Prod.mk.injEq, transition]
  cases visible <;> simp [observe, magnitude, add_comm]

theorem public_rows_compatible : SameNextReadoutFluxProbabilities transition observe publicLabel := by
  intro action first second _ target
  rw [public_row_mass, public_row_mass]

private theorem class_reading_probability {Label : Type*} [DecidableEq Label]
    (weights : Distribution (Finset.univ : Finset State)) (labels : State → Label)
    (representative : State) (label : Label) :
    readingProbability weights (fun finish => (Quotient.mk partition finish, labels finish))
      (Quotient.mk partition representative, label) =
    readingProbability weights (fun finish => (observe finish, labels finish)) (observe representative, label) := by
  have sameReading (finish : State) :
      Quotient.mk partition finish = Quotient.mk partition representative ↔ observe finish = observe representative :=
    ⟨Quotient.exact, @Quotient.sound State partition finish representative⟩
  simp only [readingProbability, Prod.mk.injEq, sameReading]

theorem public_partition_stable : FluxProbabilityStable transition publicLabel partition := by
  apply (flux_probability_stable_iff_joint_readout transition publicLabel partition).mpr
  intro action first second same target
  obtain ⟨destination, label⟩ := target
  refine Quotient.inductionOn destination ?_
  intro representative
  simpa only [class_reading_probability] using
    public_rows_compatible action first second (Quotient.exact same) (observe representative, label)

theorem private_marginals_agree (action : Unit) (first second : State) (reward : ℝ) :
    readingProbability (transition action first) (ledgerResidual stock flux action first) reward =
      readingProbability (transition action second) (ledgerResidual stock flux action second) reward := by
  obtain ⟨_, firstHidden⟩ := first
  obtain ⟨_, secondHidden⟩ := second
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, transition]
  cases firstHidden <;> cases secondHidden <;>
    simp [stock, flux, ledgerResidual, magnitude, add_comm]

theorem augmented_cell_masses :
    let target : Bool × (ℝ × ℝ) := (false, 1, 1)
    readingProbability (transition () (false, false))
        (fun finish => (observe finish, jointLabel () (false, false) finish)) target = 1 / 4 ∧
      readingProbability (transition () (false, true))
        (fun finish => (observe finish, jointLabel () (false, true) finish)) target = 0 := by
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, transition]
  norm_num [observe, ledgerRewardLabel, stock, flux, ledgerResidual, magnitude]

theorem augmented_rows_incompatible : ¬ SameNextReadoutFluxProbabilities transition observe jointLabel := by
  intro compatible
  obtain ⟨firstMass, secondMass⟩ := augmented_cell_masses
  have agrees := compatible () (false, false) (false, true) rfl (false, 1, 1)
  rw [firstMass, secondMass] at agrees
  norm_num at agrees

theorem augmented_partition_unstable : ¬ FluxProbabilityStable transition jointLabel partition := by
  intro stable
  apply augmented_rows_incompatible
  intro action first second same target
  obtain ⟨reading, label⟩ := target
  have sameClass : Quotient.mk partition first = Quotient.mk partition second := Quotient.sound same
  have agrees := (flux_probability_stable_iff_joint_readout transition jointLabel partition).mp stable
    action first second sameClass (Quotient.mk partition (reading, false), label)
  simpa only [class_reading_probability] using agrees

theorem no_exact_augmented_kernel :
    ¬ ∃ kernel : (action : Unit) → Quotient partition → Distribution (quotientFluxCells partition jointLabel action),
      ∀ action start target, (kernel action (Quotient.mk partition start)).mass target =
        readingProbability (transition action start) (fun finish => (Quotient.mk partition finish, jointLabel action start finish))
          target := by
  rintro ⟨kernel, exactRow⟩
  apply augmented_partition_unstable
  apply (flux_probability_stable_iff_joint_readout transition jointLabel partition).mpr
  intro action first second same target
  rw [← exactRow, ← exactRow, same]

theorem one_step_public_readout_payoff_differs :
    let policy := fun (_ : List (Unit × (Bool × ℝ))) (_ : Bool) => pointDistribution ()
    let payoff := fun outcome : Bool × ℝ => if outcome.1 then 0 else outcome.2
    expectedAtObservedRewardStop transition observe publicLabel (ledgerResidual stock flux)
      policy (fun _ _ => false) payoff 1 [] (false, false) 0 = 3 / 4 ∧
    expectedAtObservedRewardStop transition observe publicLabel (ledgerResidual stock flux)
      policy (fun _ _ => false) payoff 1 [] (false, true) 0 = -(3 / 4) := by
  simp only [expectedAtObservedRewardStop, Bool.false_eq_true, if_false, Fintype.sum_unique,
    Fintype.sum_prod_type, Fintype.sum_bool, point_distribution_mass_self, one_mul, transition]
  norm_num [observe, stock, flux, ledgerResidual, magnitude]

end GCT.Examples.HiddenRewardIncompatibility
