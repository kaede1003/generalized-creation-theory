import VerifiedIdent.Branching.StoppedFluxProjection

namespace VerifiedIdent.Examples.StoppedFluxProjection

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev State := Bool × Bool
abbrev History := List (Unit × (Bool × ℤ))

def observe (state : State) : Bool := state.1

noncomputable def transition (_ : Unit) (start : State) : Distribution (Finset.univ : Finset State) where
  mass finish := if finish.2 = start.2 then 1 / 2 else 0
  nonnegative finish _ := by split <;> norm_num
  normalized := by
    obtain ⟨_, hidden⟩ := start
    cases hidden <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

private theorem coin_reading {Label : Type*} [DecidableEq Label] (action : Unit)
    (start : State) (labelOf : State → Label) (target : Label) :
    readingProbability (transition action start) labelOf target =
      (if labelOf (true, start.2) = target then 1 / 2 else 0) +
        (if labelOf (false, start.2) = target then 1 / 2 else 0) := by
  obtain ⟨_, hidden⟩ := start
  cases hidden <;>
    simp [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, transition]

def visibleFlux (_ : Unit) (_ finish : State) : ℤ := if finish.1 then 1 else 0

theorem visible_flux_joint_rows_agree : SameNextReadoutFluxProbabilities transition observe visibleFlux := by
  intro action first second _ target
  simp [coin_reading, observe, visibleFlux]

def hiddenFlux (_ : Unit) (start finish : State) : ℤ := if finish.1 = start.2 then 0 else 1

theorem original_readout_rows_agree : SameNextReadingProbabilities transition observe := by
  intro action first second _ target
  simp [coin_reading, observe]

theorem original_feedback_traces_agree
    (policy : List (Unit × Bool) → Distribution (Finset.univ : Finset Unit))
    (history : List (Unit × Bool)) (first second : State) (same : observe first = observe second)
    (trace : List (Unit × Bool)) :
    feedbackTraceProbability transition observe (fun past _ => policy past) history first trace =
      feedbackTraceProbability transition observe (fun past _ => policy past) history second trace :=
  (same_next_reading_probabilities_iff_public_feedback_traces transition observe).mp
    original_readout_rows_agree policy history first second same trace

theorem hidden_flux_marginal_rows_agree (action : Unit) (first second : State) (target : ℤ) :
    readingProbability (transition action first) (hiddenFlux action first) target =
      readingProbability (transition action second) (hiddenFlux action second) target := by
  obtain ⟨_, firstHidden⟩ := first
  obtain ⟨_, secondHidden⟩ := second
  cases firstHidden <;> cases secondHidden <;> simp [coin_reading, hiddenFlux, add_comm]

noncomputable def fixedAction (_ : History) (_ : Bool) : Distribution (Finset.univ : Finset Unit) :=
  pointDistribution ()

def stopAfterZeroFlux (history : History) (_ : Bool) : Bool :=
  history.any fun entry => entry.2.2 == 0

theorem visible_flux_two_positive_steps (hidden : Bool) :
    stoppedReadoutFluxProbability transition observe visibleFlux fixedAction stopAfterZeroFlux
      2 [] (false, hidden) 0 (true, 2) = 1 / 4 := by
  cases hidden <;> norm_num [stoppedReadoutFluxProbability, expectedAtObservedFluxStop, fixedAction,
    stopAfterZeroFlux, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool, transition, observe, visibleFlux]

theorem hidden_flux_joint_atom_distinguishes_same_readout :
    observe (false, false) = observe (false, true) ∧
      stoppedReadoutFluxProbability transition observe hiddenFlux fixedAction (fun _ _ => false)
        1 [] (false, false) 0 (true, 1) = 1 / 2 ∧
      stoppedReadoutFluxProbability transition observe hiddenFlux fixedAction (fun _ _ => false)
        1 [] (false, true) 0 (true, 1) = 0 := by
  rw [show fixedAction = (fun _ _ => pointDistribution ()) from rfl]
  simp only [stopped_readout_flux_probability_one_action]
  norm_num [coin_reading, observe, hiddenFlux]

end VerifiedIdent.Examples.StoppedFluxProjection
