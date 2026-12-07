import VerifiedIdent.Branching.FluxProbabilityRefinement
import VerifiedIdent.Branching.ProbabilityRefinement

namespace VerifiedIdent.Examples.FluxProbabilityRefinement

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev State := Fin 3

noncomputable def previous (state : State) : State :=
  ⟨state.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) state.isLt⟩

noncomputable def countdown (_ : Unit) (state : State) : Distribution (Finset.univ : Finset State) :=
  pointDistribution (previous state)

def observe (_ : State) : Unit := ()

def edgeFlux (_ : Unit) (start _ : State) : Nat := if start.val = 0 then 1 else 0

theorem countdown_plain_observation_stable : ProbabilityStable countdown (Setoid.ker observe) := by
  intro action first second _ representative
  have massOne (start : State) : classProbability (countdown action start) (Setoid.ker observe) representative = 1 := by
    rw [class_probability_kernel_eq_reading_probability, readingProbability,
      Finset.filter_true_of_mem (fun _ _ => rfl)]
    exact (countdown action start).normalized
  rw [massOne first, massOne second]

private theorem class_flux_at_point (point : State) (partition : Setoid State)
    (labelOf : State → Nat) (representative : State) (label : Nat) :
    classFluxProbability (pointDistribution point) partition labelOf representative label =
      @ite ℝ (partition point representative ∧ labelOf point = label) (Classical.propDecidable _) 1 0 := by
  classical
  rw [classFluxProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem point (Finset.mem_univ point)]
  · simp
  · intro finish _ different
    simp [different]

theorem countdown_agrees_after_one_round : fluxProbabilityRound countdown observe edgeFlux 1 1 2 := by
  refine ⟨rfl, ?_⟩
  intro action representative label
  change classFluxProbability (pointDistribution (0 : State)) (Setoid.ker observe) (edgeFlux action 1)
      representative label =
    classFluxProbability (pointDistribution (1 : State)) (Setoid.ker observe) (edgeFlux action 2)
      representative label
  rw [class_flux_at_point, class_flux_at_point]
  have zeroRelated : (Setoid.ker observe) (0 : State) representative := rfl
  have oneRelated : (Setoid.ker observe) (1 : State) representative := rfl
  have firstMarker : edgeFlux action 1 0 = 0 := rfl
  have secondMarker : edgeFlux action 2 1 = 0 := rfl
  simp only [zeroRelated, oneRelated, firstMarker, secondMarker]

private theorem zero_splits_from_one : ¬ fluxProbabilityRound countdown observe edgeFlux 1 0 1 := by
  intro agrees
  have masses := agrees.2 () 0 1
  change classFluxProbability (pointDistribution (0 : State)) (Setoid.ker observe) (edgeFlux () 0) 0 1 =
    classFluxProbability (pointDistribution (0 : State)) (Setoid.ker observe) (edgeFlux () 1) 0 1 at masses
  rw [class_flux_at_point, class_flux_at_point] at masses
  have included : (Setoid.ker observe) (0 : State) 0 ∧ edgeFlux () 0 0 = 1 := ⟨rfl, rfl⟩
  have excluded : ¬ ((Setoid.ker observe) (0 : State) 0 ∧ edgeFlux () 1 0 = 1) := by
    rintro ⟨_, marker⟩
    exact Nat.zero_ne_one marker
  rw [if_pos included, if_neg excluded] at masses
  exact one_ne_zero masses

theorem countdown_splits_after_two_rounds : ¬ fluxProbabilityRound countdown observe edgeFlux 2 1 2 := by
  intro agrees
  let partition := fluxProbabilityRound countdown observe edgeFlux 1
  have masses := agrees.2 () 0 0
  change classFluxProbability (pointDistribution (0 : State)) partition (edgeFlux () 1) 0 0 =
    classFluxProbability (pointDistribution (1 : State)) partition (edgeFlux () 2) 0 0 at masses
  rw [class_flux_at_point, class_flux_at_point] at masses
  have included : partition (0 : State) 0 ∧ edgeFlux () 1 0 = 0 := ⟨partition.refl' 0, rfl⟩
  have excluded : ¬ (partition (1 : State) 0 ∧ edgeFlux () 2 1 = 0) := by
    rintro ⟨related, _⟩
    exact zero_splits_from_one (partition.symm' related)
  rw [if_pos included, if_neg excluded] at masses
  exact one_ne_zero masses

theorem countdown_class_bound : Nat.card State - Nat.card (Quotient (Setoid.ker observe)) = 2 := by
  let onlyClass : Quotient (Setoid.ker observe) := Quotient.mk _ (0 : State)
  let equivalent : Quotient (Setoid.ker observe) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => onlyClass
      left_inv := by
        intro reading
        induction reading using Quotient.inductionOn with
        | _ state => exact Quotient.sound rfl
      right_inv := fun reading => by cases reading; rfl }
  rw [Nat.card_congr equivalent]
  simp [State, Nat.card_eq_fintype_card]

theorem countdown_round_bound_is_sharp :
    let bound := Nat.card State - Nat.card (Quotient (Setoid.ker observe))
    bound = 2 ∧ fluxProbabilityRound countdown observe edgeFlux (bound - 1) 1 2 ∧
      ¬ fluxProbabilityRound countdown observe edgeFlux bound 1 2 := by
  dsimp only
  rw [countdown_class_bound]
  exact ⟨rfl, countdown_agrees_after_one_round, countdown_splits_after_two_rounds⟩

end VerifiedIdent.Examples.FluxProbabilityRefinement
