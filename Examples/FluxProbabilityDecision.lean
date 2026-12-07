import VerifiedIdent.Branching.FluxProbabilityDecision
import VerifiedIdent.Branching.ProbabilityDecision
import Examples.FluxProbabilityRefinement

namespace VerifiedIdent.Examples.FluxProbabilityDecision

open VerifiedIdent.Branching VerifiedIdent.Causality
open VerifiedIdent.Examples.FluxProbabilityRefinement (countdown edgeFlux previous)
open scoped BigOperators

def countdownWeights (_ : Fin 1) (start finish : Fin 3) : ℚ :=
  if finish.val = start.val - 1 then Rat.divInt 1 1 else Rat.divInt 0 1

def countdownObserve : Fin 3 → Unit := VerifiedIdent.Examples.FluxProbabilityRefinement.observe

def countdownFlux (_ : Fin 1) (start finish : Fin 3) : Nat := edgeFlux () start finish

theorem countdown_weights_cast_agree (action : Fin 1) (start finish : Fin 3) :
    (countdownWeights action start finish : ℝ) = (countdown () start).mass finish := by
  by_cases same : finish.val = start.val - 1
  · have chosen : finish = previous start := Fin.ext same
    rw [countdownWeights, if_pos same, countdown, chosen, point_distribution_mass_self]
    norm_num [Rat.divInt_eq_div]
  · have different : finish ≠ previous start := fun equal => same (congrArg Fin.val equal)
    simp [countdownWeights, same, countdown, different, Rat.divInt_eq_div]

theorem countdown_weights_nonnegative (action : Fin 1) (start finish : Fin 3) :
    0 ≤ countdownWeights action start finish := by
  unfold countdownWeights
  split <;> norm_num [Rat.divInt_eq_div]

theorem countdown_weights_normalized (action : Fin 1) (start : Fin 3) :
    ∑ finish : Fin 3, countdownWeights action start finish = 1 := by
  have normalized : (∑ finish : Fin 3, (countdownWeights action start finish : ℝ)) = 1 := by
    simpa only [countdown_weights_cast_agree] using (countdown () start).normalized
  exact_mod_cast normalized

#guard checkFluxProbabilityRound countdownWeights countdownObserve countdownFlux 0 1 2
#guard checkFluxProbabilityRound countdownWeights countdownObserve countdownFlux 1 1 2
#guard !(checkFluxProbabilityRound countdownWeights countdownObserve countdownFlux 2 1 2)
#guard !(checkFluxProbabilityEquivalence countdownWeights countdownObserve countdownFlux 1 2)

def nearbyDelta : ℚ := Rat.divInt 1 100000000000000000000

def nearbyWeights (_ : Fin 1) (start finish : Fin 4) : ℚ :=
  if start.val = 1 then
    if finish.val = 0 ∨ finish.val = 3 then Rat.divInt 25000000000000000001 100000000000000000000
    else Rat.divInt 24999999999999999999 100000000000000000000
  else Rat.divInt 1 4

def nearbyObserve (state : Fin 4) : Bool := decide (2 ≤ state.val)

def nearbyFlux (_ : Fin 1) (_ finish : Fin 4) : Nat := finish.val % 2

theorem nearby_weights_positive (action : Fin 1) (start finish : Fin 4) :
    0 < nearbyWeights action start finish := by
  fin_cases start <;> fin_cases finish <;> norm_num [nearbyWeights, Rat.divInt_eq_div, Fin.coe_ofNat_eq_mod]

theorem nearby_weights_nonnegative (action : Fin 1) (start finish : Fin 4) :
    0 ≤ nearbyWeights action start finish := (nearby_weights_positive action start finish).le

theorem nearby_weights_normalized (action : Fin 1) (start : Fin 4) :
    ∑ finish : Fin 4, nearbyWeights action start finish = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases start <;> norm_num [nearbyWeights, Rat.divInt_eq_div, Fin.coe_ofNat_eq_mod]

theorem nearby_marginal_probabilities (action : Fin 1) (start : Fin 4) :
    (∑ finish : Fin 4 with nearbyObserve finish = true, nearbyWeights action start finish) = 1 / 2 ∧
      (∑ finish : Fin 4 with nearbyFlux action start finish = 1, nearbyWeights action start finish) = 1 / 2 := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases start <;> norm_num [nearbyWeights, Rat.divInt_eq_div, nearbyObserve, nearbyFlux, Fin.coe_ofNat_eq_mod]

theorem nearby_joint_true_one_probabilities :
    (∑ finish : Fin 4 with nearbyObserve finish = true ∧ nearbyFlux 0 0 finish = 1,
      nearbyWeights 0 0 finish) = 1 / 4 ∧
    (∑ finish : Fin 4 with nearbyObserve finish = true ∧ nearbyFlux 0 1 finish = 1,
      nearbyWeights 0 1 finish) = 1 / 4 + nearbyDelta := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [nearbyWeights, nearbyDelta, Rat.divInt_eq_div, nearbyObserve, nearbyFlux, Fin.coe_ofNat_eq_mod]

#guard checkProbabilityEquivalence nearbyWeights nearbyObserve 0 1
#guard checkFluxProbabilityRound nearbyWeights nearbyObserve nearbyFlux 0 0 1
#guard !(checkFluxProbabilityRound nearbyWeights nearbyObserve nearbyFlux 1 0 1)
#guard !(checkFluxProbabilityEquivalence nearbyWeights nearbyObserve nearbyFlux 0 1)
#guard checkFluxProbabilityEquivalence nearbyWeights nearbyObserve nearbyFlux 2 3

end VerifiedIdent.Examples.FluxProbabilityDecision
