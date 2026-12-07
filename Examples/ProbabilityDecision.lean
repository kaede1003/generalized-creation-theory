import VerifiedIdent.Branching.ProbabilityDecision
import Examples.ProbabilityRefinement

namespace VerifiedIdent.Examples.ProbabilityDecision

open VerifiedIdent.Branching
open scoped BigOperators

private def sevenWeight {Scalar : Type} (zero half whole : Scalar) (start finish : Fin 7) : Scalar :=
  if start.val = 0 then if finish.val = 2 ∨ finish.val = 3 then half else zero
  else if start.val = 1 then if finish.val = 4 then whole else zero
  else if start.val = 2 then if finish.val = 5 then whole else zero
  else if start.val = 3 then if finish.val = 6 then whole else zero
  else if start.val = 4 then if finish.val = 5 ∨ finish.val = 6 then half else zero
  else if start.val = 5 then if finish.val = 5 then whole else zero
  else if finish.val = 6 then whole else zero

def sevenWeights (_ : Fin 1) (start finish : Fin 7) : ℚ :=
  sevenWeight (Rat.divInt 0 1) (Rat.divInt 1 2) (Rat.divInt 1 1) start finish

def sevenObserve (state : Fin 7) : Nat :=
  if state.val ≤ 1 then 0 else if state.val ≤ 4 then 1 else if state.val = 5 then 2 else 3

theorem seven_observe_agrees (state : Fin 7) : sevenObserve state = (ProbabilityRefinement.observe state).val := by
  unfold sevenObserve ProbabilityRefinement.observe
  split_ifs <;> rfl

theorem seven_weight_cast_agrees (action : Fin 1) (start finish : Fin 7) :
    (sevenWeights action start finish : ℝ) = (ProbabilityRefinement.transition () start).mass finish := by
  change ((sevenWeights action start finish : ℚ) : ℝ) = sevenWeight (0 : ℝ) (1 / 2) 1 start finish
  unfold sevenWeights
  unfold sevenWeight
  split_ifs <;> norm_num [Rat.divInt_eq_div]

theorem seven_weights_nonnegative (action : Fin 1) (start finish : Fin 7) : 0 ≤ sevenWeights action start finish := by
  have nonnegative : (0 : ℝ) ≤ sevenWeights action start finish := by
    rw [seven_weight_cast_agrees]
    exact (ProbabilityRefinement.transition () start).nonnegative finish (Finset.mem_univ finish)
  exact_mod_cast nonnegative

theorem seven_weights_normalized (action : Fin 1) (start : Fin 7) :
    ∑ finish : Fin 7, sevenWeights action start finish = 1 := by
  have normalized : (∑ finish : Fin 7, (sevenWeights action start finish : ℝ)) = 1 := by
    simp only [seven_weight_cast_agrees]
    exact (ProbabilityRefinement.transition () start).normalized
  exact_mod_cast normalized

theorem seven_rational_kernel_matches_transition (action : Fin 1) (start finish : Fin 7) :
    (rationalKernel sevenWeights seven_weights_nonnegative seven_weights_normalized action start).mass finish =
      (ProbabilityRefinement.transition () start).mass finish :=
  seven_weight_cast_agrees action start finish

def fairWeights (_ : Fin 1) (start finish : Fin 4) : ℚ :=
  if start.val % 2 = finish.val % 2 then Rat.divInt 1 2 else Rat.divInt 0 1

def fairObserve (state : Fin 4) : Nat := state.val / 2

theorem fair_weights_nonnegative (action : Fin 1) (start finish : Fin 4) : 0 ≤ fairWeights action start finish := by
  unfold fairWeights
  split <;> norm_num [Rat.divInt_eq_div]

theorem fair_weights_normalized (action : Fin 1) (start : Fin 4) :
    ∑ finish : Fin 4, fairWeights action start finish = 1 := by
  fin_cases start <;> norm_num [Fin.sum_univ_succ, fairWeights, Fin.coe_ofNat_eq_mod, Rat.divInt_eq_div]

#guard checkProbabilityRound sevenWeights sevenObserve 0 0 1
#guard checkProbabilityRound sevenWeights sevenObserve 1 0 1
#guard !(checkProbabilityRound sevenWeights sevenObserve 2 0 1)
#guard !(checkProbabilityEquivalence sevenWeights sevenObserve 0 1)

#guard checkProbabilityEquivalence fairWeights fairObserve 0 1
#guard !(checkProbabilityEquivalence fairWeights fairObserve 0 2)

end VerifiedIdent.Examples.ProbabilityDecision
