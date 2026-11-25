import GCT.Branching.ObservationBayesRiskChannel
import Examples.ObservationBayesRisk

namespace GCT.Examples.PairedObservationBayesRiskChannel

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.ObservationBayesRisk (independent_pair_mass repeated_pair_mass)
open GCT.Examples.ObservationDiscrimination (independentPairObservedLaw repeatedPairObservedLaw equalPairEvent)
open scoped BigOperators

def equalityFlag (pair : Bool × Bool) : Bool := pair.1 == pair.2

private theorem equality_flag_eq_true (pair : Bool × Bool) :
    equalityFlag pair = true ↔ equalPairEvent pair := by
  rcases pair with ⟨first, second⟩
  cases first <;> cases second <;> simp [equalityFlag, equalPairEvent, pairEqual]

/-- The output records the equality flag followed by an independent fair bit. -/
noncomputable def equalityFlagFairNuisanceKernel (pair : Bool × Bool) :
    Distribution (Finset.univ : Finset (Bool × Bool)) where
  mass output := if output.1 = equalityFlag pair then 1 / 2 else 0
  nonnegative output _ := by split <;> norm_num
  normalized := by
    change (∑ output : Bool × Bool, if output.1 = equalityFlag pair then 1 / 2 else (0 : ℝ)) = 1
    cases equalityFlag pair <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem equality_flag_fair_nuisance_mass (pair : Bool × Bool) (bit : Bool) :
    (equalityFlagFairNuisanceKernel pair).mass (equalityFlag pair, bit) = 1 / 2 := by
  simp [equalityFlagFairNuisanceKernel]

private theorem equality_flag_kernel_mass_pos (pair output : Bool × Bool) :
    0 < (equalityFlagFairNuisanceKernel pair).mass output ↔ output.1 = equalityFlag pair := by
  by_cases label : output.1 = equalityFlag pair <;> norm_num [equalityFlagFairNuisanceKernel, label]

private theorem pair_favors_repeated_iff (pair : Bool × Bool) :
    independentPairObservedLaw.mass pair < repeatedPairObservedLaw.mass pair ↔ equalityFlag pair = true := by
  rw [independent_pair_mass, repeated_pair_mass, equality_flag_eq_true]
  by_cases equal : equalPairEvent pair <;> norm_num [eventIndicator, equal]

private theorem single_pair_total_variation :
    totalVariation independentPairObservedLaw repeatedPairObservedLaw = 1 / 2 := by
  rw [total_variation_eq_one_sub_sum_min_mass]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, independent_pair_mass, repeated_pair_mass,
    eventIndicator, equalPairEvent, pairEqual, min_def]

theorem single_pair_optimal_risk :
    averageDecisionError independentPairObservedLaw repeatedPairObservedLaw
      (likelihoodDecision independentPairObservedLaw repeatedPairObservedLaw) = 1 / 4 := by
  rw [optimal_likelihood_decision_error_eq, single_pair_total_variation]
  norm_num

theorem equality_flag_fair_nuisance_no_opposite_likelihood :
    NoOppositeLikelihoodInChannel independentPairObservedLaw repeatedPairObservedLaw
      equalityFlagFairNuisanceKernel := by
  intro output _ left _ right _ leftPrefersRepeated rightPrefersIndependent leftPositive rightPositive
  have sameFlag := ((equality_flag_kernel_mass_pos left output).mp leftPositive).symm.trans
    ((equality_flag_kernel_mass_pos right output).mp rightPositive)
  have rightTrue : equalityFlag right = true :=
    sameFlag.symm.trans ((pair_favors_repeated_iff left).mp leftPrefersRepeated)
  exact lt_asymm rightPrefersIndependent ((pair_favors_repeated_iff right).mpr rightTrue)

theorem equality_flag_fair_nuisance_optimal_risk :
    let first := mixture independentPairObservedLaw equalityFlagFairNuisanceKernel
    let second := mixture repeatedPairObservedLaw equalityFlagFairNuisanceKernel
    averageDecisionError first second (likelihoodDecision first second) = 1 / 4 := by
  exact ((optimal_likelihood_decision_error_mixture_eq_iff_no_opposite_likelihood
    independentPairObservedLaw repeatedPairObservedLaw equalityFlagFairNuisanceKernel).mpr
      equality_flag_fair_nuisance_no_opposite_likelihood).trans single_pair_optimal_risk

theorem equality_flag_point_kernel_observed_law
    (law : Distribution (Finset.univ : Finset (Bool × Bool))) :
    mixture law (fun pair => pointDistribution (equalityFlag pair)) = observedLaw law equalityFlag := by
  apply distribution_eq_of_mass
  funext bit
  change (∑ pair, law.mass pair * (pointDistribution (equalityFlag pair)).mass bit) =
    ∑ pair ∈ Finset.univ with equalityFlag pair = bit, law.mass pair
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro pair _
  by_cases label : equalityFlag pair = bit
  · simp [label]
  · simp [label, point_distribution_mass_of_ne _ _ (Ne.symm label)]

end GCT.Examples.PairedObservationBayesRiskChannel
