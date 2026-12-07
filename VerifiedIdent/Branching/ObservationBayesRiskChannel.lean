import VerifiedIdent.Branching.JointObservationLaw
import VerifiedIdent.Branching.ObservationBayesRiskCoarsening
import VerifiedIdent.Branching.ObservationBayesRiskLoss

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Input : Type u} {Output : Type v} {inputs : Finset Input} {outputs : Finset Output}

/-- No output receives positive channel mass from inputs that strictly favor opposite laws. -/
def NoOppositeLikelihoodInChannel (first second : Distribution inputs)
    (channel : Input → Distribution outputs) : Prop :=
  ∀ output ∈ outputs, ∀ left ∈ inputs, ∀ right ∈ inputs,
    first.mass left < second.mass left → second.mass right < first.mass right →
    0 < (channel left).mass output → ¬ 0 < (channel right).mass output

/-- The positive input mass difference delivered to a given output by a shared channel. -/
noncomputable def channelLikelihoodExcess (first second : Distribution inputs)
    (channel : Input → Distribution outputs) (output : Output) : ℝ :=
  ∑ input ∈ inputs, max (first.mass input - second.mass input) 0 * (channel input).mass output

private theorem joint_mass_lt_iff (first second : Distribution inputs) (channel : Input → Distribution outputs)
    (input : Input) (output : Output) (included : output ∈ outputs) :
    (jointObservationLaw first channel).mass (input, output) < (jointObservationLaw second channel).mass (input, output) ↔
      first.mass input < second.mass input ∧ 0 < (channel input).mass output := by
  change first.mass input * (channel input).mass output < second.mass input * (channel input).mass output ↔ _
  rcases ((channel input).nonnegative output included).eq_or_lt with zero | positive
  · simp [← zero]
  · simp only [mul_lt_mul_right positive, positive, and_true]

private theorem no_opposite_likelihood_in_joint_iff (first second : Distribution inputs)
    (channel : Input → Distribution outputs) :
    NoOppositeLikelihoodInFiber (jointObservationLaw first channel) (jointObservationLaw second channel) Prod.snd ↔
      NoOppositeLikelihoodInChannel first second channel := by
  constructor
  · intro noOpposite output included left leftIncluded right rightIncluded leftStrict rightStrict leftPositive rightPositive
    exact noOpposite (left, output) (Finset.mem_product.mpr ⟨leftIncluded, included⟩)
      (right, output) (Finset.mem_product.mpr ⟨rightIncluded, included⟩) rfl
      ((joint_mass_lt_iff first second channel left output included).mpr ⟨leftStrict, leftPositive⟩)
      ((joint_mass_lt_iff second first channel right output included).mpr ⟨rightStrict, rightPositive⟩)
  · intro noOpposite
    rintro ⟨left, output⟩ leftIncluded ⟨right, otherOutput⟩ rightIncluded same leftStrict rightStrict
    change output = otherOutput at same
    subst otherOutput
    obtain ⟨leftIncluded, included⟩ := Finset.mem_product.mp leftIncluded
    have rightIncluded := (Finset.mem_product.mp rightIncluded).1
    obtain ⟨leftStrict, leftPositive⟩ := (joint_mass_lt_iff first second channel left output included).mp leftStrict
    obtain ⟨rightStrict, rightPositive⟩ := (joint_mass_lt_iff second first channel right output included).mp rightStrict
    exact noOpposite output included left leftIncluded right rightIncluded leftStrict rightStrict leftPositive rightPositive

theorem total_variation_mixture_le (first second : Distribution inputs) (channel : Input → Distribution outputs) :
    totalVariation (mixture first channel) (mixture second channel) ≤ totalVariation first second := by
  classical
  have bound := total_variation_pushforward_le (jointObservationLaw first channel) (jointObservationLaw second channel)
    Prod.snd outputs (fun _ included => (Finset.mem_product.mp included).2)
  rw [total_variation_pushforward_joint_observation_law_snd_eq_mixture,
    total_variation_joint_observation_law_eq] at bound
  exact bound

theorem total_variation_mixture_eq_iff_no_opposite_likelihood (first second : Distribution inputs)
    (channel : Input → Distribution outputs) :
    totalVariation (mixture first channel) (mixture second channel) = totalVariation first second ↔
      NoOppositeLikelihoodInChannel first second channel := by
  classical
  have criterion := total_variation_pushforward_eq_iff_no_opposite_likelihood
    (jointObservationLaw first channel) (jointObservationLaw second channel) Prod.snd outputs
    (fun _ included => (Finset.mem_product.mp included).2)
  rw [total_variation_pushforward_joint_observation_law_snd_eq_mixture,
    total_variation_joint_observation_law_eq, no_opposite_likelihood_in_joint_iff] at criterion
  exact criterion

theorem optimal_likelihood_decision_error_le_mixture (first second : Distribution inputs)
    (channel : Input → Distribution outputs) :
    averageDecisionError first second (likelihoodDecision first second) ≤
      averageDecisionError (mixture first channel) (mixture second channel)
        (likelihoodDecision (mixture first channel) (mixture second channel)) := by
  simp only [optimal_likelihood_decision_error_eq]
  linarith only [total_variation_mixture_le first second channel]

theorem optimal_likelihood_decision_error_mixture_eq_iff_no_opposite_likelihood
    (first second : Distribution inputs) (channel : Input → Distribution outputs) :
    averageDecisionError (mixture first channel) (mixture second channel)
      (likelihoodDecision (mixture first channel) (mixture second channel)) =
      averageDecisionError first second (likelihoodDecision first second) ↔
        NoOppositeLikelihoodInChannel first second channel := by
  simp only [optimal_likelihood_decision_error_eq, ← total_variation_mixture_eq_iff_no_opposite_likelihood]
  constructor <;> intro same <;> linarith only [same]

private theorem joint_fiber_excess_eq_channel_excess [DecidableEq Output] (first second : Distribution inputs)
    (channel : Input → Distribution outputs) (output : Output) (included : output ∈ outputs) :
    fiberLikelihoodExcess (jointObservationLaw first channel) (jointObservationLaw second channel) Prod.snd output =
      channelLikelihoodExcess first second channel output := by
  unfold fiberLikelihoodExcess channelLikelihoodExcess
  rw [sum_product_filter_snd inputs outputs output included]
  apply Finset.sum_congr rfl
  intro input _
  change max (first.mass input * (channel input).mass output - second.mass input * (channel input).mass output) 0 = _
  rw [← sub_mul, max_mul_of_nonneg _ _ ((channel input).nonnegative output included), zero_mul]

/-- The TV loss sums the smaller of the two opposing masses delivered at each output. -/
theorem total_variation_sub_mixture_eq_channel_excess (first second : Distribution inputs)
    (channel : Input → Distribution outputs) :
    totalVariation first second - totalVariation (mixture first channel) (mixture second channel) =
      ∑ output ∈ outputs, min (channelLikelihoodExcess first second channel output)
        (channelLikelihoodExcess second first channel output) := by
  classical
  have loss := total_variation_sub_pushforward_eq_fiber_excess
    (jointObservationLaw first channel) (jointObservationLaw second channel) Prod.snd outputs
    (fun _ included => (Finset.mem_product.mp included).2)
  rw [total_variation_joint_observation_law_eq, total_variation_pushforward_joint_observation_law_snd_eq_mixture] at loss
  refine loss.trans (Finset.sum_congr rfl fun output included => ?_)
  rw [joint_fiber_excess_eq_channel_excess first second channel output included,
    joint_fiber_excess_eq_channel_excess second first channel output included]

/-- The increase in the optimal equal-prior error is half the cancelled mass. -/
theorem optimal_likelihood_decision_error_mixture_sub_eq_channel_excess
    (first second : Distribution inputs) (channel : Input → Distribution outputs) :
    averageDecisionError (mixture first channel) (mixture second channel)
      (likelihoodDecision (mixture first channel) (mixture second channel)) -
      averageDecisionError first second (likelihoodDecision first second) =
    (∑ output ∈ outputs, min (channelLikelihoodExcess first second channel output)
      (channelLikelihoodExcess second first channel output)) / 2 := by
  simp only [optimal_likelihood_decision_error_eq]
  rw [← total_variation_sub_mixture_eq_channel_excess first second channel]
  ring

end VerifiedIdent.Branching
