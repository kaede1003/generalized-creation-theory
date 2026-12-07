import VerifiedIdent.Branching.ObservationLaw
import VerifiedIdent.Entropy.TotalVariation

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Input : Type u} {Output : Type v} {inputs : Finset Input} {outputs : Finset Output}

/-- Record both an input and the observation drawn from its channel row. -/
noncomputable def jointObservationLaw (law : Distribution inputs) (channel : Input → Distribution outputs) :
    Distribution (inputs ×ˢ outputs) where
  mass record := law.mass record.1 * (channel record.1).mass record.2
  nonnegative record included := by
    obtain ⟨inputListed, outputListed⟩ := Finset.mem_product.mp included
    exact mul_nonneg (law.nonnegative record.1 inputListed) ((channel record.1).nonnegative record.2 outputListed)
  normalized := by
    rw [Finset.sum_product, ← law.normalized]
    apply Finset.sum_congr rfl
    intro input _
    change (∑ output ∈ outputs, law.mass input * (channel input).mass output) = law.mass input
    rw [← Finset.mul_sum, (channel input).normalized, mul_one]

/-- Keeping the input preserves total variation when both laws use the same channel. -/
theorem total_variation_joint_observation_law_eq (first second : Distribution inputs)
    (channel : Input → Distribution outputs) :
    totalVariation (jointObservationLaw first channel) (jointObservationLaw second channel) =
      totalVariation first second := by
  unfold totalVariation
  apply congrArg (fun massSum : ℝ => massSum / 2)
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro input _
  calc
    _ = ∑ output ∈ outputs, |first.mass input - second.mass input| * (channel input).mass output := by
      apply Finset.sum_congr rfl
      intro output listed
      change |first.mass input * (channel input).mass output - second.mass input * (channel input).mass output| = _
      rw [← sub_mul, abs_mul, abs_of_nonneg ((channel input).nonnegative output listed)]
    _ = _ := by rw [← Finset.mul_sum, (channel input).normalized, mul_one]

theorem sum_product_filter_snd {Value : Type w} [AddCommMonoid Value] [DecidableEq Output]
    (inputs : Finset Input) (outputs : Finset Output) (output : Output) (listed : output ∈ outputs)
    (value : Input × Output → Value) :
    (∑ record ∈ (inputs ×ˢ outputs).filter (fun record => record.2 = output), value record) =
      ∑ input ∈ inputs, value (input, output) := by
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro input _
  rw [Finset.sum_eq_single_of_mem output listed]
  · simp
  · intro other _ different
    simp [different]

/-- The second coordinate has the mixture mass on the output carrier. -/
theorem pushforward_joint_observation_law_snd_mass_eq_mixture [DecidableEq Output]
    (law : Distribution inputs) (channel : Input → Distribution outputs) {output : Output} (listed : output ∈ outputs) :
    (pushforwardDistribution (jointObservationLaw law channel) Prod.snd outputs
      (fun _ included => (Finset.mem_product.mp included).2)).mass output = (mixture law channel).mass output :=
  sum_product_filter_snd inputs outputs output listed (fun record => law.mass record.1 * (channel record.1).mass record.2)

theorem pushforward_joint_observation_law_snd_eq_mixture [Fintype Output] [DecidableEq Output]
    (law : Distribution inputs) (channel : Input → Distribution (Finset.univ : Finset Output)) :
    pushforwardDistribution (jointObservationLaw law channel) Prod.snd Finset.univ
      (fun _ included => (Finset.mem_product.mp included).2) = mixture law channel :=
  distribution_eq_of_mass (funext fun output =>
    pushforward_joint_observation_law_snd_mass_eq_mixture law channel (Finset.mem_univ output))

theorem total_variation_pushforward_joint_observation_law_snd_eq_mixture [DecidableEq Output]
    (first second : Distribution inputs) (channel : Input → Distribution outputs) :
    totalVariation
      (pushforwardDistribution (jointObservationLaw first channel) Prod.snd outputs
        (fun _ included => (Finset.mem_product.mp included).2))
      (pushforwardDistribution (jointObservationLaw second channel) Prod.snd outputs
        (fun _ included => (Finset.mem_product.mp included).2)) =
      totalVariation (mixture first channel) (mixture second channel) := by
  unfold totalVariation
  apply congrArg (fun massSum : ℝ => massSum / 2)
  exact Finset.sum_congr rfl (fun _ listed => by
    rw [pushforward_joint_observation_law_snd_mass_eq_mixture first channel listed,
      pushforward_joint_observation_law_snd_mass_eq_mixture second channel listed])

end VerifiedIdent.Branching
