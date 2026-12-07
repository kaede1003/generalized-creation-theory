import VerifiedIdent.Branching.ObservationBayesRiskChannel
import VerifiedIdent.Entropy.MixtureVariation
import VerifiedIdent.Entropy.SignedDifference

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Input : Type u} {Output : Type v} {inputs : Finset Input} {outputs : Finset Output}

/-- The Dobrushin coefficient is the greatest total variation between two channel rows. -/
noncomputable def channelContractionCoefficient (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) : ℝ :=
  (inputs ×ˢ inputs).sup' (nonempty.product nonempty) fun pair =>
    totalVariation (channel pair.1) (channel pair.2)

theorem channel_contraction_coefficient_le_iff (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) (bound : ℝ) :
    channelContractionCoefficient channel nonempty ≤ bound ↔
      ∀ x ∈ inputs, ∀ z ∈ inputs, totalVariation (channel x) (channel z) ≤ bound := by
  rw [channelContractionCoefficient, Finset.sup'_le_iff]
  constructor
  · intro rows x xListed z zListed
    exact rows (x, z) (Finset.mem_product.mpr ⟨xListed, zListed⟩)
  · rintro rows ⟨x, z⟩ listed
    obtain ⟨xListed, zListed⟩ := Finset.mem_product.mp listed
    exact rows x xListed z zListed

theorem row_total_variation_le_channel_contraction_coefficient (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) {x z : Input} (xListed : x ∈ inputs) (zListed : z ∈ inputs) :
    totalVariation (channel x) (channel z) ≤ channelContractionCoefficient channel nonempty :=
  (channel_contraction_coefficient_le_iff channel nonempty _).mp le_rfl x xListed z zListed

theorem channel_contraction_coefficient_nonnegative (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) : 0 ≤ channelContractionCoefficient channel nonempty := by
  obtain ⟨x, listed⟩ := nonempty
  simpa only [total_variation_self] using
    row_total_variation_le_channel_contraction_coefficient channel ⟨x, listed⟩ listed listed

private theorem total_variation_le_one {Carrier : Finset Output}
    (first second : Distribution Carrier) : totalVariation first second ≤ 1 := by
  rw [total_variation_eq_one_sub_sum_min_mass]
  exact sub_le_self _ (Finset.sum_nonneg fun y listed =>
    le_min (first.nonnegative y listed) (second.nonnegative y listed))

theorem channel_contraction_coefficient_le_one (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) : channelContractionCoefficient channel nonempty ≤ 1 :=
  (channel_contraction_coefficient_le_iff channel nonempty 1).mpr fun x _ z _ =>
    total_variation_le_one (channel x) (channel z)

private theorem total_variation_lt_one_iff_overlap (first second : Distribution outputs) :
    totalVariation first second < 1 ↔ ∃ y ∈ outputs, 0 < first.mass y ∧ 0 < second.mass y := by
  rw [total_variation_eq_one_sub_sum_min_mass, sub_lt_self_iff]
  have nonnegative (y : Output) (listed : y ∈ outputs) : 0 ≤ min (first.mass y) (second.mass y) :=
    le_min (first.nonnegative y listed) (second.nonnegative y listed)
  constructor
  · intro positive
    by_contra noOverlap
    apply (ne_of_gt positive) (Finset.sum_eq_zero fun y listed => ?_)
    exact le_antisymm (le_of_not_gt fun both => noOverlap ⟨y, listed, lt_min_iff.mp both⟩)
      (nonnegative y listed)
  · rintro ⟨y, listed, firstPositive, secondPositive⟩
    exact (lt_min firstPositive secondPositive).trans_le (Finset.single_le_sum nonnegative listed)

/-- Strict contraction holds exactly when every two channel rows share a positive output. -/
theorem channel_contraction_coefficient_lt_one_iff (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) : channelContractionCoefficient channel nonempty < 1 ↔
      ∀ x ∈ inputs, ∀ z ∈ inputs, ∃ y ∈ outputs, 0 < (channel x).mass y ∧ 0 < (channel z).mass y := by
  rw [channelContractionCoefficient, Finset.sup'_lt_iff]
  constructor
  · intro rows x xListed z zListed
    exact (total_variation_lt_one_iff_overlap _ _).mp
      (rows (x, z) (Finset.mem_product.mpr ⟨xListed, zListed⟩))
  · rintro rows ⟨x, z⟩ listed
    obtain ⟨xListed, zListed⟩ := Finset.mem_product.mp listed
    exact (total_variation_lt_one_iff_overlap _ _).mpr (rows x xListed z zListed)

private noncomputable def pointLawOn (x : Input) (listed : x ∈ inputs) : Distribution inputs := by
  classical
  exact {
    mass := fun state => if state = x then 1 else 0
    nonnegative := fun state _ => by split <;> norm_num
    normalized := by simp [listed] }

private theorem mixture_point_law_on (channel : Input → Distribution outputs)
    (x : Input) (listed : x ∈ inputs) : mixture (pointLawOn x listed) channel = channel x := by
  classical
  apply distribution_eq_of_mass
  funext y
  change (∑ state ∈ inputs, (if state = x then 1 else 0) * (channel state).mass y) = _
  simp [ite_mul, listed]

private theorem point_laws_total_variation_eq_one {x z : Input} (xListed : x ∈ inputs)
    (zListed : z ∈ inputs) (distinct : x ≠ z) :
    totalVariation (pointLawOn x xListed) (pointLawOn z zListed) = 1 := by
  classical
  rw [total_variation_eq_one_sub_sum_min_mass]
  have overlapZero : (∑ state ∈ inputs,
      min ((pointLawOn x xListed).mass state) ((pointLawOn z zListed).mass state)) = 0 := by
    apply Finset.sum_eq_zero
    intro state listed
    by_cases same : state = x
    · subst state
      simp [pointLawOn, distinct]
    · have zero : (pointLawOn x xListed).mass state = 0 := by simp [pointLawOn, same]
      rw [zero, min_eq_left ((pointLawOn z zListed).nonnegative state listed)]
  rw [overlapZero, sub_zero]

/-- A positive coefficient is achieved by two distinct point input laws. -/
theorem channel_contraction_coefficient_attained (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) (positive : 0 < channelContractionCoefficient channel nonempty) :
    ∃ first second : Distribution inputs, totalVariation first second = 1 ∧
      totalVariation (mixture first channel) (mixture second channel) =
        channelContractionCoefficient channel nonempty := by
  obtain ⟨⟨x, z⟩, listed, maximum⟩ := Finset.exists_mem_eq_sup' (nonempty.product nonempty)
    (fun pair => totalVariation (channel pair.1) (channel pair.2))
  change channelContractionCoefficient channel nonempty = totalVariation (channel x) (channel z) at maximum
  obtain ⟨xListed, zListed⟩ := Finset.mem_product.mp listed
  have distinct : x ≠ z := by
    intro equal
    subst z
    rw [maximum, total_variation_self] at positive
    exact (lt_irrefl 0) positive
  refine ⟨pointLawOn x xListed, pointLawOn z zListed,
    point_laws_total_variation_eq_one xListed zListed distinct, ?_⟩
  rw [mixture_point_law_on, mixture_point_law_on, maximum]

/-- A common channel bounds output total variation by its coefficient times input total variation. -/
theorem total_variation_mixture_le_contraction (first second : Distribution inputs)
    (channel : Input → Distribution outputs) (nonempty : inputs.Nonempty) :
    totalVariation (mixture first channel) (mixture second channel) ≤
      channelContractionCoefficient channel nonempty * totalVariation first second := by
  by_cases nonzero : ∃ x ∈ inputs, first.mass x - second.mass x ≠ 0
  · have zeroTotal : (∑ x ∈ inputs, (first.mass x - second.mass x)) = 0 := by
      rw [Finset.sum_sub_distrib, first.normalized, second.normalized, sub_self]
    obtain ⟨positivePart, negativePart, scalePositive, decomposition⟩ :=
      exists_distributions_difference_on_finset_of_sum_eq_zero inputs _ zeroTotal nonzero
    change 0 < totalVariation first second at scalePositive
    change ∀ x ∈ inputs, first.mass x - second.mass x =
      totalVariation first second * (positivePart.mass x - negativePart.mass x) at decomposition
    have outputDifference (y : Output) :
        (mixture first channel).mass y - (mixture second channel).mass y = totalVariation first second *
          ((mixture positivePart channel).mass y - (mixture negativePart channel).mass y) := by
      simp only [mixture, ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x listed => by rw [decomposition x listed, mul_assoc]
    calc
      _ = totalVariation first second * totalVariation (mixture positivePart channel)
          (mixture negativePart channel) := by
        change (∑ y ∈ outputs, |(mixture first channel).mass y - (mixture second channel).mass y|) / 2 =
          totalVariation first second *
            ((∑ y ∈ outputs, |(mixture positivePart channel).mass y - (mixture negativePart channel).mass y|) / 2)
        simp only [outputDifference, abs_mul, abs_of_nonneg scalePositive.le, ← Finset.mul_sum, mul_div_assoc]
      _ ≤ _ := by
        rw [mul_comm (channelContractionCoefficient channel nonempty)]
        exact mul_le_mul_of_nonneg_left (total_variation_mixtures_le_of_row_bound positivePart negativePart
          channel _ fun _ xListed _ zListed =>
            row_total_variation_le_channel_contraction_coefficient channel nonempty xListed zListed) scalePositive.le
  · push_neg at nonzero
    have mixtureEqual : mixture first channel = mixture second channel := by
      apply distribution_eq_of_mass
      funext y
      exact Finset.sum_congr rfl fun x listed => by rw [sub_eq_zero.mp (nonzero x listed)]
    rw [mixtureEqual, total_variation_self]
    exact mul_nonneg (channel_contraction_coefficient_nonnegative channel nonempty)
      (total_variation_nonnegative first second)

theorem channel_contraction_coefficient_isLeast (channel : Input → Distribution outputs)
    (nonempty : inputs.Nonempty) :
    IsLeast {bound : ℝ | 0 ≤ bound ∧ ∀ first second : Distribution inputs,
      totalVariation (mixture first channel) (mixture second channel) ≤ bound * totalVariation first second}
      (channelContractionCoefficient channel nonempty) := by
  refine ⟨⟨channel_contraction_coefficient_nonnegative channel nonempty, fun first second =>
    total_variation_mixture_le_contraction first second channel nonempty⟩, ?_⟩
  rintro bound ⟨nonnegative, upper⟩
  rcases eq_or_lt_of_le (channel_contraction_coefficient_nonnegative channel nonempty) with zero | positive
  · rwa [← zero]
  · obtain ⟨first, second, inputDistance, outputDistance⟩ :=
      channel_contraction_coefficient_attained channel nonempty positive
    simpa only [inputDistance, outputDistance, mul_one] using upper first second

theorem optimal_likelihood_decision_error_mixture_ge_contraction (first second : Distribution inputs)
    (channel : Input → Distribution outputs) (nonempty : inputs.Nonempty) :
    (1 - channelContractionCoefficient channel nonempty * totalVariation first second) / 2 ≤
      averageDecisionError (mixture first channel) (mixture second channel)
        (likelihoodDecision (mixture first channel) (mixture second channel)) := by
  rw [optimal_likelihood_decision_error_eq]
  linarith only [total_variation_mixture_le_contraction first second channel nonempty]

end VerifiedIdent.Branching
