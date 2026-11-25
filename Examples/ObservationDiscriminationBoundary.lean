import Examples.ObservationDiscrimination

namespace GCT.Examples.ObservationDiscriminationBoundary

open GCT.Branching GCT.Entropy
open GCT.Examples.ObservationDiscrimination
  (independentPairObservedLaw equalPairEvent independent_pair_equal_probability sixteen_pair_midpoint_error_bounds)
open scoped BigOperators

abbrev PairBatch (count : ℕ) := Fin count → (Bool × Bool)

def repeatPair (count : ℕ) (reading : Bool × Bool) : PairBatch count := fun _ => reading

noncomputable def copiedPairBatch (population : Distribution (Finset.univ : Finset (Bool × Bool)))
    (count : ℕ) : Distribution (Finset.univ : Finset (PairBatch count)) := by
  classical
  exact pushforwardDistribution population (repeatPair count) Finset.univ (fun _ _ => Finset.mem_univ _)

theorem copied_pair_coordinate_law (population : Distribution (Finset.univ : Finset (Bool × Bool)))
    {count : ℕ} (index : Fin count) :
    pushforwardDistribution (copiedPairBatch population count) (fun batch => batch index) Finset.univ
      (fun _ _ => Finset.mem_univ _) = population := by
  classical
  apply distribution_eq_of_mass
  funext reading
  change readingProbability (copiedPairBatch population count) (fun batch => batch index) reading =
    population.mass reading
  rw [copiedPairBatch, reading_probability_pushforward]
  simp [readingProbability, Function.comp_apply, repeatPair, Finset.sum_filter]

private theorem copied_pair_event_probability (population : Distribution (Finset.univ : Finset (Bool × Bool)))
    (count : ℕ) (event : PairBatch count → Prop) :
    predicateProbability (copiedPairBatch population count) event =
      predicateProbability population (event ∘ repeatPair count) := by
  classical
  simp only [predicate_probability_eq_sum_ite]
  simpa only [copiedPairBatch, pushforwardDistribution, Function.comp_apply, mul_ite, mul_one, mul_zero] using
    (sum_weighted_by_reading population (repeatPair count) (fun batch => if event batch then (1 : ℝ) else 0)
      Finset.univ (fun _ _ => Finset.mem_univ _)).symm

private theorem repeated_pair_frequency (event : Bool × Bool → Prop)
    (count : ℕ) (positive : 0 < count) (reading : Bool × Bool) :
    eventFrequency event (repeatPair count reading) = eventIndicator event reading := by
  have countNonzero : (count : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  change (∑ _ : Fin count, eventIndicator event reading) / (count : ℝ) = eventIndicator event reading
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ countNonzero

private theorem repeated_pair_midpoint_iff (event : Bool × Bool → Prop)
    (count : ℕ) (positive : 0 < count) (reading : Bool × Bool) :
    ChoosesHigherAtMidpoint event (1 / 2) 1 (repeatPair count reading) ↔ event reading := by
  classical
  unfold ChoosesHigherAtMidpoint
  rw [repeated_pair_frequency event count positive]
  by_cases occurs : event reading <;> norm_num [eventIndicator, occurs]

theorem copied_pair_midpoint_false_positive_eq_half
    (count : ℕ) (positive : 0 < count) :
    predicateProbability (copiedPairBatch independentPairObservedLaw count)
      (ChoosesHigherAtMidpoint equalPairEvent (1 / 2) 1) = 1 / 2 := by
  rw [copied_pair_event_probability]
  have sameEvent : ChoosesHigherAtMidpoint equalPairEvent (1 / 2) 1 ∘ repeatPair count = equalPairEvent := by
    funext reading
    exact propext (repeated_pair_midpoint_iff equalPairEvent count positive reading)
  rw [sameEvent, independent_pair_equal_probability]

theorem sixteen_pair_false_positive_strict_contrast :
    predicateProbability (independentSamples independentPairObservedLaw 16)
      (ChoosesHigherAtMidpoint equalPairEvent (1 / 2) 1) <
    predicateProbability (copiedPairBatch independentPairObservedLaw 16)
      (ChoosesHigherAtMidpoint equalPairEvent (1 / 2) 1) := by
  rw [copied_pair_midpoint_false_positive_eq_half 16 (by decide)]
  exact sixteen_pair_midpoint_error_bounds.1.trans_lt (by norm_num)

end GCT.Examples.ObservationDiscriminationBoundary
