import VerifiedIdent.Branching.ObservationLaw
import VerifiedIdent.Entropy.EventSampling
import VerifiedIdent.Entropy.FiniteChebyshev

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy

noncomputable def observedLaw {branches : Finset Branch} [Fintype Readout] [DecidableEq Readout]
    (weights : Distribution branches) (observe : Branch → Readout) : Distribution (Finset.univ : Finset Readout) :=
  pushforwardDistribution weights observe Finset.univ (fun _ _ => Finset.mem_univ _)

theorem predicate_probability_observed_law {branches : Finset Branch} [Fintype Readout] [DecidableEq Readout]
    (weights : Distribution branches) (observe : Branch → Readout) (event : Finset Readout) :
    predicateProbability (observedLaw weights observe) (fun value => value ∈ event) =
      eventProbability weights observe event := by
  classical
  rw [event_probability_eq_sum, predicateProbability]
  apply Finset.sum_congr
  · ext value
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro value _
    rfl

theorem observed_laws_eq_iff_event_probabilities_agree
    {firstBranches : Finset First} {secondBranches : Finset Second} [Fintype Readout] [DecidableEq Readout]
    (firstWeights : Distribution firstBranches) (firstRead : First → Readout)
    (secondWeights : Distribution secondBranches) (secondRead : Second → Readout) :
    observedLaw firstWeights firstRead = observedLaw secondWeights secondRead ↔
      ∀ event, eventProbability firstWeights firstRead event = eventProbability secondWeights secondRead event := by
  rw [event_probabilities_agree_iff]
  exact ⟨fun same value => congrArg (fun law => law.mass value) same,
    fun sameMass => distribution_eq_of_mass (funext sameMass)⟩

/-- Choose the higher-probability candidate when the observed frequency reaches the midpoint. -/
def ChoosesHigherAtMidpoint (event : Outcome → Prop) (p q : ℝ) {count : ℕ}
    (sample : Fin count → Outcome) : Prop :=
  (p + q) / 2 ≤ eventFrequency event sample

private theorem predicate_probability_event_frequency_deviation_le {Outcome : Type u} [Fintype Outcome]
    (law : Distribution (Finset.univ : Finset Outcome)) (event : Outcome → Prop)
    (count : ℕ) (positive : 0 < count) (gap : ℝ) (gapPositive : 0 < gap) :
    let p := predicateProbability law event
    predicateProbability (independentSamples law count) (fun sample => gap / 2 ≤ |eventFrequency event sample - p|) ≤
      4 * p * (1 - p) / ((count : ℝ) * gap ^ 2) := by
  let p := predicateProbability law event
  have countNonzero : (count : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have halfPositive : 0 < gap / 2 := half_pos gapPositive
  change predicateProbability (independentSamples law count)
    (fun sample => gap / 2 ≤ |eventFrequency event sample - p|) ≤ _
  calc
    _ ≤ expectation (independentSamples law count) (fun sample => (eventFrequency event sample - p) ^ 2) /
        (gap / 2) ^ 2 :=
      predicate_probability_abs_ge_le_centered_square_div _ (eventFrequency event) p _ halfPositive
    _ = _ := by
      rw [expectation_independent_event_frequency_centered_square law event count positive]
      change (p * (1 - p) / (count : ℝ)) / (gap / 2) ^ 2 = _
      field_simp [countNonzero, gapPositive.ne']
      ring

/-- Under independent repetition, a fixed separating event gives two midpoint error bounds. -/
theorem event_midpoint_error_bounds {Outcome : Type u} [Fintype Outcome]
    (lower higher : Distribution (Finset.univ : Finset Outcome)) (event : Outcome → Prop)
    (ordered : predicateProbability lower event < predicateProbability higher event)
    (count : ℕ) (positive : 0 < count) :
    let p := predicateProbability lower event
    let q := predicateProbability higher event
    predicateProbability (independentSamples lower count) (ChoosesHigherAtMidpoint event p q) ≤
      4 * p * (1 - p) / ((count : ℝ) * (q - p) ^ 2) ∧
    predicateProbability (independentSamples higher count) (fun sample => ¬ ChoosesHigherAtMidpoint event p q sample) ≤
      4 * q * (1 - q) / ((count : ℝ) * (q - p) ^ 2) := by
  let p := predicateProbability lower event
  let q := predicateProbability higher event
  have gapPositive : 0 < q - p := sub_pos.mpr ordered
  constructor
  · refine (predicate_probability_mono _ _ _ ?_).trans
      (predicate_probability_event_frequency_deviation_le lower event count positive (q - p) gapPositive)
    intro sample choosesHigher
    change (p + q) / 2 ≤ eventFrequency event sample at choosesHigher
    have difference : (q - p) / 2 ≤ eventFrequency event sample - p := by linarith
    exact difference.trans (le_abs_self _)
  · refine (predicate_probability_mono _ _ _ ?_).trans
      (predicate_probability_event_frequency_deviation_le higher event count positive (q - p) gapPositive)
    intro sample choosesLower
    change ¬ ((p + q) / 2 ≤ eventFrequency event sample) at choosesLower
    have difference : (q - p) / 2 ≤ -(eventFrequency event sample - q) := by
      linarith [lt_of_not_ge choosesLower]
    exact difference.trans (neg_le_abs _)

/-- When the observational laws agree, every randomized decision has its two errors sum to one. -/
theorem randomized_errors_sum_one_of_equal_observed_laws {Outcome : Type u} [Fintype Outcome]
    (lower higher : Distribution (Finset.univ : Finset Outcome)) (same : lower = higher) (count : ℕ)
    (decision : (Fin count → Outcome) → Distribution (Finset.univ : Finset Bool)) :
    (mixture (independentSamples lower count) decision).mass true +
      (mixture (independentSamples higher count) decision).mass false = 1 := by
  subst higher
  simpa only [Fintype.sum_bool] using (mixture (independentSamples lower count) decision).normalized

end VerifiedIdent.Branching
