import VerifiedIdent.Entropy.PredicateProbability
import VerifiedIdent.Entropy.SampleMean

namespace VerifiedIdent.Entropy

open scoped BigOperators

noncomputable def eventIndicator {Outcome : Type u} (event : Outcome → Prop) (outcome : Outcome) : ℝ := by
  classical
  exact if event outcome then 1 else 0

/-- The fraction of observations in a sample that satisfy the event. -/
noncomputable def eventFrequency {Outcome : Type u} (event : Outcome → Prop) {count : ℕ}
    (sample : Fin count → Outcome) : ℝ :=
  sampleMean (eventIndicator event) sample

theorem expectation_event_indicator_eq_probability {Outcome : Type u} {outcomes : Finset Outcome}
    (population : Distribution outcomes) (event : Outcome → Prop) :
    expectation population (eventIndicator event) = predicateProbability population event := by
  classical
  rw [predicate_probability_eq_sum_ite, expectation]
  apply Finset.sum_congr rfl
  intro outcome _
  by_cases occurs : event outcome <;> simp [eventIndicator, occurs]

/-- The centered second moment of a score taking only zero and one. -/
theorem expectation_indicator_centered_square {Outcome : Type u} {outcomes : Finset Outcome}
    (population : Distribution outcomes) (score : Outcome → ℝ)
    (indicator : ∀ outcome, score outcome = 0 ∨ score outcome = 1) :
    let mean := expectation population score
    expectation population (fun outcome => (score outcome - mean) ^ 2) = mean * (1 - mean) := by
  let mean := expectation population score
  have weighted (outcome : Outcome) :
      population.mass outcome * (score outcome - mean) ^ 2 =
        (1 - 2 * mean) * (population.mass outcome * score outcome) + population.mass outcome * mean ^ 2 := by
    rcases indicator outcome with value | value <;> rw [value] <;> ring
  change (∑ outcome ∈ outcomes, population.mass outcome * (score outcome - mean) ^ 2) = mean * (1 - mean)
  simp_rw [weighted]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, population.normalized, one_mul]
  change (1 - 2 * mean) * mean + mean ^ 2 = _
  ring

/-- The event frequency has centered second moment `p * (1 - p) / count` under independent draws. -/
theorem expectation_independent_event_frequency_centered_square {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (event : Outcome → Prop)
    (count : ℕ) (positive : 0 < count) :
    expectation (independentSamples population count)
      (fun sample => (eventFrequency event sample - predicateProbability population event) ^ 2) =
      predicateProbability population event * (1 - predicateProbability population event) / (count : ℝ) := by
  have indicator (outcome : Outcome) : eventIndicator event outcome = 0 ∨ eventIndicator event outcome = 1 := by
    classical
    by_cases occurs : event outcome <;> simp [eventIndicator, occurs]
  have bernoulli := expectation_indicator_centered_square population (eventIndicator event) indicator
  have variance := expectation_independent_sample_mean_centered_square population count positive (eventIndicator event)
  dsimp only at bernoulli
  rw [bernoulli, expectation_event_indicator_eq_probability] at variance
  exact variance

end VerifiedIdent.Entropy
