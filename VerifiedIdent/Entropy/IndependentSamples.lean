import VerifiedIdent.Entropy.Expectation

namespace VerifiedIdent.Entropy

open scoped BigOperators

/-- The law of a finite word of independent draws from one population. -/
noncomputable def independentSamples {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (count : ℕ) :
    Distribution (Finset.univ : Finset (Fin count → Outcome)) where
  mass sample := ∏ i, population.mass (sample i)
  nonnegative sample _ :=
    Finset.prod_nonneg fun i _ => population.nonnegative (sample i) (Finset.mem_univ _)
  normalized := by
    change (∑ sample : Fin count → Outcome, ∏ i, population.mass (sample i)) = 1
    rw [← Fintype.sum_pow, population.normalized, one_pow]

private theorem expectation_independent_samples_prod_coordinates {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (count : ℕ)
    (selected : Finset (Fin count)) (score : Fin count → Outcome → ℝ) :
    expectation (independentSamples population count) (fun sample => ∏ i ∈ selected, score i (sample i)) =
      ∏ i ∈ selected, expectation population (score i) := by
  let masked (i : Fin count) (outcome : Outcome) : ℝ := if i ∈ selected then score i outcome else 1
  have filtered (values : Fin count → ℝ) :
      (∏ i : Fin count, if i ∈ selected then values i else 1) = ∏ i ∈ selected, values i := by
    have carrier : Finset.univ.filter (fun i : Fin count => i ∈ selected) = selected := by
      ext i
      simp
    rw [← Finset.prod_filter, carrier]
  calc
    _ = ∑ sample : Fin count → Outcome, ∏ i, population.mass (sample i) * masked i (sample i) := by
      unfold expectation
      apply Finset.sum_congr rfl
      intro sample _
      rw [Finset.prod_mul_distrib, show (∏ i, masked i (sample i)) = ∏ i ∈ selected, score i (sample i)
        from filtered _]
      rfl
    _ = ∏ i, ∑ outcome : Outcome, population.mass outcome * masked i outcome :=
      (Fintype.prod_sum fun i outcome => population.mass outcome * masked i outcome).symm
    _ = _ := by
      have coordinate (i : Fin count) :
          (∑ outcome : Outcome, population.mass outcome * masked i outcome) =
            if i ∈ selected then expectation population (score i) else 1 := by
        by_cases included : i ∈ selected <;> simp [masked, included, expectation, population.normalized]
      simp only [coordinate]
      exact filtered _

theorem expectation_independent_sample_coordinate {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (count : ℕ)
    (score : Outcome → ℝ) (i : Fin count) :
    expectation (independentSamples population count) (fun sample => score (sample i)) =
      expectation population score := by
  simpa only [Finset.prod_singleton] using
    expectation_independent_samples_prod_coordinates population count {i} (fun _ => score)

theorem expectation_independent_sample_distinct_coordinates_mul {Outcome : Type u} [Fintype Outcome]
    (population : Distribution (Finset.univ : Finset Outcome)) (count : ℕ)
    (firstScore secondScore : Outcome → ℝ) (i j : Fin count) (different : i ≠ j) :
    expectation (independentSamples population count) (fun sample => firstScore (sample i) * secondScore (sample j)) =
      expectation population firstScore * expectation population secondScore := by
  simpa only [Finset.prod_pair different, if_pos rfl, if_neg different.symm] using
    expectation_independent_samples_prod_coordinates population count {i, j}
      (fun index => if index = i then firstScore else secondScore)

end VerifiedIdent.Entropy
