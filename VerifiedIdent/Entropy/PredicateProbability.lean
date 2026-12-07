import VerifiedIdent.Entropy.Categorical

namespace VerifiedIdent.Entropy

open scoped BigOperators

/-- The mass of outcomes in the carrier that satisfy a predicate. -/
noncomputable def predicateProbability {Outcome : Type u} {outcomes : Finset Outcome}
    (law : Distribution outcomes) (event : Outcome → Prop) : ℝ := by
  classical
  exact ∑ outcome ∈ outcomes with event outcome, law.mass outcome

theorem predicate_probability_eq_sum_ite {Outcome : Type u} {outcomes : Finset Outcome}
    (law : Distribution outcomes) (event : Outcome → Prop) :
    predicateProbability law event =
      (by classical exact ∑ outcome ∈ outcomes, if event outcome then law.mass outcome else 0) := by
  classical
  exact Finset.sum_filter (s := outcomes) event law.mass

theorem predicate_probability_mono {Outcome : Type u} {outcomes : Finset Outcome}
    (law : Distribution outcomes) (first second : Outcome → Prop)
    (implies : ∀ outcome, first outcome → second outcome) :
    predicateProbability law first ≤ predicateProbability law second := by
  classical
  unfold predicateProbability
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro outcome included
    obtain ⟨inCarrier, satisfies⟩ := Finset.mem_filter.mp included
    exact Finset.mem_filter.mpr ⟨inCarrier, implies outcome satisfies⟩
  · exact fun outcome included _ => law.nonnegative outcome (Finset.mem_filter.mp included).1

/-- The probability that all conditions hold is at least one minus the sum of their failure probabilities. -/
theorem predicate_probability_forall_ge_one_sub_sum_complement {Outcome : Type u} {outcomes : Finset Outcome}
    {Index : Type v} [Fintype Index] (law : Distribution outcomes) (events : Index → Outcome → Prop) :
    1 - ∑ index, predicateProbability law (fun outcome => ¬ events index outcome) ≤
      predicateProbability law (fun outcome => ∀ index, events index outcome) := by
  classical
  let missed (index : Index) (outcome : Outcome) : ℝ :=
    @ite ℝ (¬ events index outcome) (Classical.propDecidable _) (law.mass outcome) 0
  let passed (outcome : Outcome) : ℝ :=
    @ite ℝ (∀ index, events index outcome) (Classical.propDecidable _) (law.mass outcome) 0
  have pointwise (outcome : Outcome) (included : outcome ∈ outcomes) :
      law.mass outcome ≤ (∑ index, missed index outcome) + passed outcome := by
    have nonnegative (index : Index) : 0 ≤ missed index outcome := by
      unfold missed
      split
      · exact law.nonnegative outcome included
      · exact le_rfl
    by_cases allPassed : ∀ index, events index outcome
    · have mass : passed outcome = law.mass outcome := by simp only [passed, if_pos allPassed]
      rw [mass]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun index _ => nonnegative index)
    · obtain ⟨index, failed⟩ := not_forall.mp allPassed
      have bound := Finset.single_le_sum (f := fun index => missed index outcome)
        (fun index _ => nonnegative index) (Finset.mem_univ index)
      simpa only [missed, if_pos failed, passed, if_neg allPassed, add_zero] using bound
  rw [sub_le_iff_le_add]
  simp only [predicate_probability_eq_sum_ite]
  change 1 ≤ (∑ outcome ∈ outcomes, passed outcome) + ∑ index, ∑ outcome ∈ outcomes, missed index outcome
  calc
    1 = ∑ outcome ∈ outcomes, law.mass outcome := law.normalized.symm
    _ ≤ ∑ outcome ∈ outcomes, ((∑ index, missed index outcome) + passed outcome) := Finset.sum_le_sum pointwise
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := outcomes) (t := Finset.univ), add_comm]

end VerifiedIdent.Entropy
