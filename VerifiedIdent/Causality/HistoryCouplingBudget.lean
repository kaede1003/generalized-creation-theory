import VerifiedIdent.Entropy.Expectation

namespace VerifiedIdent.Causality.HistoryCouplingBudget

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Trial : Type u} {trials : Finset Trial}

/-- On a fixed trial coupling, clean trials use their paired history cost and exceptional
trials use the full range of a probability difference. -/
theorem abs_rate_gap_le_history_budget
    (law : Distribution trials) (first second cost : Trial → ℝ)
    (exceptional : Trial → Prop) [DecidablePred exceptional]
    (firstRange : ∀ t ∈ trials, first t ∈ Set.Icc (0 : ℝ) 1)
    (secondRange : ∀ t ∈ trials, second t ∈ Set.Icc (0 : ℝ) 1)
    (clean : ∀ t ∈ trials, ¬ exceptional t → |second t - first t| ≤ cost t) :
    |expectation law second - expectation law first| ≤
       expectation law (fun t => if exceptional t then 1 else cost t) := by
  simp only [expectation, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun trial included => ?_)
  have mass_nonnegative := law.nonnegative trial included
  rw [abs_mul, abs_of_nonneg mass_nonnegative]
  apply mul_le_mul_of_nonneg_left _ mass_nonnegative
  by_cases bad : exceptional trial
  · rw [if_pos bad, abs_le]
    obtain ⟨first_nonnegative, first_le_one⟩ := firstRange trial included
    obtain ⟨second_nonnegative, second_le_one⟩ := secondRange trial included
    exact ⟨by linarith, by linarith⟩
  · rw [if_neg bad]
    exact clean trial included bad

end VerifiedIdent.Causality.HistoryCouplingBudget
