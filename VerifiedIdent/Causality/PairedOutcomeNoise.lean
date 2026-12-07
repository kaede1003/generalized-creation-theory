import VerifiedIdent.Causality.HistoryCouplingBudget

namespace VerifiedIdent.Causality.PairedOutcomeNoise

/-- Under independent sampling, a bound on the difference of two Bernoulli probabilities
implies an upper bound on their probability of disagreement. -/
theorem independent_disagreement_le
    (first second allowance : ℝ)
    (gap : |second - first| ≤ allowance) :
    first * (1 - second) + (1 - first) * second ≤ (1 + allowance ^ 2) / 2 := by
  have gap_squared : (second - first) ^ 2 ≤ allowance ^ 2 := by
    rw [← sq_abs (second - first)]
    exact pow_le_pow_left₀ (abs_nonneg _) gap 2
  nlinarith [sq_nonneg (first + second - 1)]

end VerifiedIdent.Causality.PairedOutcomeNoise
