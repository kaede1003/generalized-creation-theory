import VerifiedIdent.Causality.BinaryReturn

namespace VerifiedIdent.Examples.BinaryReturnBoundary

open VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

noncomputable def quarterLaw : BinaryLaw := binaryDistribution (1 / 4) (by norm_num) (by norm_num)

noncomputable def threeQuarterLaw : BinaryLaw := binaryDistribution (3 / 4) (by norm_num) (by norm_num)

noncomputable def halfLaw : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

noncomputable def blindChannel (_ : Bool) : BinaryLaw := halfLaw

noncomputable def increasingChannel (hidden : Bool) : BinaryLaw :=
  if hidden then threeQuarterLaw else quarterLaw

noncomputable def decreasingChannel (hidden : Bool) : BinaryLaw :=
  if hidden then quarterLaw else threeQuarterLaw

theorem quarter_ne_three_quarters : quarterLaw ≠ threeQuarterLaw := by
  intro same
  have equal := congrArg (fun law : BinaryLaw => law.mass true) same
  change (1 / 4 : ℝ) = 3 / 4 at equal
  norm_num at equal

theorem blind_returns_half (prior : BinaryLaw) : mixture prior blindChannel = halfLaw := by
  rw [binary_law_eq_iff_true_mass]
  change (∑ hidden : Bool, prior.mass hidden * halfLaw.mass true) = halfLaw.mass true
  rw [← Finset.sum_mul, prior.normalized, one_mul]

theorem blind_channel_erases_distinct_priors :
    quarterLaw ≠ threeQuarterLaw ∧ mixture quarterLaw blindChannel = mixture threeQuarterLaw blindChannel :=
  ⟨quarter_ne_three_quarters, (blind_returns_half quarterLaw).trans (blind_returns_half threeQuarterLaw).symm⟩

theorem opposite_channels_have_separated_rows :
    (increasingChannel false).mass true ≠ (increasingChannel true).mass true ∧
    (decreasingChannel false).mass true ≠ (decreasingChannel true).mass true := by
  change ((1 / 4 : ℝ) ≠ 3 / 4) ∧ ((3 / 4 : ℝ) ≠ 1 / 4)
  norm_num

theorem increasing_and_decreasing_are_distinct : increasingChannel ≠ decreasingChannel := by
  intro same
  exact quarter_ne_three_quarters (congrFun same false)

theorem separated_channel_return_probabilities :
    (mixture quarterLaw increasingChannel).mass true = 3 / 8 ∧
    (mixture threeQuarterLaw decreasingChannel).mass true = 3 / 8 ∧
    (mixture quarterLaw decreasingChannel).mass true = 5 / 8 := by
  simp only [binary_return_true_mass, increasingChannel, decreasingChannel, Bool.false_eq_true, if_false, if_true]
  norm_num [quarterLaw, threeQuarterLaw, binaryDistribution]

theorem changed_channel_hides_distinct_priors :
    quarterLaw ≠ threeQuarterLaw ∧ increasingChannel ≠ decreasingChannel ∧
      mixture quarterLaw increasingChannel = mixture threeQuarterLaw decreasingChannel := by
  refine ⟨quarter_ne_three_quarters, increasing_and_decreasing_are_distinct, ?_⟩
  rw [binary_law_eq_iff_true_mass]
  obtain ⟨first, second, _⟩ := separated_channel_return_probabilities
  exact first.trans second.symm

theorem same_prior_returns_differ_under_changed_channel :
    mixture quarterLaw increasingChannel ≠ mixture quarterLaw decreasingChannel := by
  intro same
  have equal := (binary_law_eq_iff_true_mass _ _).mp same
  obtain ⟨first, _, second⟩ := separated_channel_return_probabilities
  rw [first, second] at equal
  norm_num at equal

end VerifiedIdent.Examples.BinaryReturnBoundary
