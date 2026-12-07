import VerifiedIdent.Causality.BinaryWordReturn
import VerifiedIdent.Causality.BinaryMomentDimension
import VerifiedIdent.Causality.BinaryMomentInterpolation
import VerifiedIdent.Causality.ProbabilisticFeedback
import VerifiedIdent.Entropy.SignedDifference

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

private theorem expectation_point {State : Type u} [Fintype State] (state : State) (quantity : State → ℝ) :
    expectation (pointDistribution state) quantity = quantity state := by
  classical
  simp [expectation, pointDistribution, ite_mul]

/-- Distinct biases and at least `card High - 1` reads identify the prior.
The additive bound in the theorem also covers empty and singleton hidden spaces. -/
theorem binary_word_return_injective_iff {High : Type u} [Fintype High]
    (channel : High → BinaryLaw) (reads : ℕ) :
    Function.Injective
      (fun prior : Distribution (Finset.univ : Finset High) => mixture prior (binaryWordChannel channel reads)) ↔
      Function.Injective (fun state => (channel state).mass true) ∧ Fintype.card High ≤ reads + 1 := by
  let bias (state : High) := (channel state).mass true
  constructor
  · intro identifies
    refine ⟨?_, ?_⟩
    · intro first second equalBias
      have sameReturn : mixture (pointDistribution first) (binaryWordChannel channel reads) =
          mixture (pointDistribution second) (binaryWordChannel channel reads) := by
        apply (binary_word_return_eq_iff_moments _ _ channel reads).mpr
        intro k _
        simpa only [expectation_point] using congrArg (fun p : ℝ => p ^ k) equalBias
      have samePrior := identifies sameReturn
      by_contra different
      have massZero := point_distribution_mass_of_ne second first different
      rw [← samePrior, point_distribution_mass_self] at massZero
      exact one_ne_zero massZero
    · by_contra insufficient
      obtain ⟨variation, nonzero, zeroMoments⟩ :=
        exists_nonzero_variation_with_zero_binary_moments bias reads (lt_of_not_ge insufficient)
      have zeroTotal : (∑ state, variation state) = 0 := by
        simpa only [pow_zero, mul_one] using zeroMoments 0 (Nat.zero_le reads)
      obtain ⟨first, second, scale, positive, difference⟩ :=
        exists_distributions_difference_of_sum_eq_zero variation zeroTotal nonzero
      have sameReturn : mixture first (binaryWordChannel channel reads) =
          mixture second (binaryWordChannel channel reads) := by
        apply (binary_word_return_eq_iff_moments first second channel reads).mpr
        intro k withinReads
        let moment (state : High) := bias state ^ k
        have scaled : scale * (expectation first moment - expectation second moment) = 0 := by
          rw [← sum_weighted_mass_difference, Finset.mul_sum]
          simpa only [moment, difference, mul_assoc] using zeroMoments k withinReads
        exact sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left (ne_of_gt positive))
      have samePrior := identifies sameReturn
      obtain ⟨state, differs⟩ := nonzero
      exact differs (by rw [difference, samePrior, sub_self, mul_zero])
  · rintro ⟨distinct, enough⟩ first second sameReturn
    have moments := (binary_word_return_eq_iff_moments first second channel reads).mp sameReturn
    have zeroMoments (k : ℕ) (withinCard : k < Fintype.card High) :
        (∑ state, (first.mass state - second.mass state) * bias state ^ k) = 0 := by
      have withinReads := Nat.lt_succ_iff.mp (lt_of_lt_of_le withinCard enough)
      exact (sum_weighted_mass_difference first second (fun state => bias state ^ k)).trans
        (sub_eq_zero.mpr (moments k withinReads))
    have zero := binary_bias_moments_determine_variation bias (fun state => first.mass state - second.mass state)
      distinct zeroMoments
    apply distribution_eq_of_mass
    funext state
    exact sub_eq_zero.mp (zero state)

end VerifiedIdent.Causality
