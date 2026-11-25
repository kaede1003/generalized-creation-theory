import GCT.Causality.BinaryMomentStability
import GCT.Causality.BinaryWordTotalVariation

namespace GCT.Causality

open GCT.Entropy

variable {High : Type u} [Fintype High]

/-- A full return law controls the error of each prior mass when the rows have
distinct biases and the word is long enough to supply the necessary moments. -/
theorem abs_binary_prior_mass_sub_le_word_total_variation
    (first second : Distribution (Finset.univ : Finset High))
    (channel : High → BinaryLaw) (distinct : Function.Injective (fun state => (channel state).mass true))
    (target : High) (reads : ℕ) (enough : Fintype.card High ≤ reads + 1) :
    |first.mass target - second.mass target| ≤
      totalVariation (mixture first (binaryWordChannel channel reads))
        (mixture second (binaryWordChannel channel reads)) *
          biasSelectorCoefficientSum (fun state => (channel state).mass true) target := by
  apply abs_binary_prior_mass_sub_le_moment_error _ distinct
  intro k inRange
  exact abs_binary_word_moment_sub_le_total_variation first second channel
    (Nat.lt_succ_iff.mp (lt_of_lt_of_le inRange enough))

/-- A full return law controls the aggregate error on each attained bias, even
when multiple states share that bias. -/
theorem abs_binary_bias_prior_mass_sub_le_word_total_variation
    (first second : Distribution (Finset.univ : Finset High))
    (channel : High → BinaryLaw) (target : ↥(binaryBiases channel))
    (reads : ℕ) (enough : (binaryBiases channel).card ≤ reads + 1) :
    |(binaryBiasPrior channel first).mass target - (binaryBiasPrior channel second).mass target| ≤
      totalVariation (mixture first (binaryWordChannel channel reads))
        (mixture second (binaryWordChannel channel reads)) * biasSelectorCoefficientSum Subtype.val target := by
  apply abs_binary_bias_prior_mass_sub_le_moment_error
  intro k inRange
  exact abs_binary_word_moment_sub_le_total_variation first second channel
    (Nat.lt_succ_iff.mp (lt_of_lt_of_le inRange enough))

end GCT.Causality
