import GCT.Causality.BinaryWordLaw
import GCT.Causality.BinaryWordTopCoefficient
import GCT.Entropy.TotalVariation

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

/-- If the lower moments agree, the top moment determines the exact word-law distance. -/
theorem binary_word_total_variation_eq_top_moment_of_lower_eq {High : Type u} [Fintype High]
    (first second : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw) (reads : ℕ)
    (equalLower : ∀ k : ℕ, k < reads → expectation first (fun state => (channel state).mass true ^ k) =
      expectation second (fun state => (channel state).mass true ^ k)) :
    totalVariation (mixture first (binaryWordChannel channel reads))
        (mixture second (binaryWordChannel channel reads)) =
      (2 : ℝ) ^ reads / 2 * |expectation first (fun state => (channel state).mass true ^ reads) -
        expectation second (fun state => (channel state).mass true ^ reads)| := by
  let moment (prior : Distribution (Finset.univ : Finset High)) (k : ℕ) :=
    expectation prior (fun state => (channel state).mass true ^ k)
  have atomDifference (word : Fin reads → Bool) :
      |(mixture first (binaryWordChannel channel reads)).mass word -
        (mixture second (binaryWordChannel channel reads)).mass word| =
      |moment first reads - moment second reads| := by
    obtain ⟨coefficient, expandWord, topAbs⟩ := binary_word_mass_eq_sum_powers_with_top_abs_one word
    have massInMoments (prior : Distribution (Finset.univ : Finset High)) :
        (mixture prior (binaryWordChannel channel reads)).mass word =
          ∑ k ∈ Finset.range (reads + 1), coefficient k * moment prior k := by
      change (∑ state, prior.mass state * (binaryWordChannel channel reads state).mass word) = _
      simp_rw [binary_word_channel_mass, expandWord, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [moment, expectation, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro state _
      ac_rfl
    have zeroLower :
        (∑ k ∈ Finset.range reads, (coefficient k * moment first k - coefficient k * moment second k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k included
      have same : moment first k = moment second k := equalLower k (Finset.mem_range.mp included)
      rw [same, sub_self]
    rw [massInMoments first, massInMoments second, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
      zeroLower, zero_add, ← mul_sub, abs_mul, topAbs, one_mul]
  change totalVariation (mixture first (binaryWordChannel channel reads))
      (mixture second (binaryWordChannel channel reads)) =
    (2 : ℝ) ^ reads / 2 * |moment first reads - moment second reads|
  simp_rw [totalVariation, atomDifference]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end GCT.Causality
