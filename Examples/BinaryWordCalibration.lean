import VerifiedIdent.Causality.BinaryWordLaw
import VerifiedIdent.Causality.ProbabilisticFeedback
import VerifiedIdent.Entropy.TotalVariationOverlap

namespace VerifiedIdent.Examples.BinaryWordCalibration

open VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

noncomputable def oneStatePrior : Distribution (Finset.univ : Finset Unit) := pointDistribution ()

noncomputable def quietChannel (_ : Unit) : BinaryLaw := binaryDistribution 0 le_rfl (by norm_num)

noncomputable def noisyChannel (ε : ℝ) (nonnegative : 0 ≤ ε) (atMostOne : ε ≤ 1) (_ : Unit) : BinaryLaw :=
  binaryDistribution ε nonnegative atMostOne

private theorem word_mass_on_one_state (channel : Unit → BinaryLaw) (reads : ℕ) (word : Fin reads → Bool) :
    (mixture oneStatePrior (binaryWordChannel channel reads)).mass word =
      (binaryWordChannel channel reads ()).mass word := by
  change (∑ state : Unit, oneStatePrior.mass state * (binaryWordChannel channel reads state).mass word) = _
  rw [Fintype.sum_unique]
  change (pointDistribution ()).mass () * (binaryWordChannel channel reads ()).mass word = _
  simp

theorem quiet_word_all_false_mass (reads : ℕ) :
    (mixture oneStatePrior (binaryWordChannel quietChannel reads)).mass (fun _ => false) = 1 := by
  rw [word_mass_on_one_state, binary_word_channel_mass]
  simp [quietChannel, binaryDistribution]

theorem quiet_word_other_mass_zero (reads : ℕ) (word : Fin reads → Bool) (different : word ≠ fun _ => false) :
    (mixture oneStatePrior (binaryWordChannel quietChannel reads)).mass word = 0 := by
  obtain ⟨index, notFalse⟩ := Function.ne_iff.mp different
  have atIndex : word index = true := Bool.eq_true_of_not_eq_false notFalse
  rw [word_mass_on_one_state, binary_word_channel_mass]
  exact Finset.prod_eq_zero (Finset.mem_univ index) (by simp [atIndex, quietChannel, binaryDistribution])

theorem noisy_word_all_false_mass (ε : ℝ) (nonnegative : 0 ≤ ε) (atMostOne : ε ≤ 1) (reads : ℕ) :
    (mixture oneStatePrior (binaryWordChannel (noisyChannel ε nonnegative atMostOne) reads)).mass (fun _ => false) =
      (1 - ε) ^ reads := by
  rw [word_mass_on_one_state, binary_word_channel_mass]
  simp [noisyChannel, binaryDistribution]

theorem quiet_to_noisy_word_tv (ε : ℝ) (nonnegative : 0 ≤ ε) (atMostOne : ε ≤ 1) (reads : ℕ) :
    totalVariation (mixture oneStatePrior (binaryWordChannel quietChannel reads))
      (mixture oneStatePrior (binaryWordChannel (noisyChannel ε nonnegative atMostOne) reads)) = 1 - (1 - ε) ^ reads := by
  rw [total_variation_eq_one_sub_sum_min_mass]
  congr 1
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · have belowOne : (1 - ε) ^ reads ≤ 1 := pow_le_one₀ (sub_nonneg.mpr atMostOne) (by linarith)
    rw [quiet_word_all_false_mass, noisy_word_all_false_mass, min_eq_right belowOne]
  · intro word listed different
    rw [quiet_word_other_mass_zero reads word different]
    exact min_eq_left ((mixture oneStatePrior
      (binaryWordChannel (noisyChannel ε nonnegative atMostOne) reads)).nonnegative word listed)

theorem quarter_error_two_read_tv :
    totalVariation (mixture oneStatePrior (binaryWordChannel quietChannel 2))
      (mixture oneStatePrior (binaryWordChannel (noisyChannel (1 / 4) (by norm_num) (by norm_num)) 2)) = 7 / 16 := by
  rw [quiet_to_noisy_word_tv]
  norm_num

end VerifiedIdent.Examples.BinaryWordCalibration
