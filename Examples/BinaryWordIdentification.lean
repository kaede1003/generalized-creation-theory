import VerifiedIdent.Causality.BinaryWordIdentification
import Examples.BinaryWordReturn

namespace VerifiedIdent.Examples.BinaryWordIdentification

open VerifiedIdent.Causality VerifiedIdent.Entropy
open VerifiedIdent.Examples.BinaryWordReturn (Prior agree_for_up_to_two_reads channel firstPrior secondPrior)

theorem channel_biases_injective : Function.Injective (fun state => (channel state).mass true) := by
  intro first second equal
  change (2 * (first.val : ℝ) + 1) / 8 = (2 * (second.val : ℝ) + 1) / 8 at equal
  apply Fin.ext
  exact_mod_cast (show (first.val : ℝ) = second.val by linarith)

theorem finite_read_cutoff (reads : ℕ) :
    Function.Injective (fun prior : Prior => mixture prior (binaryWordChannel channel reads)) ↔ 3 ≤ reads := by
  rw [binary_word_return_injective_iff]
  simp only [channel_biases_injective, Fintype.card_fin, true_and]
  omega

theorem three_reads_identify_all_priors :
    Function.Injective (fun prior : Prior => mixture prior (binaryWordChannel channel 3)) :=
  (finite_read_cutoff 3).mpr (by decide)

theorem collision_priors_distinct : firstPrior ≠ secondPrior := by
  intro same
  have atZero := congrArg (fun prior : Prior => prior.mass 0) same
  change (1 / 4 : ℝ) = 0 at atZero
  norm_num at atZero

theorem two_reads_do_not_identify_all_priors :
    ¬ Function.Injective (fun prior : Prior => mixture prior (binaryWordChannel channel 2)) := by
  intro identifies
  exact collision_priors_distinct (identifies (agree_for_up_to_two_reads 2 (by decide)))

theorem singleton_identified_without_reads (singletonChannel : Unit → BinaryLaw) :
    Function.Injective (fun prior : Distribution (Finset.univ : Finset Unit) =>
      mixture prior (binaryWordChannel singletonChannel 0)) := by
  apply (binary_word_return_injective_iff singletonChannel 0).mpr
  constructor
  · intro first second _
    exact Subsingleton.elim first second
  · simp

end VerifiedIdent.Examples.BinaryWordIdentification
