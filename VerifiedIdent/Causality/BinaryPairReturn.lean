import VerifiedIdent.Causality.BinaryReturn
import VerifiedIdent.Entropy.Expectation

namespace VerifiedIdent.Causality

open VerifiedIdent.Entropy
open scoped BigOperators

abbrev BinaryPairLaw := Distribution (Finset.univ : Finset (Bool × Bool))

noncomputable def independentBinaryPair (first second : BinaryLaw) : BinaryPairLaw where
  mass outcome := first.mass outcome.1 * second.mass outcome.2
  nonnegative outcome _ := mul_nonneg
    (first.nonnegative outcome.1 (Finset.mem_univ _)) (second.nonnegative outcome.2 (Finset.mem_univ _))
  normalized := by
    rw [Fintype.sum_prod_type]
    change (∑ left : Bool, ∑ right : Bool, first.mass left * second.mass right) = 1
    simp_rw [← Finset.mul_sum, second.normalized, mul_one]
    exact first.normalized

noncomputable def pairedBinaryChannel {High : Type u} (channel : High → BinaryLaw) (state : High) : BinaryPairLaw :=
  independentBinaryPair (channel state) (channel state)

theorem paired_binary_return_first_true {High : Type u} [Fintype High]
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw) :
    (mixture prior (pairedBinaryChannel channel)).mass (true, false) +
      (mixture prior (pairedBinaryChannel channel)).mass (true, true) =
      expectation prior (fun state => (channel state).mass true) := by
  simp only [mixture, pairedBinaryChannel, independentBinaryPair, expectation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro state _
  rw [binary_law_false_mass (channel state)]
  ring

theorem paired_binary_return_both_true {High : Type u} [Fintype High]
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw) :
    (mixture prior (pairedBinaryChannel channel)).mass (true, true) =
      expectation prior (fun state => (channel state).mass true ^ 2) := by
  simp only [mixture, pairedBinaryChannel, independentBinaryPair, expectation, pow_two]

end VerifiedIdent.Causality
