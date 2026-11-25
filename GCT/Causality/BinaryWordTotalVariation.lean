import GCT.Causality.BinaryWordLaw
import GCT.Entropy.TotalVariation

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

/-- The all-true prefix event reads a bias moment with error bounded by the word-law distance. -/
theorem abs_binary_word_moment_sub_le_total_variation {High : Type u} [Fintype High]
    (first second : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw)
    {reads k : ℕ} (within : k ≤ reads) :
    |expectation first (fun state => (channel state).mass true ^ k) -
      expectation second (fun state => (channel state).mass true ^ k)| ≤
      totalVariation (mixture first (binaryWordChannel channel reads))
        (mixture second (binaryWordChannel channel reads)) := by
  rw [← binary_word_return_all_true_prefix first channel within,
    ← binary_word_return_all_true_prefix second channel within]
  exact abs_event_mass_sub_le_total_variation (mixture first (binaryWordChannel channel reads))
    (mixture second (binaryWordChannel channel reads))
    (fun word => ∀ i : Fin k, word (Fin.castLE within i) = true)

/-- The distance between two single-reading laws is their absolute first-moment difference. -/
theorem one_read_binary_total_variation_eq_abs_moment_sub_of_channels
    {Left : Type u} [Fintype Left] {Right : Type v} [Fintype Right]
    (first : Distribution (Finset.univ : Finset Left)) (second : Distribution (Finset.univ : Finset Right))
    (firstChannel : Left → BinaryLaw) (secondChannel : Right → BinaryLaw) :
    totalVariation (mixture first (binaryWordChannel firstChannel 1))
        (mixture second (binaryWordChannel secondChannel 1)) =
      |expectation first (fun state => (firstChannel state).mass true) -
        expectation second (fun state => (secondChannel state).mass true)| := by
  let asWord : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun bit _ => bit
      invFun := fun word => word 0
      left_inv := fun _ => rfl
      right_inv := fun word => funext fun i => congrArg word (Subsingleton.elim 0 i) }
  have sumWords (quantity : (Fin 1 → Bool) → ℝ) :
      (∑ word, quantity word) = quantity (fun _ => true) + quantity (fun _ => false) := by
    rw [← Fintype.sum_equiv asWord (fun bit => quantity (fun _ => bit)) quantity (fun _ => rfl),
      Fintype.sum_bool]
  have falseMass (law : Distribution (Finset.univ : Finset (Fin 1 → Bool))) :
      law.mass (fun _ => false) = 1 - law.mass (fun _ => true) := by
    have normalized := law.normalized
    rw [sumWords] at normalized
    linarith
  have complementDifference (x y : ℝ) : 1 - x - (1 - y) = -(x - y) := by ring
  rw [totalVariation, sumWords, falseMass, falseMass, complementDifference, abs_neg]
  simp only [mixture, binary_word_channel_all_true, pow_one, expectation]
  ring

/-- The single-reading distance formula for two priors under the same channel. -/
theorem one_read_binary_total_variation_eq_abs_moment_sub {High : Type u} [Fintype High]
    (first second : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw) :
    totalVariation (mixture first (binaryWordChannel channel 1))
        (mixture second (binaryWordChannel channel 1)) =
      |expectation first (fun state => (channel state).mass true) -
        expectation second (fun state => (channel state).mass true)| :=
  one_read_binary_total_variation_eq_abs_moment_sub_of_channels first second channel channel

end GCT.Causality
