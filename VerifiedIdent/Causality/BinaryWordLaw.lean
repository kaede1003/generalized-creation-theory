import VerifiedIdent.Causality.BinaryReturn
import VerifiedIdent.Entropy.Expectation

namespace VerifiedIdent.Causality

open VerifiedIdent.Entropy
open scoped BigOperators

/-- Conditionally independent binary readings from one fixed high state. -/
noncomputable def binaryWordChannel {High : Type u} (channel : High → BinaryLaw) (reads : ℕ)
    (state : High) : Distribution (Finset.univ : Finset (Fin reads → Bool)) where
  mass word := ∏ i, (channel state).mass (word i)
  nonnegative word _ := Finset.prod_nonneg fun i _ => (channel state).nonnegative (word i) (Finset.mem_univ _)
  normalized := by
    change (∑ word : Fin reads → Bool, ∏ i, (channel state).mass (word i)) = 1
    rw [← Fintype.sum_pow, (channel state).normalized, one_pow]

theorem binary_word_channel_mass {High : Type u} (channel : High → BinaryLaw) (reads : ℕ)
    (state : High) (word : Fin reads → Bool) :
    (binaryWordChannel channel reads state).mass word =
      ∏ i, if word i then (channel state).mass true else 1 - (channel state).mass true := by
  change (∏ i, (channel state).mass (word i)) = _
  apply Finset.prod_congr rfl
  intro i _
  cases value : word i <;> simp [value, binary_law_false_mass]

theorem binary_word_channel_all_true {High : Type u} (channel : High → BinaryLaw) (reads : ℕ) (state : High) :
    (binaryWordChannel channel reads state).mass (fun _ => true) = (channel state).mass true ^ reads := by
  change (∏ _ : Fin reads, (channel state).mass true) = _
  simp

private theorem card_prefix_indices {reads k : ℕ} (hk : k ≤ reads) :
    (Finset.univ.filter (fun i : Fin reads => i.val < k)).card = k := by
  have indices : Finset.univ.filter (fun i : Fin reads => i.val < k) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro inside
      exact ⟨⟨i.val, inside⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [indices, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem binary_word_channel_all_true_prefix {High : Type u} (channel : High → BinaryLaw) (state : High)
    {reads k : ℕ} (hk : k ≤ reads) :
    (∑ word : Fin reads → Bool, if ∀ i : Fin k, word (Fin.castLE hk i) = true then
      (binaryWordChannel channel reads state).mass word else 0) = (channel state).mass true ^ k := by
  classical
  let permitted (i : Fin reads) (bit : Bool) : ℝ :=
    if i.val < k ∧ bit ≠ true then 0 else (channel state).mass bit
  have selected (word : Fin reads → Bool) :
      (if ∀ i : Fin k, word (Fin.castLE hk i) = true then (binaryWordChannel channel reads state).mass word else 0) =
        ∏ i, permitted i (word i) := by
    by_cases allTrue : ∀ i : Fin k, word (Fin.castLE hk i) = true
    · simp only [if_pos allTrue, binaryWordChannel]
      apply Finset.prod_congr rfl
      intro i _
      by_cases inside : i.val < k
      · have atIndex : Fin.castLE hk ⟨i.val, inside⟩ = i := Fin.ext rfl
        have readsTrue := allTrue ⟨i.val, inside⟩
        rw [atIndex] at readsTrue
        simp [permitted, readsTrue]
      · simp [permitted, inside]
    · obtain ⟨j, readsFalse⟩ := not_forall.mp allTrue
      rw [if_neg allTrue]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (Fin.castLE hk j))
      have inside : (Fin.castLE hk j).val < k := j.isLt
      simp [permitted, inside, readsFalse]
  have bitTotal (i : Fin reads) :
      (∑ bit : Bool, permitted i bit) = if i.val < k then (channel state).mass true else 1 := by
    by_cases inside : i.val < k
    · simp [permitted, inside, Fintype.sum_bool]
    · simpa only [permitted, inside, false_and, if_false] using (channel state).normalized
  calc
    _ = ∑ word : Fin reads → Bool, ∏ i, permitted i (word i) :=
      Finset.sum_congr rfl (fun word _ => selected word)
    _ = ∏ i, ∑ bit : Bool, permitted i bit := (Fintype.prod_sum permitted).symm
    _ = ∏ i : Fin reads, if i.val < k then (channel state).mass true else 1 :=
      Finset.prod_congr rfl (fun i _ => bitTotal i)
    _ = _ := by
      rw [← Finset.prod_filter, Finset.prod_const, card_prefix_indices hk]

theorem binary_word_return_all_true_prefix {High : Type u} [Fintype High]
    (prior : Distribution (Finset.univ : Finset High)) (channel : High → BinaryLaw) {reads k : ℕ} (hk : k ≤ reads) :
    (∑ word : Fin reads → Bool, if ∀ i : Fin k, word (Fin.castLE hk i) = true then
      (mixture prior (binaryWordChannel channel reads)).mass word else 0) =
      expectation prior (fun state => (channel state).mass true ^ k) := by
  let allTrue (word : Fin reads → Bool) : Prop := ∀ i : Fin k, word (Fin.castLE hk i) = true
  change (∑ word : Fin reads → Bool, if allTrue word then (mixture prior (binaryWordChannel channel reads)).mass word
    else 0) = _
  calc
    _ = ∑ word : Fin reads → Bool, ∑ state : High, prior.mass state *
          (if allTrue word then (binaryWordChannel channel reads state).mass word else 0) := by
      apply Finset.sum_congr rfl
      intro word _
      by_cases included : allTrue word <;> simp [included, mixture]
    _ = ∑ state : High, ∑ word : Fin reads → Bool, prior.mass state *
          (if allTrue word then (binaryWordChannel channel reads state).mass word else 0) := Finset.sum_comm
    _ = _ := by
      unfold expectation
      apply Finset.sum_congr rfl
      intro state _
      rw [← Finset.mul_sum]
      exact congrArg (prior.mass state * ·) (binary_word_channel_all_true_prefix channel state hk)

end VerifiedIdent.Causality
