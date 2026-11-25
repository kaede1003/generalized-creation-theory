import GCT.Causality.FiniteReturn
import GCT.Entropy.Expectation
import GCT.Time.Clock

namespace GCT.Causality

open GCT.Entropy
open scoped BigOperators

variable {High : Type u} {Low : Type v} [Fintype High] [Fintype Low]

theorem finite_return_expectation_eq_iff
    (channel : High → Distribution (Finset.univ : Finset Low)) (quantity : High → ℝ) :
    (∀ first second : Distribution (Finset.univ : Finset High),
      mixture first channel = mixture second channel → expectation first quantity = expectation second quantity) ↔
    ∀ variation : High → ℝ, (∑ state, variation state) = 0 →
      (∀ outcome, finiteChannelEffect channel variation outcome = 0) →
      (∑ state, variation state * quantity state) = 0 := by
  constructor
  · intro agrees variation zeroTotal vanishes
    by_cases allZero : ∀ state, variation state = 0
    · simp [allZero]
    · push_neg at allZero
      obtain ⟨first, second, scale, _, sameReturn, difference⟩ :=
        exists_same_return_difference_of_effect_zero channel variation zeroTotal allZero vanishes
      calc
        (∑ state, variation state * quantity state) =
            scale * ∑ state, (first.mass state - second.mass state) * quantity state := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro state _
          rw [difference state, mul_assoc]
        _ = 0 := by
          rw [sum_weighted_mass_difference, agrees first second sameReturn, sub_self, mul_zero]
  · intro annihilates first second sameReturn
    apply sub_eq_zero.mp
    rw [← sum_weighted_mass_difference]
    apply annihilates (fun state => first.mass state - second.mass state)
    · rw [Finset.sum_sub_distrib, first.normalized, second.normalized, sub_self]
    · exact (finite_return_eq_iff_effect_zero channel first second).mp sameReturn

theorem finite_return_expectation_decode_iff
    (channel : High → Distribution (Finset.univ : Finset Low)) (quantity : High → ℝ) :
    let returnLaw := fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel
    (∃ decode : Clock.Reading returnLaw → ℝ,
      (∀ prior, decode (Clock.read returnLaw prior) = expectation prior quantity) ∧
      ∀ other : Clock.Reading returnLaw → ℝ,
        (∀ prior, other (Clock.read returnLaw prior) = expectation prior quantity) → other = decode) ↔
    ∀ variation : High → ℝ, (∑ state, variation state) = 0 →
      (∀ outcome, finiteChannelEffect channel variation outcome = 0) →
      (∑ state, variation state * quantity state) = 0 :=
  (Clock.decode_iff (fun prior : Distribution (Finset.univ : Finset High) => mixture prior channel)
    (fun prior => expectation prior quantity)).trans (finite_return_expectation_eq_iff channel quantity)

end GCT.Causality
