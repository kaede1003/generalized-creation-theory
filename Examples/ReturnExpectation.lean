import GCT.Causality.BinaryReturn
import GCT.Causality.ReturnExpectation

namespace GCT.Examples.ReturnExpectation

open GCT.Causality GCT.Entropy
open scoped BigOperators

abbrev State := Fin 3
abbrev Prior := Distribution (Finset.univ : Finset State)

noncomputable def mergedChannel (state : State) : BinaryLaw :=
  if state = 2 then binaryDistribution (3 / 4) (by norm_num) (by norm_num)
  else binaryDistribution (1 / 4) (by norm_num) (by norm_num)

theorem merged_channel_first_rows_equal : mergedChannel 0 = mergedChannel 1 := rfl

noncomputable def tailIndicator (state : State) : ℝ := if state = 2 then 1 else 0

noncomputable def returnScore (outcome : Bool) : ℝ := if outcome then 3 / 2 else -(1 / 2)

theorem tail_expectation_eq_mass (prior : Prior) : expectation prior tailIndicator = prior.mass 2 := by
  simp [expectation, tailIndicator, mul_ite]

theorem binary_score_expectation (law : BinaryLaw) :
    expectation law returnScore = 2 * (law.mass true - 1 / 4) := by
  simp only [expectation, Fintype.sum_bool, returnScore, Bool.false_eq_true, if_false, if_true, binary_law_false_mass]
  ring

theorem return_score_recovers_row (state : State) :
    expectation (mergedChannel state) returnScore = tailIndicator state := by
  rw [binary_score_expectation]
  by_cases tail : state = 2 <;> norm_num [mergedChannel, tailIndicator, tail, binaryDistribution]

theorem output_score_recovers_tail_expectation (prior : Prior) :
    expectation (mixture prior mergedChannel) returnScore = expectation prior tailIndicator := by
  rw [expectation_mixture]
  simp_rw [return_score_recovers_row]

theorem merged_return_recovers_tail_mass (prior : Prior) :
    prior.mass 2 = 2 * ((mixture prior mergedChannel).mass true - 1 / 4) := by
  rw [← tail_expectation_eq_mass prior, ← output_score_recovers_tail_expectation prior, binary_score_expectation]

theorem same_return_preserves_tail_expectation (first second : Prior)
    (same : mixture first mergedChannel = mixture second mergedChannel) :
    expectation first tailIndicator = expectation second tailIndicator := by
  rw [← output_score_recovers_tail_expectation first, ← output_score_recovers_tail_expectation second, same]

theorem tail_expectation_annihilates_hidden_variations :
    ∀ variation : State → ℝ, (∑ state, variation state) = 0 →
      (∀ outcome, finiteChannelEffect mergedChannel variation outcome = 0) →
      (∑ state, variation state * tailIndicator state) = 0 :=
  (finite_return_expectation_eq_iff mergedChannel tailIndicator).mp same_return_preserves_tail_expectation

theorem tail_expectation_decodes_uniquely :
    ∃! decode : Clock.Reading (fun prior : Prior => mixture prior mergedChannel) → ℝ,
      ∀ prior, decode (Clock.read (fun prior : Prior => mixture prior mergedChannel) prior) =
        expectation prior tailIndicator :=
  (finite_return_expectation_decode_iff mergedChannel tailIndicator).mpr tail_expectation_annihilates_hidden_variations

end GCT.Examples.ReturnExpectation
