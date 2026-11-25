import GCT.Causality.ReturnScore
import Examples.ReturnExpectation

namespace GCT.Examples.ReturnScore

open GCT.Causality GCT.Entropy
open GCT.Examples.ReturnExpectation (Prior State mergedChannel)

noncomputable def boundedScore (outcome : Bool) : ℝ := if outcome then 3 / 4 else 1 / 4

noncomputable def boundedQuantity (state : State) : ℝ := if state = 2 then 5 / 8 else 3 / 8

theorem bounded_score_bounds (outcome : Bool) : 0 ≤ boundedScore outcome ∧ boundedScore outcome ≤ 1 := by
  cases outcome <;> norm_num [boundedScore]

theorem bounded_score_nonconstant : boundedScore false ≠ boundedScore true := by
  norm_num [boundedScore]

theorem bounded_quantity_bounds (state : State) : 0 ≤ boundedQuantity state ∧ boundedQuantity state ≤ 1 := by
  by_cases tail : state = 2 <;> norm_num [boundedQuantity, tail]

theorem bounded_quantity_realizes_values :
    boundedQuantity 0 = 3 / 8 ∧ boundedQuantity 1 = 3 / 8 ∧ boundedQuantity 2 = 5 / 8 := by
  norm_num [boundedQuantity, show (0 : State) ≠ 2 by decide, show (1 : State) ≠ 2 by decide]

theorem bounded_score_realizes_each_row (state : State) :
    expectation (mergedChannel state) boundedScore = boundedQuantity state := by
  simp only [expectation, Fintype.sum_bool, boundedScore, Bool.false_eq_true, if_false, if_true, binary_law_false_mass]
  by_cases tail : state = 2 <;> norm_num [mergedChannel, boundedQuantity, tail, binaryDistribution]

theorem bounded_score_transports_expectation (prior : Prior) :
    expectation (mixture prior mergedChannel) boundedScore = expectation prior boundedQuantity :=
  expectation_return_score mergedChannel prior boundedQuantity boundedScore bounded_score_realizes_each_row

theorem bounded_quantity_identified_by_return (first second : Prior)
    (same : mixture first mergedChannel = mixture second mergedChannel) :
    expectation first boundedQuantity = expectation second boundedQuantity :=
  (finite_return_expectation_eq_iff_score mergedChannel boundedQuantity).mpr
    ⟨boundedScore, bounded_score_realizes_each_row⟩ first second same

end GCT.Examples.ReturnScore
