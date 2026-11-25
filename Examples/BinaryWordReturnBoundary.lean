import Examples.RepeatedBinaryReturn

namespace GCT.Examples.BinaryWordReturnBoundary

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.FiniteReturnBoundary (channel middlePrior endpointPrior)
open GCT.Examples.RepeatedBinaryReturn (equal_single_returns_have_different_paired_atoms)
open scoped BigOperators

private noncomputable def dependentPairMass (state : Fin 3) : Bool × Bool → ℝ
  | (false, false) => 3 / 4 - (channel state).mass true
  | (false, true) => 1 / 4
  | (true, false) => 1 / 4
  | (true, true) => (channel state).mass true - 1 / 4

noncomputable def dependentPairChannel (state : Fin 3) : BinaryPairLaw where
  mass := dependentPairMass state
  nonnegative := by
    rintro ⟨first, second⟩ _
    fin_cases state <;> cases first <;> cases second <;>
      norm_num [dependentPairMass, channel, binaryDistribution, Fin.coe_ofNat_eq_mod]
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, dependentPairMass]
    ring

theorem dependent_pair_marginals (state : Fin 3) (reading : Bool) :
    readingProbability (dependentPairChannel state) Prod.fst reading = (channel state).mass reading ∧
      readingProbability (dependentPairChannel state) Prod.snd reading = (channel state).mass reading := by
  constructor <;> cases reading <;>
    simp [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      dependentPairChannel, dependentPairMass, binary_law_false_mass] <;> ring

theorem dependent_pair_has_off_diagonal_mass_and_is_not_product :
    (dependentPairChannel 0).mass (true, false) = 1 / 4 ∧
      (dependentPairChannel 0).mass (true, true) ≠ (pairedBinaryChannel channel 0).mass (true, true) := by
  norm_num [dependentPairChannel, dependentPairMass, pairedBinaryChannel, independentBinaryPair, channel,
    binaryDistribution, Fin.coe_ofNat_eq_mod]

theorem dependent_pair_returns_are_uniform (outcome : Bool × Bool) :
    (mixture middlePrior dependentPairChannel).mass outcome = 1 / 4 ∧
      (mixture endpointPrior dependentPairChannel).mass outcome = 1 / 4 := by
  rcases outcome with ⟨first, second⟩
  cases first <;> cases second <;>
    norm_num [mixture, middlePrior, endpointPrior, pointDistribution, dependentPairChannel, dependentPairMass,
      channel, binaryDistribution, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod]

theorem dependent_pair_returns_agree :
    mixture middlePrior dependentPairChannel = mixture endpointPrior dependentPairChannel := by
  apply distribution_eq_of_mass
  funext outcome
  obtain ⟨middle, endpoints⟩ := dependent_pair_returns_are_uniform outcome
  exact middle.trans endpoints.symm

theorem dependent_pair_equal_returns_different_second_moments :
    mixture middlePrior dependentPairChannel = mixture endpointPrior dependentPairChannel ∧
      expectation middlePrior (fun state => (channel state).mass true ^ 2) = 1 / 4 ∧
      expectation endpointPrior (fun state => (channel state).mass true ^ 2) = 5 / 16 := by
  refine ⟨dependent_pair_returns_agree, ?_⟩
  rw [← paired_binary_return_both_true middlePrior channel, ← paired_binary_return_both_true endpointPrior channel]
  exact equal_single_returns_have_different_paired_atoms.2

end GCT.Examples.BinaryWordReturnBoundary
