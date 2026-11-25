import Examples.FiniteReturnBoundary
import Examples.ReturnExpectation
import GCT.Causality.RepeatedBinaryReturn

namespace GCT.Examples.RepeatedBinaryReturnBoundary

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.FiniteReturnBoundary (channel middlePrior endpointPrior distinct_priors_same_return)
open GCT.Examples.ReturnExpectation (mergedChannel merged_channel_first_rows_equal)

private abbrev Prior := Distribution (Finset.univ : Finset (Fin 3))
private abbrev PairLaw := Distribution (Finset.univ : Finset (Bool × Bool))

noncomputable def copiedReturnPair (prior : Prior) : PairLaw :=
  pushforwardDistribution (mixture prior channel) (fun bit => (bit, bit))
    Finset.univ (fun _ _ => Finset.mem_univ _)

noncomputable def redrawnReturnPair (prior : Prior) : PairLaw :=
  independentBinaryPair (mixture prior channel) (mixture prior channel)

theorem copied_pair_returns_agree : copiedReturnPair middlePrior = copiedReturnPair endpointPrior := by
  simp only [copiedReturnPair, distinct_priors_same_return.2]

theorem redrawn_pair_returns_agree : redrawnReturnPair middlePrior = redrawnReturnPair endpointPrior := by
  simp only [redrawnReturnPair, distinct_priors_same_return.2]

theorem copied_return_pair_not_injective : ¬ Function.Injective copiedReturnPair :=
  fun identifies => distinct_priors_same_return.1 (identifies copied_pair_returns_agree)

theorem redrawn_return_pair_not_injective : ¬ Function.Injective redrawnReturnPair :=
  fun identifies => distinct_priors_same_return.1 (identifies redrawn_pair_returns_agree)

theorem coincident_biases_prevent_identification :
    ¬ Function.Injective (fun prior : Prior => mixture prior (pairedBinaryChannel mergedChannel)) := by
  intro identifies
  have biasInjective := (paired_binary_return_injective_iff mergedChannel).mp identifies
  have sameBias : (mergedChannel 0).mass true = (mergedChannel 1).mass true := by
    rw [merged_channel_first_rows_equal]
  exact (by decide : (0 : Fin 3) ≠ 1) (biasInjective sameBias)

end GCT.Examples.RepeatedBinaryReturnBoundary
