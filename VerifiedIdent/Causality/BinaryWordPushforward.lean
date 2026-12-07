import VerifiedIdent.Causality.BinaryWordLaw

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy

theorem binary_word_return_eq_pushforward {State : Type u} [Fintype State]
    {BiasClass : Type v} [Fintype BiasClass] [DecidableEq BiasClass]
    (prior : Distribution (Finset.univ : Finset State)) (reading : State → BiasClass)
    (channel : BiasClass → BinaryLaw) (reads : ℕ) :
    mixture prior (binaryWordChannel (channel ∘ reading) reads) =
      mixture (pushforwardDistribution prior reading Finset.univ (fun _ _ => Finset.mem_univ _))
        (binaryWordChannel channel reads) := by
  apply distribution_eq_of_mass
  funext word
  exact sum_weighted_by_reading prior reading (fun bias => (binaryWordChannel channel reads bias).mass word)
    Finset.univ (fun _ _ => Finset.mem_univ _)

end VerifiedIdent.Causality
