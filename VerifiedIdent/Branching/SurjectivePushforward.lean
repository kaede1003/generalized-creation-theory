import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy

theorem pushforward_distribution_surjective {State : Type u} {Outcome : Type v}
    [Fintype State] [Fintype Outcome] [DecidableEq Outcome] (read : State → Outcome)
    (onto : Function.Surjective read) :
    Function.Surjective (fun prior : Distribution (Finset.univ : Finset State) =>
      pushforwardDistribution prior read Finset.univ (fun _ _ => Finset.mem_univ _)) := by
  classical
  intro target
  obtain ⟨representative, right⟩ := onto.hasRightInverse
  let prior := pushforwardDistribution target representative (Finset.univ : Finset State)
    (fun _ _ => Finset.mem_univ _)
  refine ⟨prior, ?_⟩
  apply distribution_eq_of_mass
  funext outcome
  change readingProbability prior read outcome = target.mass outcome
  dsimp only [prior]
  rw [reading_probability_pushforward, show read ∘ representative = id from funext right]
  simp [readingProbability, Finset.filter_eq']

end VerifiedIdent.Branching
