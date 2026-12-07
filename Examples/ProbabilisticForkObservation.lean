import VerifiedIdent.Branching.ProbabilisticProjection
import VerifiedIdent.Causality.BinaryPairReturn
import VerifiedIdent.Entropy.PredicateProbability

namespace VerifiedIdent.Examples.ProbabilisticForkObservation

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev State := Bool × Bool
abbrev Command := Unit × Bool

noncomputable def fair : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

/-- One fair bit is read by both observers. -/
noncomputable def sharedFair : BinaryPairLaw where
  mass pair := if pair.1 = pair.2 then 1 / 2 else 0
  nonnegative _ _ := by split <;> norm_num
  normalized := by
    rw [Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool]

/-- The child command chooses whether the two fair bits are shared or independent. -/
noncomputable def transition (command : Command) (_ : State) : BinaryPairLaw :=
  if command.2 then independentBinaryPair fair fair else sharedFair

theorem each_marginal_fair (start : State) (child reading : Bool) :
    readingProbability (transition ((), child) start) Prod.fst reading = 1 / 2 ∧
      readingProbability (transition ((), child) start) Prod.snd reading = 1 / 2 := by
  constructor <;> rw [readingProbability, Finset.sum_filter, Fintype.sum_prod_type] <;>
    cases child <;> cases reading <;>
    norm_num [Fintype.sum_bool, transition, sharedFair, independentBinaryPair, fair, binaryDistribution]

theorem original_schedules_agree (first second : State) (same : first.1 = second.1)
    (trace otherTrace : List (Command × Bool))
    (sameProjected : trace.map (fun entry => (entry.1.1, entry.2)) =
      otherTrace.map (fun entry => (entry.1.1, entry.2))) :
    traceProbability transition Prod.fst first trace = traceProbability transition Prod.fst second otherTrace := by
  refine (same_next_reading_probabilities_iff_projected_trace_probabilities transition Prod.fst Prod.fst).1 ?_
    first second same trace otherTrace sameProjected
  rintro ⟨⟨⟩, firstChoice⟩ ⟨⟨⟩, secondChoice⟩ _ firstStart secondStart _ reading
  exact (each_marginal_fair firstStart firstChoice reading).1.trans
    (each_marginal_fair secondStart secondChoice reading).1.symm

theorem same_run_equality_probabilities (start : State) :
    predicateProbability (transition ((), false) start) (fun pair => pair.1 = pair.2) = 1 ∧
      predicateProbability (transition ((), true) start) (fun pair => pair.1 = pair.2) = 1 / 2 := by
  constructor <;> rw [predicate_probability_eq_sum_ite, Fintype.sum_prod_type] <;>
    norm_num [Fintype.sum_bool, transition, sharedFair, independentBinaryPair, fair, binaryDistribution]

end VerifiedIdent.Examples.ProbabilisticForkObservation
