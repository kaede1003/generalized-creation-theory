import VerifiedIdent.Branching.ObservationCoupling
import VerifiedIdent.Causality.BinaryPairReturn
import VerifiedIdent.Entropy.PredicateProbability

namespace VerifiedIdent.Examples.ObservationCoupling

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev LocalState := Bool × Bool
abbrev JointLaw := Distribution (Finset.univ : Finset (LocalState × LocalState))

def overlap (state : LocalState) : Bool := state.1

noncomputable def localLaw : BinaryPairLaw :=
  let fair := binaryDistribution (1 / 2) (by norm_num) (by norm_num)
  independentBinaryPair fair fair

/-- The overlap bit is shared. The private bits can be matched or drawn independently. -/
noncomputable def jointLaw (matchPrivate : Bool) : JointLaw where
  mass outcome := if outcome.1.1 = outcome.2.1 then
    if matchPrivate then (if outcome.1.2 = outcome.2.2 then 1 / 4 else 0) else 1 / 8
    else 0
  nonnegative _ _ := by split_ifs <;> norm_num
  normalized := by
    cases matchPrivate <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem each_joint_has_the_required_marginals_and_overlap (matchPrivate : Bool) :
    (∀ state, readingProbability (jointLaw matchPrivate) Prod.fst state = localLaw.mass state) ∧
    (∀ state, readingProbability (jointLaw matchPrivate) Prod.snd state = localLaw.mass state) ∧
    (∀ first second, overlap first ≠ overlap second → (jointLaw matchPrivate).mass (first, second) = 0) := by
  have marginals (state : LocalState) :
      readingProbability (jointLaw matchPrivate) Prod.fst state = localLaw.mass state ∧
      readingProbability (jointLaw matchPrivate) Prod.snd state = localLaw.mass state := by
    obtain ⟨shared, privateBit⟩ := state
    constructor <;> cases matchPrivate <;> cases shared <;> cases privateBit <;>
      norm_num [readingProbability, Finset.sum_filter, jointLaw, localLaw, independentBinaryPair,
        binaryDistribution, Fintype.sum_prod_type, Fintype.sum_bool]
  refine ⟨fun state => (marginals state).1, fun state => (marginals state).2, ?_⟩
  intro first second different
  change first.1 ≠ second.1 at different
  simp [jointLaw, different]

theorem private_agreement_probabilities :
    predicateProbability (jointLaw true) (fun pair => pair.1.2 = pair.2.2) = 1 ∧
      predicateProbability (jointLaw false) (fun pair => pair.1.2 = pair.2.2) = 1 / 2 := by
  constructor <;> rw [predicate_probability_eq_sum_ite] <;>
    norm_num [jointLaw, Fintype.sum_prod_type, Fintype.sum_bool]

noncomputable def lowerLaw : BinaryLaw := binaryDistribution (1 / 4) (by norm_num) (by norm_num)
noncomputable def higherLaw : BinaryLaw := binaryDistribution (3 / 4) (by norm_num) (by norm_num)

theorem same_positive_support_can_fail_to_couple :
    (∀ reading, 0 < lowerLaw.mass reading ∧ 0 < higherLaw.mass reading) ∧
      ¬ ∃ joint : BinaryPairLaw,
        (∀ a, readingProbability joint Prod.fst a = lowerLaw.mass a) ∧
        (∀ b, readingProbability joint Prod.snd b = higherLaw.mass b) ∧
        (∀ a b, a ≠ b → joint.mass (a, b) = 0) := by
  constructor
  · intro reading
    cases reading <;> norm_num [lowerLaw, higherLaw, binaryDistribution]
  · intro existsJoint
    have same := (exists_observation_coupling_iff_pushforward_eq lowerLaw higherLaw id id).1 existsJoint
    have atTrue := congrArg (fun law : BinaryLaw => law.mass true) same
    change readingProbability lowerLaw id true = readingProbability higherLaw id true at atTrue
    norm_num [readingProbability, Finset.sum_filter, Fintype.sum_bool, lowerLaw, higherLaw, binaryDistribution] at atTrue

theorem nonempty_zero_weight_overlap_has_a_coupling :
    let point := binaryDistribution 0 (by norm_num) (by norm_num)
    (∃ state : Bool, id state = true) ∧ readingProbability point id true = 0 ∧
      ∃ joint : BinaryPairLaw,
        (∀ a, readingProbability joint Prod.fst a = point.mass a) ∧
        (∀ b, readingProbability joint Prod.snd b = point.mass b) ∧
        (∀ a b, a ≠ b → joint.mass (a, b) = 0) := by
  intro point
  refine ⟨⟨true, rfl⟩, ?_, (exists_observation_coupling_iff_pushforward_eq point point id id).2 rfl⟩
  norm_num [readingProbability, Finset.sum_filter, Fintype.sum_bool, point, binaryDistribution]

end VerifiedIdent.Examples.ObservationCoupling
