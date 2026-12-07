import VerifiedIdent.Branching.ControlledObservationCoupling
import VerifiedIdent.Causality.BinaryReturn

namespace VerifiedIdent.Examples.ControlledObservationCoupling

open VerifiedIdent.Branching VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev LeftState := Bool × Bool
abbrev RightState := Bool

noncomputable def sharedRow (command : Bool) : BinaryLaw :=
  if command then binaryDistribution (3 / 4) (by norm_num) (by norm_num)
  else binaryDistribution (1 / 4) (by norm_num) (by norm_num)

noncomputable def leftKernel (command : Bool) (_ : LeftState) : Distribution (Finset.univ : Finset LeftState) :=
  pushforwardDistribution (sharedRow command) (fun bit => (bit, command)) Finset.univ
    (fun _ _ => Finset.mem_univ _)

noncomputable def rightKernel (command : Bool) (_ : RightState) : BinaryLaw := sharedRow command

noncomputable def conflictingRightKernel (command : Bool) (_ : RightState) : BinaryLaw := sharedRow (!command)

theorem next_overlap_laws_agree (command : Bool) (left : LeftState) (right : RightState) (reading : Bool) :
    readingProbability (leftKernel command left) Prod.fst reading =
      readingProbability (rightKernel command right) id reading := by
  rw [leftKernel, reading_probability_pushforward]
  rfl

private theorem left_controlled_path_probability :
    traceProbability leftKernel id (false, false) [(false, (true, false)), (true, (false, true))] = 1 / 16 := by
  norm_num [traceProbability, leftKernel, pushforwardDistribution, readingProbability, sharedRow,
    binaryDistribution, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

abbrev JointState := CompatibleState (Prod.fst : LeftState → Bool) (id : RightState → Bool)
abbrev JointKernel := Bool → JointState → Distribution (Finset.univ : Finset JointState)

noncomputable def initial : JointState := ⟨((false, false), false), rfl⟩

theorem left_projection_recovers_joint_state : Function.Injective (fun state : JointState => state.val.1) := by
  intro first second same
  apply Subtype.ext
  apply Prod.ext same
  exact first.property.symm.trans ((congrArg Prod.fst same).trans second.property)

theorem exists_joint_coupling_with_positive_two_step_path :
    ∃ joint : JointKernel,
      (∀ command start next, readingProbability (joint command start) (fun state => state.val.1) next =
        (leftKernel command start.val.1).mass next) ∧
      (∀ command start next, readingProbability (joint command start) (fun state => state.val.2) next =
        (rightKernel command start.val.2).mass next) ∧
      traceProbability joint (fun state => state.val.1) initial
        [(false, (true, false)), (true, (false, true))] = 1 / 16 := by
  obtain ⟨joint, leftRows, rightRows⟩ :=
    (exists_controlled_observation_coupling_iff leftKernel rightKernel Prod.fst id).2
      (fun command start reading => next_overlap_laws_agree command start.val.1 start.val.2 reading)
  refine ⟨joint, leftRows, rightRows, ?_⟩
  exact (trace_probability_eq_of_transition_projection joint leftKernel (fun state => state.val.1)
    leftRows id initial _).trans left_controlled_path_probability

theorem incompatible_next_laws_from_shared_start :
    readingProbability (leftKernel false initial.val.1) Prod.fst true = 1 / 4 ∧
      readingProbability (conflictingRightKernel false initial.val.2) id true = 3 / 4 := by
  constructor <;> norm_num [initial, leftKernel, conflictingRightKernel, sharedRow, binaryDistribution,
    pushforwardDistribution, readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

theorem no_controlled_coupling_for_conflicting_next_rows :
    ¬ ∃ joint : JointKernel,
      (∀ command start next, readingProbability (joint command start) (fun state => state.val.1) next =
        (leftKernel command start.val.1).mass next) ∧
      (∀ command start next, readingProbability (joint command start) (fun state => state.val.2) next =
        (conflictingRightKernel command start.val.2).mass next) := by
  intro joint
  have same := (exists_controlled_observation_coupling_iff leftKernel conflictingRightKernel Prod.fst id).1
    joint false initial true
  rw [incompatible_next_laws_from_shared_start.1, incompatible_next_laws_from_shared_start.2] at same
  norm_num at same

end VerifiedIdent.Examples.ControlledObservationCoupling
