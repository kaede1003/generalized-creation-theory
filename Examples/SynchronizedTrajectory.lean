import VerifiedIdent.Branching.InfiniteTrace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

namespace VerifiedIdent.Examples.SynchronizedTrajectory

open MeasureTheory Set
open scoped ENNReal

abbrev Seed := Bool × Bool × Bool
abbrev Schedule := ℕ → Bool
abbrev LocalPath := ℕ → Bool
abbrev JointPath := ℕ → Bool × Bool

noncomputable def fairBit : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure fairBit := by
  constructor
  simpa [fairBit, Measure.add_apply, Measure.smul_apply] using ENNReal.add_halves 1

theorem fair_bit_atom (bit : Bool) : fairBit {bit} = 1 / 2 := by
  cases bit <;> simp [fairBit, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]

/-- U, V and W are independently drawn from the same fair Boolean law. -/
noncomputable def seedLaw : Measure Seed :=
  fairBit.prod (fairBit.prod fairBit)

instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

theorem seed_atom (seed : Seed) : seedLaw {seed} = 1 / 8 := by
  rcases seed with ⟨u, v, w⟩
  rw [seedLaw, ← singleton_prod_singleton, Measure.prod_prod, ← singleton_prod_singleton,
    Measure.prod_prod, fair_bit_atom, fair_bit_atom, fair_bit_atom]
  rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, one_mul,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
  norm_num

private noncomputable def flipU : Seed ≃ Seed where
  toFun seed := (!seed.1, seed.2)
  invFun seed := (!seed.1, seed.2)
  left_inv seed := by simp
  right_inv seed := by simp

private theorem map_flip_u : seedLaw.map flipU = seedLaw := by
  apply Measure.ext_of_singleton
  intro seed
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have preimage : flipU ⁻¹' {seed} = {flipU.symm seed} := by
    ext other
    simp only [mem_preimage, mem_singleton_iff]
    exact flipU.apply_eq_iff_eq_symm_apply
  rw [preimage, seed_atom, seed_atom]

private theorem map_eq_of_flip_u {Output : Type*} [MeasurableSpace Output]
    {first second : Seed → Output} (flip : first ∘ flipU = second) :
    seedLaw.map first = seedLaw.map second := by
  rw [← flip, ← Measure.map_map (measurable_of_countable first) (measurable_of_countable _),
    map_flip_u]

private noncomputable def leftBase (seed : Seed) : LocalPath
  | 0 => seed.1
  | 1 => seed.2.1
  | _ + 2 => false

private noncomputable def rightBase (mode : Bool) (seed : Seed) : LocalPath
  | 0 => seed.2.2
  | 1 => seed.1 ^^ mode
  | _ + 2 => false

noncomputable def leftPath (left : Schedule) (seed : Seed) : LocalPath :=
  fun time => leftBase seed time ^^ left time

noncomputable def rightPath (mode : Bool) (right : Schedule) (seed : Seed) : LocalPath :=
  fun time => rightBase mode seed time ^^ right time

noncomputable def jointPath (mode : Bool) (left right : Schedule) (seed : Seed) : JointPath :=
  fun time => (leftPath left seed time, rightPath mode right seed time)

noncomputable def jointLaw (mode : Bool) (left right : Schedule) : Measure JointPath :=
  seedLaw.map (jointPath mode left right)

instance (mode : Bool) (left right : Schedule) :
    IsProbabilityMeasure (jointLaw mode left right) :=
  isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

private noncomputable def projectLeft (path : JointPath) : LocalPath :=
  fun time => (path time).1

private noncomputable def projectRight (path : JointPath) : LocalPath :=
  fun time => (path time).2

private theorem measurable_project_left : Measurable projectLeft :=
  measurable_pi_lambda _ fun time => measurable_fst.comp (measurable_pi_apply time)

private theorem measurable_project_right : Measurable projectRight :=
  measurable_pi_lambda _ fun time => measurable_snd.comp (measurable_pi_apply time)

noncomputable def leftLaw (mode : Bool) (left right : Schedule) : Measure LocalPath :=
  (jointLaw mode left right).map projectLeft

noncomputable def rightLaw (mode : Bool) (left right : Schedule) : Measure LocalPath :=
  (jointLaw mode left right).map projectRight

noncomputable def instantaneousLaw (mode : Bool) (left right : Schedule) (time : ℕ) :
    Measure (Bool × Bool) :=
  (jointLaw mode left right).map fun path => path time

private theorem left_law_from_seed (mode : Bool) (left right : Schedule) :
    leftLaw mode left right = seedLaw.map (leftPath left) := by
  rw [leftLaw, jointLaw, Measure.map_map measurable_project_left (measurable_of_countable _)]
  rfl

private theorem right_law_from_seed (mode : Bool) (left right : Schedule) :
    rightLaw mode left right = seedLaw.map (rightPath mode right) := by
  rw [rightLaw, jointLaw, Measure.map_map measurable_project_right (measurable_of_countable _)]
  rfl

/-- Each projection is an equality of measures on the entire infinite path space. -/
theorem local_path_laws_agree (left right : Schedule) :
    leftLaw false left right = leftLaw true left right ∧
      rightLaw false left right = rightLaw true left right := by
  simp only [left_law_from_seed, right_law_from_seed, true_and]
  apply map_eq_of_flip_u
  funext seed time
  match time with
  | 0 => rfl
  | 1 => simp [Function.comp_apply, rightPath, rightBase, flipU, Bool.xor_false, Bool.xor_true]
  | _ + 2 => rfl

/-- At every matched time the two flags have the same paired law in the two modes. -/
theorem instantaneous_laws_agree (left right : Schedule) (time : ℕ) :
    instantaneousLaw false left right time = instantaneousLaw true left right time := by
  simp only [instantaneousLaw, jointLaw,
    Measure.map_map (measurable_pi_apply time) (measurable_of_countable _)]
  match time with
  | 0 => rfl
  | 1 =>
    apply map_eq_of_flip_u
    funext seed
    simp [Function.comp_apply, jointPath, leftPath, leftBase, rightPath, rightBase, flipU,
      Bool.xor_false, Bool.xor_true]
  | _ + 2 => rfl

/-- Compare the right record at time one to the left record at time zero after undoing each action. -/
noncomputable def crossTimeAgreement (left right : Schedule) : Set JointPath :=
  {path | ((path 1).2 ^^ right 1) = ((path 0).1 ^^ left 0)}

theorem measurable_cross_time_agreement (left right : Schedule) :
    MeasurableSet (crossTimeAgreement left right) := by
  have leftAtZero : Measurable fun path : JointPath => (path 0).1 :=
    measurable_fst.comp (measurable_pi_apply 0)
  have rightAtOne : Measurable fun path : JointPath => (path 1).2 :=
    measurable_snd.comp (measurable_pi_apply 1)
  refine measurableSet_eq_fun_of_countable ?_ ?_
  · exact (measurable_of_countable (fun bit : Bool => bit ^^ right 1)).comp rightAtOne
  · exact (measurable_of_countable (fun bit : Bool => bit ^^ left 0)).comp leftAtZero

private theorem undo_action (bit action : Bool) : (bit ^^ action) ^^ action = bit := by
  cases bit <;> cases action <;> decide

/-- The action-corrected cross-time event distinguishes the full synchronized trajectories. -/
theorem cross_time_agreement_probability (left right : Schedule) :
    jointLaw false left right (crossTimeAgreement left right) = 1 ∧
      jointLaw true left right (crossTimeAgreement left right) = 0 := by
  have inverse (mode : Bool) :
      jointPath mode left right ⁻¹' crossTimeAgreement left right =
        if mode then ∅ else univ := by
    ext seed
    cases mode <;>
      simp [crossTimeAgreement, jointPath, leftPath, leftBase, rightPath, rightBase, undo_action,
        Bool.xor_false, Bool.xor_true]
  simp only [jointLaw, Measure.map_apply (measurable_of_countable _)
    (measurable_cross_time_agreement left right), inverse]
  simp

theorem joint_laws_differ (left right : Schedule) :
    jointLaw false left right ≠ jointLaw true left right := by
  intro equal
  obtain ⟨first, second⟩ := cross_time_agreement_probability left right
  rw [equal, second] at first
  exact zero_ne_one first

/-- The time-two records show that the scheduled local actions change observable probabilities. -/
noncomputable def trueAtTwo : Set LocalPath := {path | path 2 = true}

theorem local_action_at_two (mode : Bool) (left right : Schedule) :
    leftLaw mode left right trueAtTwo = (if left 2 then 1 else 0) ∧
      rightLaw mode left right trueAtTwo = (if right 2 then 1 else 0) := by
  have evaluate : Measurable (fun path : LocalPath => path 2) := measurable_pi_apply 2
  have measurableEvent : MeasurableSet trueAtTwo := evaluate (measurableSet_singleton true)
  have leftPreimage : leftPath left ⁻¹' trueAtTwo = if left 2 then univ else ∅ := by
    ext seed
    cases action : left 2 <;> simp [trueAtTwo, leftPath, leftBase, Bool.false_xor, action]
  have rightPreimage : rightPath mode right ⁻¹' trueAtTwo = if right 2 then univ else ∅ := by
    ext seed
    cases action : right 2 <;> simp [trueAtTwo, rightPath, rightBase, Bool.false_xor, action]
  rw [left_law_from_seed, right_law_from_seed, Measure.map_apply (measurable_of_countable _)
    measurableEvent, Measure.map_apply (measurable_of_countable _) measurableEvent,
    leftPreimage, rightPreimage]
  cases left 2 <;> cases right 2 <;> simp

/-- The left observer sends its time-zero observation with its own action undone. -/
noncomputable def leftTransfer (left : Schedule) (path : LocalPath) : Bool :=
  path 0 ^^ left 0

/-- The right observer uses its private bit at time zero and the received bit at time one. -/
noncomputable def rightFromTransfer (mode : Bool) (right : Schedule) (privateBit received : Bool) : LocalPath
  | 0 => privateBit ^^ right 0
  | 1 => (received ^^ mode) ^^ right 1
  | time + 2 => false ^^ right (time + 2)

noncomputable def transferPath (mode : Bool) (left right : Schedule) (seed : Seed) : JointPath :=
  let leftRecord := leftPath left seed
  let rightRecord := rightFromTransfer mode right seed.2.2 (leftTransfer left leftRecord)
  fun time => (leftRecord time, rightRecord time)

noncomputable def transferLaw (mode : Bool) (left right : Schedule) : Measure JointPath :=
  seedLaw.map (transferPath mode left right)

/-- The shared input and the same-level transfer agree even on each individual seed and schedule. -/
theorem transfer_path_eq_joint_path (mode : Bool) (left right : Schedule) (seed : Seed) :
    transferPath mode left right seed = jointPath mode left right seed := by
  funext time
  match time with
  | 0 => rfl
  | 1 => simp [transferPath, leftTransfer, rightFromTransfer, jointPath, leftPath, leftBase,
      rightPath, rightBase, undo_action]
  | _ + 2 => rfl

theorem transfer_law_eq_joint_law (mode : Bool) (left right : Schedule) :
    transferLaw mode left right = jointLaw mode left right := by
  unfold transferLaw jointLaw
  rw [funext (transfer_path_eq_joint_path mode left right)]

/-- Prefix comparisons also agree at every horizon for the two realizations. -/
theorem transfer_prefix_laws_agree (mode : Bool) (left right : Schedule) (last : ℕ) :
    VerifiedIdent.Branching.pathPrefixLaw (transferLaw mode left right) last =
      VerifiedIdent.Branching.pathPrefixLaw (jointLaw mode left right) last := by
  rw [transfer_law_eq_joint_law]

end VerifiedIdent.Examples.SynchronizedTrajectory
