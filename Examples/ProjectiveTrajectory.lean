import VerifiedIdent.Branching.ProjectiveTrajectory
import VerifiedIdent.Branching.SnapshotInitialization

namespace VerifiedIdent.Examples.ProjectiveTrajectory

open Finset VerifiedIdent.Branching VerifiedIdent.Branching.ProjectiveLaw MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Each scale stores a date, a public prefix, and the same persistent hidden bit. -/
abbrev Scale (n : ℕ) := Bool × PathPrefix Bool n × Bool

noncomputable def truncate (n : ℕ) (x : Scale (n + 1)) : Scale n :=
  (x.1, restrict₂ (π := fun _ => Bool) (Iic_subset_Iic.mpr (Nat.le_succ n)) x.2.1, x.2.2)

theorem truncate_surjective (n : ℕ) : Function.Surjective (truncate n) := by
  intro x
  refine ⟨(x.1, fun i => if h : i.val ≤ n then x.2.1 ⟨i.val, mem_Iic.mpr h⟩ else false, x.2.2),
    ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  change (if h : i.val ≤ n then x.2.1 ⟨i.val, mem_Iic.mpr h⟩ else false) = x.2.1 i
  simp [mem_Iic.mp i.property]

abbrev Action := Bool

namespace Action

abbrev stay : Action := false

abbrev randomize : Action := true

end Action

noncomputable def flipLevel {n : ℕ} (x : Scale n) : Scale n := (x.1, fun i => !x.2.1 i, x.2.2)

theorem flipLevel_ne {n : ℕ} (x : Scale n) : flipLevel x ≠ x := by
  intro equal
  let first : Iic n := ⟨0, mem_Iic.mpr (Nat.zero_le n)⟩
  have contradiction := congrArg (fun y : Scale n => y.2.1 first) equal
  change Bool.not (x.2.1 first) = x.2.1 first at contradiction
  cases h : x.2.1 first <;> simp [h] at contradiction

private noncomputable def halfDiracs {E : Type*} [MeasurableSpace E] (x y : E) : Measure E :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y

private instance {E : Type*} [MeasurableSpace E] (x y : E) :
    IsProbabilityMeasure (halfDiracs x y) := by
  constructor
  simpa [halfDiracs, Measure.add_apply, Measure.smul_apply] using ENNReal.add_halves 1

private theorem halfDiracs_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {f : E → F} (hf : Measurable f) (x y : E) :
    (halfDiracs x y).map f = halfDiracs (f x) (f y) := by
  simp [halfDiracs, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_dirac hf]

private theorem halfDiracs_atoms {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {x y : E} (different : x ≠ y) :
    halfDiracs x y {x} = 1 / 2 ∧ halfDiracs x y {y} = 1 / 2 := by
  simp [halfDiracs, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.indicator_apply, different, Ne.symm different]

private noncomputable def binaryStep {E : Type*} [MeasurableSpace E] {flip : E → E}
    (measurableFlip : Measurable flip) : Action → Kernel E E
  | false => Kernel.id
  | true => ⟨fun x => halfDiracs x (flip x), by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      simp only [halfDiracs, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      have h : Measurable (fun x : E => Measure.dirac x s) :=
        (Measure.measurable_coe hs).comp Measure.measurable_dirac
      exact (h.const_mul _).add ((h.comp measurableFlip).const_mul _)⟩

private instance {E : Type*} [MeasurableSpace E] {flip : E → E}
    (measurableFlip : Measurable flip) (action : Action) :
    IsMarkovKernel (binaryStep measurableFlip action) := by
  cases action with
  | false => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | true => exact ⟨fun x => inferInstanceAs (IsProbabilityMeasure (halfDiracs x (flip x)))⟩

private theorem binaryStep_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {flipE : E → E} {flipF : F → F} (measurableE : Measurable flipE)
    (measurableF : Measurable flipF) {f : E → F} (hf : Measurable f)
    (commutes : ∀ x, f (flipE x) = flipF (f x)) (action : Action) (x : E) :
    (binaryStep measurableE action x).map f = binaryStep measurableF action (f x) := by
  cases action with
  | false => simpa only [binaryStep, Kernel.id_apply] using Measure.map_dirac hf x
  | true =>
    change (halfDiracs x (flipE x)).map f = halfDiracs (f x) (flipF (f x))
    rw [halfDiracs_map hf, commutes]

/-- The random instruction independently chooses a fair coin on each step to decide whether to
flip all public bits. The stay instruction leaves the state unchanged. -/
noncomputable def step (n : ℕ) : Action → Kernel (Scale n) (Scale n) :=
  binaryStep (measurable_of_finite (@flipLevel n))

instance (n : ℕ) (action : Action) : IsMarkovKernel (step n action) := by
  unfold step
  infer_instance

theorem randomize_flip_probability (n : ℕ) (x : Scale n) :
    step n .randomize x {flipLevel x} = 1 / 2 :=
  (halfDiracs_atoms (flipLevel_ne x).symm).2

theorem step_rows_agree (n : ℕ) (action : Action) (x : Scale (n + 1)) :
    (step (n + 1) action x).map (truncate n) = step n action (truncate n x) :=
  binaryStep_map (measurable_of_finite (@flipLevel (n + 1))) (measurable_of_finite (@flipLevel n))
    (measurable_of_finite (truncate n)) (fun _ => rfl) action x

abbrev State := Compatible truncate

noncomputable def start (hidden : Bool) : State :=
  ⟨fun _ => (true, fun _ => false, hidden), fun _ => rfl⟩

noncomputable def date (x : State) : Bool := (coordinate truncate 0 x).1

noncomputable def savedSnapshot : Bool × ((n : ℕ) → Scale n) :=
  (true, fun _ => (true, fun _ => false, false))

theorem saved_snapshot_attained :
    ∃ x : State, datedSnapshot date (coordinate truncate) x = savedSnapshot :=
  ⟨start false, rfl⟩

noncomputable def initialMarginal (n : ℕ) : Measure (Scale n) :=
  halfDiracs (coordinate truncate n (start false)) (coordinate truncate n (start true))

instance (n : ℕ) : IsProbabilityMeasure (initialMarginal n) := by
  unfold initialMarginal
  infer_instance

theorem initialMarginal_consistent (n : ℕ) :
    (initialMarginal (n + 1)).map (truncate n) = initialMarginal n := by
  unfold initialMarginal
  simp only [halfDiracs_map (measurable_of_finite (truncate n)), project_coordinate truncate]

private theorem exists_initialLaw :
    ∃! law : Measure State,
      IsProbabilityMeasure law ∧ ∀ n, law.map (coordinate truncate n) = initialMarginal n :=
  exists_unique_initial_law truncate truncate_surjective initialMarginal initialMarginal_consistent

/-- The WP-C2 common initial law selected by the prescribed local two-atom marginals. -/
noncomputable def initialLaw : Measure State := Classical.choose exists_initialLaw.exists

instance : IsProbabilityMeasure initialLaw :=
  (Classical.choose_spec exists_initialLaw.exists).1

theorem initialLaw_marginal (n : ℕ) : initialLaw.map (coordinate truncate n) = initialMarginal n :=
  (Classical.choose_spec exists_initialLaw.exists).2 n

private theorem start_false_ne_true : start false ≠ start true := by
  intro equal
  exact Bool.noConfusion (congrArg (fun x : State => (coordinate truncate 0 x).2.2) equal)

theorem initialLaw_two_atoms :
    initialLaw {start false} = 1 / 2 ∧ initialLaw {start true} = 1 / 2 := by
  rw [show initialLaw = halfDiracs (start false) (start true) from
    law_eq_of_coordinate_laws truncate _ _ fun n =>
      (initialLaw_marginal n).trans ((halfDiracs_map (measurable_coordinate truncate n) _ _).symm)]
  exact halfDiracs_atoms start_false_ne_true

/-- The same public-bit flip acts simultaneously on every compatible coordinate. -/
noncomputable def flipState (x : State) : State :=
  ⟨fun n => flipLevel (coordinate truncate n x), fun n =>
    congrArg flipLevel (project_coordinate truncate n x)⟩

private theorem measurable_flipState : Measurable flipState :=
  Measurable.subtype_mk <| measurable_pi_lambda _ fun n =>
    (measurable_of_finite (@flipLevel n)).comp (measurable_coordinate truncate n)

/-- The common kernel built from exact commutation at every scale. -/
noncomputable def commonStep : Action → Kernel State State :=
  globalTransition truncate truncate_surjective step step_rows_agree

instance (action : Action) : IsMarkovKernel (commonStep action) := by
  unfold commonStep
  infer_instance

private theorem commonStep_eq_binaryStep (action : Action) :
    commonStep action = binaryStep measurable_flipState action := by
  symm
  exact globalTransition_unique truncate truncate_surjective step step_rows_agree action _
    fun n x => binaryStep_map measurable_flipState (measurable_of_finite (@flipLevel n))
      (measurable_coordinate truncate n) (fun _ => rfl) action x

theorem common_randomize_flip_probability (x : State) :
    commonStep .randomize x {flipState x} = 1 / 2 := by
  have distinct : flipState x ≠ x := by
    intro equal
    exact flipLevel_ne (coordinate truncate 0 x) (congrArg (coordinate truncate 0) equal)
  rw [commonStep_eq_binaryStep]
  exact (halfDiracs_atoms distinct.symm).2

/-- The public readout records the date and jointly reads all public prefixes. -/
abbrev PublicReadout := Bool × ((n : ℕ) → PathPrefix Bool n)

noncomputable def publicReadout (x : State) : PublicReadout :=
  (date x, fun n => (coordinate truncate n x).2.1)

private theorem measurable_date : Measurable date :=
  measurable_fst.comp (measurable_coordinate truncate 0)

theorem measurable_publicReadout : Measurable publicReadout :=
  measurable_date.prodMk (measurable_pi_lambda _ fun n =>
    (measurable_fst.comp measurable_snd).comp (measurable_coordinate truncate n))

private noncomputable def flipPublic (r : PublicReadout) : PublicReadout :=
  (r.1, fun n i => !r.2 n i)

private theorem measurable_flipPublic : Measurable flipPublic :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun i =>
    (measurable_of_finite Bool.not).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply n).comp measurable_snd)))

noncomputable def publicStep : Action → Kernel PublicReadout PublicReadout :=
  binaryStep measurable_flipPublic

instance (action : Action) : IsMarkovKernel (publicStep action) := by
  unfold publicStep
  infer_instance

theorem public_readout_commutes (action : Action) (x : State) :
    (commonStep action x).map publicReadout = publicStep action (publicReadout x) := by
  rw [commonStep_eq_binaryStep]
  exact binaryStep_map measurable_flipState measurable_flipPublic measurable_publicReadout
    (fun _ => rfl) action x

private noncomputable def conflictingCoarse (action : Action) : Kernel (Scale 0) (Scale 0) :=
  ⟨fun x => if x.2.2 then step 0 action x else step 0 .stay x, measurable_of_finite _⟩

/-- At scale zero, the modified instruction stays put when the hidden bit is false. -/
noncomputable def conflictingStep : (n : ℕ) → Action → Kernel (Scale n) (Scale n)
  | 0 => conflictingCoarse
  | n + 1 => step (n + 1)

instance (n : ℕ) (action : Action) : IsMarkovKernel (conflictingStep n action) := by
  cases n with
  | zero =>
    constructor
    intro x
    change IsProbabilityMeasure (if x.2.2 then step 0 action x else step 0 .stay x)
    split <;> infer_instance
  | succ n =>
    exact inferInstanceAs (IsMarkovKernel (step (n + 1) action))

theorem conflicting_step_agrees_at_hidden_true :
    let x := start true
    (conflictingStep 1 .randomize (coordinate truncate 1 x)).map (truncate 0) =
      conflictingStep 0 .randomize (coordinate truncate 0 x) := by
  change (step 1 .randomize (coordinate truncate 1 (start true))).map (truncate 0) =
    step 0 .randomize (coordinate truncate 0 (start true))
  rw [step_rows_agree, project_coordinate truncate]

theorem conflicting_step_masses :
    let x := start false
    let changed := {flipLevel (coordinate truncate 0 x)}
    ((conflictingStep 1 .randomize (coordinate truncate 1 x)).map (truncate 0)) changed = 1 / 2 ∧
      conflictingStep 0 .randomize (coordinate truncate 0 x) changed = 0 := by
  dsimp only
  change ((step 1 .randomize (coordinate truncate 1 (start false))).map (truncate 0))
      {flipLevel (coordinate truncate 0 (start false))} = 1 / 2 ∧
    Kernel.id (coordinate truncate 0 (start false)) {flipLevel (coordinate truncate 0 (start false))} = 0
  rw [step_rows_agree, project_coordinate truncate, randomize_flip_probability, Kernel.id_apply]
  simp [Measure.dirac_apply, Set.indicator_apply, (flipLevel_ne (coordinate truncate 0 (start false))).symm]

theorem conflicting_step_no_common_kernel : ¬ ∃ global : Kernel State State,
    ∀ n x, (global x).map (coordinate truncate n) =
      conflictingStep n .randomize (coordinate truncate n x) := by
  rintro ⟨global, marginals⟩
  have required := commutingRows_at_state_of_marginals truncate conflictingStep .randomize
    (start false) global (fun n => marginals n (start false)) 0
  have mass := congrArg (fun law : Measure (Scale 0) =>
    law {flipLevel (coordinate truncate 0 (start false))}) required
  dsimp only at mass
  rw [conflicting_step_masses.1, conflicting_step_masses.2] at mass
  exact (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0) mass

private theorem measurable_path_readout {Readout : Type*} [MeasurableSpace Readout]
    {read : State → Readout} (hr : Measurable read) :
    Measurable (fun (path : ℕ → State) t => read (path t)) :=
  measurable_pi_lambda _ fun t => hr.comp (measurable_pi_apply t)

noncomputable def trajectory (schedule : ℕ → Action) : Kernel State (ℕ → State) :=
  globalTrajectoryKernel truncate truncate_surjective step step_rows_agree schedule

instance (schedule : ℕ → Action) : IsMarkovKernel (trajectory schedule) := by
  unfold trajectory
  infer_instance

theorem trajectory_projection (schedule : ℕ → Action) (n : ℕ) (x : State) :
    (trajectory schedule x).map (fun path t => coordinate truncate n (path t)) =
      scheduledTrajectoryKernel (step n) schedule (coordinate truncate n x) :=
  globalTrajectory_projection truncate truncate_surjective step step_rows_agree schedule n x

noncomputable def mixedTrajectory (schedule : ℕ → Action) : Measure (ℕ → State) :=
  trajectory schedule ∘ₘ initialLaw

instance (schedule : ℕ → Action) : IsProbabilityMeasure (mixedTrajectory schedule) := by
  unfold mixedTrajectory
  infer_instance

theorem mixed_trajectory_projection (schedule : ℕ → Action) (n : ℕ) :
    (mixedTrajectory schedule).map (fun path t => coordinate truncate n (path t)) =
      scheduledTrajectoryKernel (step n) schedule ∘ₘ initialMarginal n := by
  rw [← initialLaw_marginal n]
  exact globalTrajectory_mixture_projection truncate truncate_surjective step step_rows_agree
    schedule initialLaw n

theorem mixed_trajectory_zero (schedule : ℕ → Action) :
    (mixedTrajectory schedule).map (fun path => path 0) = initialLaw :=
  globalTrajectory_initial truncate truncate_surjective step step_rows_agree schedule initialLaw

noncomputable def publicTrajectory (schedule : ℕ → Action) (x : State) :
    Measure (ℕ → PublicReadout) :=
  (trajectory schedule x).map (fun path t => publicReadout (path t))

theorem public_trajectory_projection (schedule : ℕ → Action) (x : State) :
    publicTrajectory schedule x = scheduledTrajectoryKernel publicStep schedule (publicReadout x) := by
  have projected := scheduledTrajectoryKernel_map commonStep publicStep schedule
    measurable_publicReadout public_readout_commutes
  have row := DFunLike.congr_fun projected x
  rwa [Kernel.map_apply _ (measurable_path_readout measurable_publicReadout), Kernel.comap_apply] at row

/-- Opening every public prefix together gives the same full path law for the two starts. -/
theorem hidden_starts_public_trajectory_eq (schedule : ℕ → Action) :
    publicTrajectory schedule (start false) = publicTrajectory schedule (start true) := by
  rw [public_trajectory_projection, public_trajectory_projection]
  rfl

noncomputable def hidden (x : State) : Bool := (coordinate truncate 0 x).2.2

private theorem measurable_hidden : Measurable hidden :=
  (measurable_snd.comp measurable_snd).comp (measurable_coordinate truncate 0)

theorem common_step_preserves_date_hidden (action : Action) (x : State) :
    (commonStep action x).map (fun state => (date state, hidden state)) =
      Measure.dirac (date x, hidden x) := by
  rw [commonStep_eq_binaryStep]
  have retained : Measurable (fun state => (date state, hidden state)) :=
    measurable_date.prodMk measurable_hidden
  cases action with
  | false => simpa only [binaryStep, Kernel.id_apply] using Measure.map_dirac retained x
  | true =>
    change (halfDiracs x (flipState x)).map (fun state => (date state, hidden state)) = _
    rw [halfDiracs_map retained]
    change halfDiracs (date x, hidden x) (date x, hidden x) = _
    rw [halfDiracs, ← add_smul, ENNReal.add_halves, one_smul]

noncomputable def expandedReadout (x : State) : PublicReadout × Bool :=
  (publicReadout x, hidden x)

private theorem measurable_expandedReadout : Measurable expandedReadout :=
  measurable_publicReadout.prodMk measurable_hidden

noncomputable def expandedTrajectory (schedule : ℕ → Action) (x : State) :
    Measure (ℕ → PublicReadout × Bool) :=
  (trajectory schedule x).map (fun path t => expandedReadout (path t))

private theorem expanded_time_zero_marginal (schedule : ℕ → Action) (x : State) :
    (expandedTrajectory schedule x).map (fun path => (path 0).2) = Measure.dirac (hidden x) := by
  have measurableBit : Measurable (fun path : ℕ → PublicReadout × Bool => (path 0).2) :=
    measurable_snd.comp (measurable_pi_apply 0)
  rw [expandedTrajectory, Measure.map_map measurableBit
    (measurable_path_readout measurable_expandedReadout)]
  change (trajectory schedule x).map (hidden ∘ (fun path => path 0)) = _
  rw [← Measure.map_map measurable_hidden (measurable_pi_apply 0), trajectory,
    globalTrajectory_fixed_zero, Measure.map_dirac measurable_hidden]

/-- Reading the hidden bit distinguishes the two starts by an event at time zero. -/
theorem expanded_hidden_time_zero (schedule : ℕ → Action) :
    expandedTrajectory schedule (start false) {path | (path 0).2 = true} = 0 ∧
      expandedTrajectory schedule (start true) {path | (path 0).2 = true} = 1 := by
  have measurableBit : Measurable (fun path : ℕ → PublicReadout × Bool => (path 0).2) :=
    measurable_snd.comp (measurable_pi_apply 0)
  change expandedTrajectory schedule (start false) (_ ⁻¹' {true}) = 0 ∧
    expandedTrajectory schedule (start true) (_ ⁻¹' {true}) = 1
  rw [← Measure.map_apply measurableBit (measurableSet_singleton true),
    ← Measure.map_apply measurableBit (measurableSet_singleton true),
    expanded_time_zero_marginal, expanded_time_zero_marginal]
  change Measure.dirac false {true} = 0 ∧ Measure.dirac true {true} = 1
  simp [Measure.dirac_apply, Set.indicator_apply]

theorem hidden_starts_expanded_trajectory_ne (schedule : ℕ → Action) :
    expandedTrajectory schedule (start false) ≠ expandedTrajectory schedule (start true) := by
  intro equal
  have masses := expanded_hidden_time_zero schedule
  rw [equal, masses.2] at masses
  exact one_ne_zero masses.1

end VerifiedIdent.Examples.ProjectiveTrajectory
