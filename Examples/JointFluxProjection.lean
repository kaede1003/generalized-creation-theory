import GCT.Branching.JointFluxProjection

namespace GCT.Examples.JointFluxProjection

open GCT.Branching GCT.Causality GCT.Entropy
open scoped BigOperators

private noncomputable def pointRow {Cell : Type*} [DecidableEq Cell] {cells : Finset Cell}
    (chosen : Cell) (listed : chosen ∈ cells) : Distribution cells where
  mass cell := if cell = chosen then 1 else 0
  nonnegative cell _ := by split <;> norm_num
  normalized := by
    rw [Finset.sum_eq_single_of_mem chosen listed]
    · simp
    · intro cell _ different
      simp [different]

private theorem point_row_reading_mass {Cell Label : Type*} [DecidableEq Cell] [DecidableEq Label]
    {cells : Finset Cell} (chosen : Cell) (listed : chosen ∈ cells) (label : Cell → Label) (target : Label) :
    readingProbability (pointRow chosen listed) label target = if label chosen = target then 1 else 0 := by
  rw [readingProbability, Finset.sum_filter, Finset.sum_eq_single_of_mem chosen listed]
  · simp [pointRow]
  · intro cell _ different
    simp [pointRow, different]

private noncomputable def fixedAction {Flux : Type*} (_ : List (Unit × (Unit × Flux))) (_ : Unit) :
    Distribution (Finset.univ : Finset Unit) := pointDistribution ()

def twoChannelOutcome (start : Bool) : Bool × (ℕ × ℕ) := (!start, (1, if start then 1 else 0))

noncomputable def twoChannelCells (_ : Unit) : Finset (Bool × (ℕ × ℕ)) :=
  {twoChannelOutcome false, twoChannelOutcome true}

noncomputable def twoChannelKernel (action : Unit) (start : Bool) : Distribution (twoChannelCells action) :=
  pointRow (twoChannelOutcome start) (by cases start <;> simp [twoChannelCells])

def mergeState (_ : Bool) : Unit := ()

def keepFirstFlux (flux : ℕ × ℕ) : ℕ := flux.1

theorem merge_state_surjective : Function.Surjective mergeState := by
  intro state
  exact ⟨false, Subsingleton.elim _ _⟩

theorem keep_first_flux_add (carried increment : ℕ × ℕ) :
    keepFirstFlux (carried + increment) = keepFirstFlux carried + keepFirstFlux increment := rfl

theorem raw_second_channel_distinguishes_merged_starts :
    mergeState false = mergeState true ∧
      readingProbability (twoChannelKernel () false) (fun cell => cell.2.2) 0 = 1 ∧
      readingProbability (twoChannelKernel () true) (fun cell => cell.2.2) 0 = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [twoChannelKernel, point_row_reading_mass, twoChannelOutcome]

theorem two_channel_projected_mass (action : Unit) (start : Bool) (target : Unit × ℕ) :
    (projectedJointFluxRow twoChannelCells twoChannelKernel mergeState keepFirstFlux action start).mass target =
      if ((), 1) = target then 1 else 0 := by
  change readingProbability (twoChannelKernel action start) (Prod.map mergeState keepFirstFlux) target = _
  rw [twoChannelKernel, point_row_reading_mass]
  rfl

theorem two_channel_compatible :
    JointFluxProjectionCompatible twoChannelCells twoChannelKernel mergeState keepFirstFlux := by
  intro action first second _
  apply distribution_eq_of_mass
  funext target
  rw [two_channel_projected_mass, two_channel_projected_mass]

theorem keeping_second_channel_rejects_merged_state :
    ¬ JointFluxProjectionCompatible twoChannelCells twoChannelKernel mergeState Prod.snd := by
  intro compatible
  obtain ⟨same, firstMass, secondMass⟩ := raw_second_channel_distinguishes_merged_starts
  have atZero (start : Bool) :
      (projectedJointFluxRow twoChannelCells twoChannelKernel mergeState Prod.snd () start).mass ((), 0) =
        readingProbability (twoChannelKernel () start) (fun cell => cell.2.2) 0 := by
    rw [projected_joint_flux_row_mass, readingProbability, readingProbability]
    congr 1
  have sameMass := congrArg
    (fun row : Distribution (projectedJointFluxCells twoChannelCells mergeState Prod.snd ()) =>
      row.mass ((), 0)) (compatible () false true same)
  change (projectedJointFluxRow twoChannelCells twoChannelKernel mergeState Prod.snd () false).mass ((), 0) =
    (projectedJointFluxRow twoChannelCells twoChannelKernel mergeState Prod.snd () true).mass ((), 0) at sameMass
  rw [atZero, atZero, firstMass, secondMass] at sameMass
  norm_num at sameMass

noncomputable def twoChannelProjection := projectedJointFluxKernel
  twoChannelCells twoChannelKernel mergeState keepFirstFlux merge_state_surjective two_channel_compatible

theorem two_channel_projection_on_image (action : Unit) (start : Bool) :
    twoChannelProjection action (mergeState start) =
      projectedJointFluxRow twoChannelCells twoChannelKernel mergeState keepFirstFlux action start :=
  projected_joint_flux_kernel_on_image twoChannelCells twoChannelKernel mergeState keepFirstFlux
    merge_state_surjective two_channel_compatible action start

private theorem two_channel_projected_cells (action : Unit) :
    projectedJointFluxCells twoChannelCells mergeState keepFirstFlux action = {((), 1)} := by
  simp [projectedJointFluxCells, twoChannelCells, twoChannelOutcome, mergeState, keepFirstFlux]

theorem merged_two_steps_have_flux_two :
    expectedAtJointFluxStop (projectedJointFluxCells twoChannelCells mergeState keepFirstFlux)
      twoChannelProjection id fixedAction (fun _ _ => false) (fun outcome => outcome.2)
      2 [] () 0 = 2 := by
  have massOne (action : Unit) : (twoChannelProjection action ()).mass ((), 1) = 1 := by
    change (twoChannelProjection action (mergeState false)).mass ((), 1) = 1
    rw [two_channel_projection_on_image, two_channel_projected_mass]
    simp
  norm_num [expectedAtJointFluxStop, two_channel_projected_cells, fixedAction, Fintype.sum_unique, massOne]

theorem raw_two_steps_project_to_flux_two (start : Bool) :
    expectedAtJointFluxStop twoChannelCells twoChannelKernel mergeState
      (fun history state => fixedAction (projectFluxHistory keepFirstFlux history) state)
      (fun _ _ => false) (fun outcome => keepFirstFlux outcome.2)
      2 [] start (0, 0) = 2 := by
  calc
    _ = expectedAtJointFluxStop (projectedJointFluxCells twoChannelCells mergeState keepFirstFlux)
        twoChannelProjection id fixedAction (fun _ _ => false) (fun outcome => outcome.2)
        2 [] (mergeState start) (keepFirstFlux (0, 0)) :=
      expected_at_joint_flux_projection_eq twoChannelCells twoChannelKernel mergeState keepFirstFlux
        twoChannelProjection two_channel_projection_on_image keep_first_flux_add
        id fixedAction (fun _ _ => false) (fun outcome => outcome.2) 2 [] start (0, 0)
    _ = 2 := merged_two_steps_have_flux_two

noncomputable def unitIncrementCells (_ : Unit) : Finset (Unit × ℕ) := {((), 1)}

noncomputable def unitIncrementKernel (action : Unit) (_ : Unit) : Distribution (unitIncrementCells action) :=
  pointRow ((), 1) (by simp [unitIncrementCells])

def squareFlux (flux : ℕ) : ℕ := flux ^ 2

theorem square_flux_not_additive : squareFlux (1 + 1) ≠ squareFlux 1 + squareFlux 1 := by
  decide

theorem square_compatible : JointFluxProjectionCompatible unitIncrementCells unitIncrementKernel id squareFlux := by
  intro action first second same
  cases same
  rfl

noncomputable def squareProjection := projectedJointFluxKernel
  unitIncrementCells unitIncrementKernel id squareFlux Function.surjective_id square_compatible

theorem square_projection_exact_one_step (action : Unit) (start : Unit) :
    squareProjection action start = projectedJointFluxRow unitIncrementCells unitIncrementKernel id squareFlux action start :=
  projected_joint_flux_kernel_on_image unitIncrementCells unitIncrementKernel id squareFlux Function.surjective_id
    square_compatible action start

private theorem square_projected_cells (action : Unit) :
    projectedJointFluxCells unitIncrementCells id squareFlux action = {((), 1)} := by
  simp [projectedJointFluxCells, unitIncrementCells, squareFlux]

theorem square_projected_step_still_has_unit_flux (action start : Unit) :
    (squareProjection action start).mass ((), 1) = 1 := by
  rw [square_projection_exact_one_step]
  change readingProbability (unitIncrementKernel action start) (Prod.map id squareFlux) ((), 1) = 1
  rw [unitIncrementKernel, point_row_reading_mass]
  norm_num [squareFlux]

theorem square_of_raw_two_step_total_is_four :
    expectedAtJointFluxStop unitIncrementCells unitIncrementKernel id fixedAction (fun _ _ => false)
      (fun outcome => squareFlux outcome.2) 2 [] () 0 = 4 := by
  norm_num [expectedAtJointFluxStop, fixedAction, Fintype.sum_unique, unitIncrementCells,
    unitIncrementKernel, pointRow, squareFlux]

theorem two_step_total_of_squared_increments_is_two :
    expectedAtJointFluxStop (projectedJointFluxCells unitIncrementCells id squareFlux)
      squareProjection id fixedAction (fun _ _ => false) (fun outcome => outcome.2)
      2 [] () 0 = 2 := by
  norm_num [expectedAtJointFluxStop, square_projected_cells, fixedAction, Fintype.sum_unique,
    square_projected_step_still_has_unit_flux]

end GCT.Examples.JointFluxProjection
