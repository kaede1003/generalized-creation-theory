import GCT.Branching.QuotientFlux

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {FineState : Type u} {CoarseState : Type v} {Action : Type w}
variable {FineFlux : Type x} {CoarseFlux : Type y} {Readout : Type z}
variable [DecidableEq (CoarseState × CoarseFlux)]

noncomputable def projectedJointFluxCells (fineCells : Action → Finset (FineState × FineFlux))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux)
    (action : Action) : Finset (CoarseState × CoarseFlux) :=
  (fineCells action).image (Prod.map projectState projectFlux)

noncomputable def projectedJointFluxRow (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux) (action : Action)
    (start : FineState) : Distribution (projectedJointFluxCells fineCells projectState projectFlux action) :=
  pushforwardDistribution (fineKernel action start) (Prod.map projectState projectFlux)
    (projectedJointFluxCells fineCells projectState projectFlux action)
    (fun _ listed => Finset.mem_image_of_mem _ listed)

theorem projected_joint_flux_row_mass (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux) (action : Action)
    (start : FineState) (target : CoarseState × CoarseFlux) :
    (projectedJointFluxRow fineCells fineKernel projectState projectFlux action start).mass target =
      readingProbability (fineKernel action start) (Prod.map projectState projectFlux) target := rfl

def JointFluxProjectionCompatible (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux) : Prop :=
  ∀ action first second, projectState first = projectState second →
    projectedJointFluxRow fineCells fineKernel projectState projectFlux action first =
      projectedJointFluxRow fineCells fineKernel projectState projectFlux action second

noncomputable def projectedJointFluxKernel (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux)
    (surjective : Function.Surjective projectState)
    (_compatible : JointFluxProjectionCompatible fineCells fineKernel projectState projectFlux)
    (action : Action) (start : CoarseState) :
    Distribution (projectedJointFluxCells fineCells projectState projectFlux action) :=
  projectedJointFluxRow fineCells fineKernel projectState projectFlux action (Classical.choose (surjective start))

theorem projected_joint_flux_kernel_on_image (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux)
    (surjective : Function.Surjective projectState)
    (compatible : JointFluxProjectionCompatible fineCells fineKernel projectState projectFlux)
    (action : Action) (start : FineState) :
    projectedJointFluxKernel fineCells fineKernel projectState projectFlux surjective compatible action (projectState start) =
      projectedJointFluxRow fineCells fineKernel projectState projectFlux action start :=
  compatible action _ _ (Classical.choose_spec (surjective (projectState start)))

theorem joint_flux_projection_compatible_iff_exists_unique
    (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux)
    (surjective : Function.Surjective projectState) :
    JointFluxProjectionCompatible fineCells fineKernel projectState projectFlux ↔
      ∃! coarseKernel : (action : Action) → CoarseState →
          Distribution (projectedJointFluxCells fineCells projectState projectFlux action),
        ∀ action start,
          coarseKernel action (projectState start) = projectedJointFluxRow fineCells fineKernel projectState projectFlux action start := by
  constructor
  · intro compatible
    refine ⟨projectedJointFluxKernel fineCells fineKernel projectState projectFlux surjective compatible,
      projected_joint_flux_kernel_on_image fineCells fineKernel projectState projectFlux surjective compatible, ?_⟩
    intro other agrees
    funext action coarseStart
    obtain ⟨start, rfl⟩ := surjective coarseStart
    rw [agrees, projected_joint_flux_kernel_on_image]
  · rintro ⟨kernel, agrees, _⟩ action first second same
    rw [← agrees action first, ← agrees action second, same]

omit [DecidableEq (CoarseState × CoarseFlux)] in
noncomputable def projectFluxHistory (projectFlux : FineFlux → CoarseFlux)
    (history : List (Action × (Readout × FineFlux))) : List (Action × (Readout × CoarseFlux)) :=
  history.map (Prod.map id (Prod.map id projectFlux))

variable [Fintype Action] [AddZeroClass FineFlux] [AddZeroClass CoarseFlux]

theorem expected_at_joint_flux_projection_eq_of_add_on_support
    (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux)
    (coarseKernel : (action : Action) → CoarseState →
      Distribution (projectedJointFluxCells fineCells projectState projectFlux action))
    (rows : ∀ action start,
      coarseKernel action (projectState start) = projectedJointFluxRow fineCells fineKernel projectState projectFlux action start)
    (allowed : FineState → FineFlux → Prop)
    (preserved : ∀ action start carried cell, allowed start carried → cell ∈ fineCells action →
      0 < (fineKernel action start).mass cell → allowed cell.1 (carried + cell.2))
    (mapAdd : ∀ action start carried cell, allowed start carried → cell ∈ fineCells action →
      0 < (fineKernel action start).mass cell → projectFlux (carried + cell.2) = projectFlux carried + projectFlux cell.2)
    (read : CoarseState → Readout)
    (policy : List (Action × (Readout × CoarseFlux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × CoarseFlux)) → Readout → Bool) (payoff : Readout × CoarseFlux → ℝ)
    (cap : Nat) (history : List (Action × (Readout × FineFlux))) (start : FineState) (carried : FineFlux)
    (valid : allowed start carried) :
    expectedAtJointFluxStop fineCells fineKernel (read ∘ projectState)
      (fun past => policy (projectFluxHistory projectFlux past)) (fun past => stop (projectFluxHistory projectFlux past))
      (payoff ∘ Prod.map id projectFlux) cap history start carried =
    expectedAtJointFluxStop (projectedJointFluxCells fineCells projectState projectFlux) coarseKernel
      read policy stop payoff cap (projectFluxHistory projectFlux history) (projectState start) (projectFlux carried) := by
  induction cap generalizing history start carried with
  | zero => rfl
  | succ cap ih =>
    by_cases stopped : stop (projectFluxHistory projectFlux history) (read (projectState start)) = true
    · simp only [expectedAtJointFluxStop, Function.comp_apply, stopped, if_true, Prod.map_apply, id_eq]
    · simp only [expectedAtJointFluxStop, Function.comp_apply, stopped, if_false]
      apply Finset.sum_congr rfl
      intro action _
      congr 1
      let continuation (target : CoarseState × CoarseFlux) : ℝ :=
        expectedAtJointFluxStop (projectedJointFluxCells fineCells projectState projectFlux)
          coarseKernel read policy stop payoff cap
          (projectFluxHistory projectFlux history ++ [(action, (read target.1, target.2))])
          target.1 (projectFlux carried + target.2)
      calc
        _ = ∑ cell ∈ fineCells action, (fineKernel action start).mass cell *
              continuation (Prod.map projectState projectFlux cell) := by
          apply Finset.sum_congr rfl
          intro cell listed
          by_cases positive : 0 < (fineKernel action start).mass cell
          · congr 1
            rw [ih _ cell.1 (carried + cell.2) (preserved action start carried cell valid listed positive)]
            simp only [continuation, projectFluxHistory, List.map_append, List.map_singleton,
              Prod.map_apply, id_eq, mapAdd action start carried cell valid listed positive]
            rfl
          · have zero := le_antisymm (le_of_not_gt positive) ((fineKernel action start).nonnegative cell listed)
            simp only [zero, zero_mul]
        _ = ∑ target ∈ projectedJointFluxCells fineCells projectState projectFlux action,
              readingProbability (fineKernel action start) (Prod.map projectState projectFlux) target *
                continuation target :=
          sum_weighted_by_reading (fineKernel action start) _ continuation _
            (fun cell listed => Finset.mem_image_of_mem _ listed)
        _ = _ := by
          rw [rows action start]
          rfl

theorem expected_at_joint_flux_projection_eq
    (fineCells : Action → Finset (FineState × FineFlux))
    (fineKernel : (action : Action) → FineState → Distribution (fineCells action))
    (projectState : FineState → CoarseState) (projectFlux : FineFlux → CoarseFlux)
    (coarseKernel : (action : Action) → CoarseState →
      Distribution (projectedJointFluxCells fineCells projectState projectFlux action))
    (rows : ∀ action start,
      coarseKernel action (projectState start) = projectedJointFluxRow fineCells fineKernel projectState projectFlux action start)
    (mapAdd : ∀ carried increment, projectFlux (carried + increment) = projectFlux carried + projectFlux increment)
    (read : CoarseState → Readout)
    (policy : List (Action × (Readout × CoarseFlux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × CoarseFlux)) → Readout → Bool) (payoff : Readout × CoarseFlux → ℝ)
    (cap : Nat) (history : List (Action × (Readout × FineFlux))) (start : FineState) (carried : FineFlux) :
    expectedAtJointFluxStop fineCells fineKernel (read ∘ projectState)
      (fun past => policy (projectFluxHistory projectFlux past)) (fun past => stop (projectFluxHistory projectFlux past))
      (payoff ∘ Prod.map id projectFlux) cap history start carried =
    expectedAtJointFluxStop (projectedJointFluxCells fineCells projectState projectFlux) coarseKernel
      read policy stop payoff cap (projectFluxHistory projectFlux history) (projectState start) (projectFlux carried) :=
  expected_at_joint_flux_projection_eq_of_add_on_support fineCells fineKernel projectState projectFlux coarseKernel rows
    (fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ carried cell _ _ _ => mapAdd carried cell.2)
    read policy stop payoff cap history start carried trivial

end GCT.Branching
