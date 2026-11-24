import Examples.Coupling
import Examples.Response
import GCT.Branching.Projected
import GCT.Energy.Invariant

namespace GCT.Examples.ProjectedBranches

open GCT.Examples.Coupling (hidden delayed)
open GCT.Examples.Response (frozenModel)

private noncomputable def origin : hidden.State := ⟨(false, false), True.intro⟩

theorem projected_merge_without_state_merge :
    hidden.run [false] origin ≠ hidden.run [true] origin ∧
    ∀ suffix, hidden.observe (hidden.run ([false] ++ suffix) origin) =
      hidden.observe (hidden.run ([true] ++ suffix) origin) := by
  constructor
  · intro equal
    have impossible : false = true := congrArg (fun state : hidden.State => state.val.2) equal
    cases impossible
  · exact (GCT.Branching.projected_continuations_iff hidden hidden.observe
      (fun _ _ _ equal => equal) origin [false] [true]).2 rfl

example (suffix : List Bool) :
    (if hidden.observe (hidden.run suffix (hidden.run [false] origin)) then (1 : Nat) else 0) =
      (if hidden.observe (hidden.run suffix (hidden.run [true] origin)) then (1 : Nat) else 0) :=
  GCT.Branching.target_agrees_after_projected_merge hidden hidden.observe
    (fun state => if hidden.observe state then (1 : Nat) else 0)
    (fun _ _ _ equal => equal)
    (fun _ _ equal => congrArg (fun bit => if bit then (1 : Nat) else 0) equal)
    suffix _ _ rfl

theorem unstable_projection_can_split_after_merge :
    delayed.observe (delayed.run [false] origin) = delayed.observe (delayed.run [true] origin) ∧
      delayed.observe (delayed.run [false, false] origin) ≠
        delayed.observe (delayed.run [true, false] origin) := by
  exact ⟨rfl, by decide⟩

example :
    let tag := fun state : frozenModel.State => state.val.2
    (∀ actions state, tag (frozenModel.run actions state) = tag state) ∧
      ∃ first second, frozenModel.observe first = frozenModel.observe second ∧ tag first ≠ tag second := by
  dsimp
  refine ⟨(GCT.Energy.preserves_runs_iff frozenModel (fun state => state.val.2)).2
    (fun _ _ => rfl), ?_⟩
  exact ⟨⟨(false, false), True.intro⟩, ⟨(false, true), True.intro⟩, rfl, by decide⟩

end GCT.Examples.ProjectedBranches
