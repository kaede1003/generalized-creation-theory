import GCT.Hierarchy.Dynamics

namespace GCT.Branching

open GCT.Clock

variable {Raw : Type u} {OriginalInput : Type v} {BranchInput : Type w}
  {Observation : Type x} {Original : Type y}

/-- With the original input fixed, the next original value depends only on its current value. -/
def OriginalStepIndependent (model : SourceModel Raw (OriginalInput × BranchInput) Observation)
    (original : model.State → Original) : Prop :=
  ∀ (input : OriginalInput) (leftBranch rightBranch : BranchInput) (left right : model.State),
    original left = original right →
    original (model.act (input, leftBranch) left) = original (model.act (input, rightBranch) right)

/-- Agreement on the original input history propagates exactly when it propagates in one step. -/
theorem original_run_noninterference_iff (model : SourceModel Raw (OriginalInput × BranchInput) Observation)
    (original : model.State → Original) :
    (∀ first second : List (OriginalInput × BranchInput), first.map Prod.fst = second.map Prod.fst →
      ∀ left right : model.State, original left = original right →
        original (model.run first left) = original (model.run second right)) ↔
      OriginalStepIndependent model original := by
  constructor
  · intro runs input leftBranch rightBranch left right sameOriginal
    exact runs [(input, leftBranch)] [(input, rightBranch)] rfl left right sameOriginal
  · intro independent first
    induction first with
    | nil =>
      intro second sameInputs left right sameOriginal
      cases second with
      | nil => exact sameOriginal
      | cons other rest => simp at sameInputs
    | cons action rest ih =>
      intro second sameInputs left right sameOriginal
      cases second with
      | nil => simp at sameInputs
      | cons other otherRest =>
        obtain ⟨input, leftBranch⟩ := action
        obtain ⟨otherInput, rightBranch⟩ := other
        simp only [List.map_cons, List.cons.injEq] at sameInputs
        obtain ⟨sameInput, sameRest⟩ := sameInputs
        change input = otherInput at sameInput
        subst otherInput
        exact ih otherRest sameRest _ _ (independent input leftBranch rightBranch left right sameOriginal)

/-- Stepwise independence preserves every recorded prefix of the original trajectory. -/
theorem original_prefix_states_agree (model : SourceModel Raw (OriginalInput × BranchInput) Observation)
    (original : model.State → Original) (independent : OriginalStepIndependent model original)
    (first second : List (OriginalInput × BranchInput)) (sameInputs : first.map Prod.fst = second.map Prod.fst)
    (left right : model.State) (sameOriginal : original left = original right) (depth : Nat) :
    original (model.run (first.take depth) left) = original (model.run (second.take depth) right) := by
  apply (original_run_noninterference_iff model original).mpr independent _ _ _ left right sameOriginal
  simpa only [List.map_take] using congrArg (List.take depth) sameInputs

/-- An independent original component has its own update on the realized original readings. -/
theorem original_step_independent_iff_update (model : SourceModel Raw (OriginalInput × BranchInput) Observation)
    (original : model.State → Original) (reference : BranchInput) :
    OriginalStepIndependent model original ↔
      ∃ update : OriginalInput → Reading original → Reading original,
        ∀ input branch state, update input (read original state) = read original (model.act (input, branch) state) := by
  constructor
  · intro independent
    have referenceUpdate (input : OriginalInput) : ∃ update : Reading original → Reading original,
        ∀ state, update (read original state) = read original (model.act (input, reference) state) := by
      obtain ⟨update, correct, _⟩ := (GCT.Hierarchy.step_descends_iff model original (input, reference)).mpr
        (fun left right => independent input reference reference left right)
      exact ⟨update, correct⟩
    refine ⟨fun input => Classical.choose (referenceUpdate input), fun input branch state => ?_⟩
    exact (Classical.choose_spec (referenceUpdate input) state).trans
      (Subtype.ext (independent input reference branch state state rfl))
  · rintro ⟨update, correct⟩ input leftBranch rightBranch left right sameOriginal
    have sameReading : read original left = read original right := Subtype.ext sameOriginal
    exact congrArg Subtype.val ((correct input leftBranch left).symm.trans
      ((congrArg (update input) sameReading).trans (correct input rightBranch right)))

end GCT.Branching
