import VerifiedIdent.Generator.Relational

namespace VerifiedIdent.Hierarchy

open VerifiedIdent.Generator.Relational

def ProjectedStep (step : Action → State → State → Prop) (readout : State → Reading)
    (action : Action) (first second : Reading) : Prop :=
  ∃ start finish, readout start = first ∧ step action start finish ∧ readout finish = second

def SameSuccessorReadings (step : Action → State → State → Prop) (readout : State → Reading) :
    Prop :=
  ∀ action first second, readout first = readout second → ∀ reading,
    (∃ finish, step action first finish ∧ readout finish = reading) ↔
      ∃ finish, step action second finish ∧ readout finish = reading

theorem projected_step_exact_iff (step : Action → State → State → Prop) (readout : State → Reading) :
    (∀ action start reading, ProjectedStep step readout action (readout start) reading ↔
      ∃ finish, step action start finish ∧ readout finish = reading) ↔
      SameSuccessorReadings step readout := by
  constructor
  · intro precise action first second same reading
    rw [← precise action first reading, ← precise action second reading, same]
  · intro stable action start reading
    constructor
    · intro ⟨representative, finish, same, moves, arrives⟩
      exact (stable action representative start same reading).1 ⟨finish, moves, arrives⟩
    · intro ⟨finish, moves, arrives⟩
      exact ⟨start, finish, rfl, moves, arrives⟩

theorem reaches_projects (step : Action → State → State → Prop) (readout : State → Reading)
    (actions : List Action) (start finish : State) (reaches : Reaches step actions start finish) :
    Reaches (ProjectedStep step readout) actions (readout start) (readout finish) := by
  induction actions generalizing start with
  | nil => exact congrArg readout reaches
  | cons action rest ih =>
    obtain ⟨next, moves, tail⟩ := reaches
    exact ⟨readout next, ⟨start, next, rfl, moves, rfl⟩, ih next tail⟩

theorem projected_reaches_iff (step : Action → State → State → Prop) (readout : State → Reading)
    (stable : SameSuccessorReadings step readout)
    (actions : List Action) (start : State) (reading : Reading) :
    Reaches (ProjectedStep step readout) actions (readout start) reading ↔
      ∃ finish, Reaches step actions start finish ∧ readout finish = reading := by
  constructor
  · intro reaches
    induction actions generalizing start with
    | nil => exact ⟨start, rfl, reaches⟩
    | cons action rest ih =>
      obtain ⟨nextReading, moves, tail⟩ := reaches
      obtain ⟨next, concrete, arrives⟩ :=
        ((projected_step_exact_iff step readout).2 stable action start nextReading).1 moves
      have continues : Reaches (ProjectedStep step readout) rest (readout next) reading := by
        rw [arrives]
        exact tail
      obtain ⟨finish, remaining, result⟩ := ih next continues
      exact ⟨finish, ⟨next, concrete, remaining⟩, result⟩
  · intro ⟨finish, concrete, result⟩
    rw [← result]
    exact reaches_projects step readout actions start finish concrete

end VerifiedIdent.Hierarchy
