import VerifiedIdent.Generator.Partial

namespace VerifiedIdent.Generator.Relational

def Reaches (step : Action → State → State → Prop) : List Action → State → State → Prop
  | [], start, finish => start = finish
  | action :: rest, start, finish =>
    ∃ next, step action start next ∧ Reaches step rest next finish

theorem reaches_append_iff (step : Action → State → State → Prop) (first second : List Action)
    (start finish : State) :
    Reaches step (first ++ second) start finish ↔
      ∃ middle, Reaches step first start middle ∧ Reaches step second middle finish := by
  induction first generalizing start with
  | nil => simp [Reaches]
  | cons action rest ih =>
    simp only [List.cons_append, Reaches]
    constructor
    · intro ⟨next, moves, tail⟩
      obtain ⟨middle, firstPart, secondPart⟩ := (ih next).1 tail
      exact ⟨middle, ⟨next, moves, firstPart⟩, secondPart⟩
    · intro ⟨middle, ⟨next, moves, firstPart⟩, secondPart⟩
      exact ⟨next, moves, (ih next).2 ⟨middle, firstPart, secondPart⟩⟩

theorem reaches_iff_partial_run (step : Action → State → Option State) (actions : List Action)
    (start finish : State) :
    Reaches (fun action point next => step action point = some next) actions start finish ↔
      Partial.run step actions start = some finish := by
  induction actions generalizing start with
  | nil => simp [Reaches, Partial.run]
  | cons action rest ih =>
    cases result : step action start <;> simp [Reaches, Partial.run, result, ih]

end VerifiedIdent.Generator.Relational
