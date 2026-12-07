import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace VerifiedIdent.Branching.CountableTrace

variable {State : Type u} {Action : Type v} {Reading : Type w}

/-- The complete list of post-action readings under a fixed finite command word. -/
noncomputable def trace (transition : Action → State → PMF State) (read : State → Reading) :
    State → List Action → PMF (List Reading)
  | _, [] => PMF.pure []
  | start, action :: actions =>
      (transition action start).bind fun finish =>
        (trace transition read finish actions).map (List.cons (read finish))

theorem trace_singleton (transition : Action → State → PMF State) (read : State → Reading)
    (start : State) (action : Action) :
    trace transition read start [action] = (transition action start).map (fun finish => [read finish]) := by
  simp only [trace, PMF.map, Function.comp_def, PMF.pure_bind]

theorem trace_singleton_map_headD (transition : Action → State → PMF State) (read : State → Reading)
    (start : State) (action : Action) (fallback : Reading) :
    (trace transition read start [action]).map (fun readings => readings.headD fallback) =
      (transition action start).map read := by
  rw [trace_singleton, PMF.map_comp]
  rfl

/-- A specified lower-level kernel reproduces every reading trace exactly when each projected row
agrees with the corresponding lower-level row. -/
theorem projected_trace_eq_iff_of_map {ActionView : Type x}
    (transition : Action → State → PMF State) (read : State → Reading)
    (projectAction : Action → ActionView) (coarse : ActionView → Reading → PMF Reading) :
    (∀ action start, (transition action start).map read = coarse (projectAction action) (read start)) ↔
      ∀ start actions, trace transition read start actions =
        trace coarse id (read start) (actions.map projectAction) := by
  constructor
  · intro rows start actions
    induction actions generalizing start with
    | nil => rfl
    | cons action actions ih =>
        rw [List.map_cons, trace, trace, ← rows action start, PMF.bind_map]
        apply congrArg ((transition action start).bind)
        funext finish
        exact congrArg (fun law => law.map (List.cons (read finish))) (ih finish)
  · intro agrees action start
    have singleton := congrArg (fun law : PMF (List Reading) =>
      law.map (fun readings => readings.headD (read start))) (agrees start [action])
    simpa only [List.map_cons, List.map_nil, trace_singleton_map_headD, PMF.map_id] using singleton

theorem projected_trace_eq_iff (transition : Action → State → PMF State) (read : State → Reading)
    (coarse : Action → Reading → PMF Reading) :
    (∀ action start, (transition action start).map read = coarse action (read start)) ↔
      ∀ start actions, trace transition read start actions = trace coarse id (read start) actions := by
  simpa only [List.map_id, id_eq] using projected_trace_eq_iff_of_map transition read id coarse

/-- Fine commands with the same projected control produce identical reading traces from
same-reading starts exactly when every corresponding pair of one-step reading laws agrees. -/
theorem same_next_reading_iff_projected_traces {ActionView : Type x}
    (transition : Action → State → PMF State) (read : State → Reading)
    (projectAction : Action → ActionView) :
    (∀ firstAction secondAction, projectAction firstAction = projectAction secondAction →
      ∀ first second, read first = read second →
        (transition firstAction first).map read = (transition secondAction second).map read) ↔
      ∀ first second, read first = read second → ∀ firstActions secondActions : List Action,
        firstActions.map projectAction = secondActions.map projectAction →
        trace transition read first firstActions = trace transition read second secondActions := by
  constructor
  · classical
    intro next first second same firstActions
    induction firstActions generalizing first second with
    | nil =>
        intro secondActions matched
        cases secondActions with
        | nil => rfl
        | cons secondAction secondActions => simp at matched
    | cons firstAction firstActions ih =>
        intro secondActions matched
        cases secondActions with
        | nil => simp at matched
        | cons secondAction secondActions =>
            have sameCommands : projectAction firstAction :: firstActions.map projectAction =
                projectAction secondAction :: secondActions.map projectAction := matched
            obtain ⟨sameAction, sameTail⟩ := List.cons.inj sameCommands
            let representative (reading : Reading) : State :=
              if realized : ∃ state, read state = reading then Classical.choose realized else first
            have reads (finish : State) : read (representative (read finish)) = read finish := by
              have realized : ∃ state, read state = read finish := ⟨finish, rfl⟩
              simpa only [representative, dif_pos realized] using Classical.choose_spec realized
            let continuation (reading : Reading) : PMF (List Reading) :=
              (trace transition read (representative reading) firstActions).map (List.cons reading)
            have factor (action : Action) (start : State) (actions : List Action)
                (matchingTail : firstActions.map projectAction = actions.map projectAction) :
                trace transition read start (action :: actions) =
                  ((transition action start).map read).bind continuation := by
              rw [trace, PMF.bind_map]
              apply congrArg ((transition action start).bind)
              funext finish
              change (trace transition read finish actions).map (List.cons (read finish)) =
                (trace transition read (representative (read finish)) firstActions).map (List.cons (read finish))
              rw [ih (representative (read finish)) finish (reads finish) actions matchingTail]
            rw [factor firstAction first firstActions rfl, factor secondAction second secondActions sameTail,
              next firstAction secondAction sameAction first second same]
  · intro agrees firstAction secondAction sameAction first second same
    have singleton := congrArg (fun law : PMF (List Reading) =>
      law.map (fun readings => readings.headD (read first)))
      (agrees first second same [firstAction] [secondAction] (by simp only [List.map_cons, List.map_nil, sameAction]))
    simpa only [trace_singleton_map_headD] using singleton

end VerifiedIdent.Branching.CountableTrace
