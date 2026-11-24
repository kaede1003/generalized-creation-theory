import GCT.Generator.Basic

namespace GCT.Causality

def controlledTrial (write : Command → High) (read : Command → High → Low)
    (command : Command) (clamp : Option High) : High × Low :=
  let high := clamp.getD (write command)
  (high, read command high)

theorem clamped_readings_agree_iff (writeFirst writeSecond : Command → High)
    (readFirst readSecond : Command → High → Low) :
    (∀ command high, controlledTrial writeFirst readFirst command (some high) =
      controlledTrial writeSecond readSecond command (some high)) ↔
    readFirst = readSecond := by
  constructor
  · intro agree
    funext command high
    exact congrArg Prod.snd (agree command high)
  · intro equal command high
    rw [equal]
    rfl

theorem factors_through_high_iff (read : Bool → High → Low) :
    (∃ readHigh : High → Low, ∀ command high, read command high = readHigh high) ↔
    ∀ high, read false high = read true high := by
  constructor
  · rintro ⟨readHigh, factors⟩ high
    exact (factors false high).trans (factors true high).symm
  · intro agree
    refine ⟨read false, ?_⟩
    intro command high
    cases command with
    | false => rfl
    | true => exact (agree high).symm

theorem factors_through_command_iff (read : Command → Bool → Low) :
    (∃ readCommand : Command → Low, ∀ command high, read command high = readCommand command) ↔
    ∀ command, read command false = read command true := by
  constructor
  · rintro ⟨readCommand, factors⟩ command
    exact (factors command false).trans (factors command true).symm
  · intro agree
    refine ⟨fun command => read command false, ?_⟩
    intro command high
    cases high with
    | false => rfl
    | true => exact (agree command).symm

theorem equal_length_outputs_iff (model : SourceModel Raw Action Observation)
    (lift : Control → Action) (project : model.State → Low) :
    (∀ first second : List Control, first.length = second.length →
      ∀ state other, project state = project other →
        project (model.run (first.map lift) state) =
          project (model.run (second.map lift) other)) ↔
      (∀ control state other, project state = project other →
        project (model.act (lift control) state) = project (model.act (lift control) other)) ∧
      (∀ state first second,
        project (model.act (lift first) state) = project (model.act (lift second) state)) := by
  constructor
  · intro histories
    exact ⟨fun control state other same => histories [control] [control] rfl state other same,
      fun state first second => histories [first] [second] rfl state state rfl⟩
  · intro ⟨stable, silent⟩ first
    induction first with
    | nil =>
      intro second sameLength state other same
      cases second with
      | nil => exact same
      | cons _ _ => cases sameLength
    | cons control rest ih =>
      intro second sameLength state other same
      cases second with
      | nil => cases sameLength
      | cons otherControl otherRest =>
        have nextReadsAgree :=
          (stable control state other same).trans (silent other control otherControl)
        exact ih otherRest (Nat.succ.inj sameLength) _ _ nextReadsAgree

end GCT.Causality
