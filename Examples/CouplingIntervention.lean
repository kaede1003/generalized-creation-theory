import GCT.Causality.Coupling

namespace GCT.Examples.CouplingIntervention

open GCT.Causality

def viaHigh (_command high : Bool) : Bool := high

def direct (command _high : Bool) : Bool := command

def mixed (command high : Bool) : Bool := command ^^ high

theorem ordinary_readings_agree (command : Bool) :
    controlledTrial id viaHigh command none = controlledTrial id direct command none := rfl

theorem off_diagonal_clamp_distinguishes (command high : Bool) :
    controlledTrial id viaHigh command (some high) ≠
      controlledTrial id direct command (some high) ↔ high ≠ command := by
  change (high, high) ≠ (high, command) ↔ high ≠ command
  constructor
  · intro different same
    exact different (Prod.ext rfl same)
  · intro different same
    exact different (congrArg Prod.snd same)

theorem ordinary_mixed_matches_zero (command : Bool) :
    controlledTrial id mixed command none = controlledTrial id (fun _ _ => false) command none := by
  cases command <;> rfl

theorem mixed_output_responds_to_high_clamp (command : Bool) :
    (controlledTrial id mixed command (some false)).2 ≠
      (controlledTrial id mixed command (some true)).2 := by
  cases command <;> decide

theorem false_baseline_misses_conjunctive_paths :
    Bool.and false false = Bool.and true false ∧
      Bool.and false false = Bool.and false true ∧
      Bool.and false true ≠ Bool.and true true ∧
      Bool.and true false ≠ Bool.and true true := by decide

theorem clamp_request_bypass_mimics (command : Bool) (clamp : Option Bool) :
    controlledTrial id viaHigh command clamp =
      controlledTrial id (fun original _ => clamp.getD original) command clamp := rfl

end GCT.Examples.CouplingIntervention
