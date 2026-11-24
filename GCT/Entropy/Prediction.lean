namespace GCT.Entropy

noncomputable def errorCount (sample : List State) (target : State → Bool) (guess : Bool) : Nat :=
  sample.countP fun state => target state != guess

noncomputable def optimalErrors (sample : List State) (target : State → Bool) : Nat :=
  min (errorCount sample target false) (errorCount sample target true)

private theorem errorCount_split (sample : List State) (target readout : State → Bool)
    (guess : Bool) :
    errorCount sample target guess =
      errorCount (sample.filter readout) target guess +
        errorCount (sample.filter fun state => !readout state) target guess := by
  simp only [errorCount, List.countP_filter]
  induction sample with
  | nil => rfl
  | cons state rest ih =>
    cases seen : readout state <;> cases wrong : (target state != guess) <;>
      simp [List.countP_cons, seen, wrong, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem refine_prediction (sample : List State) (target readout : State → Bool) :
    let yes := sample.filter readout
    let no := sample.filter fun state => !readout state
    optimalErrors yes target + optimalErrors no target ≤ optimalErrors sample target ∧
      (optimalErrors yes target + optimalErrors no target = optimalErrors sample target ↔
        (errorCount yes target false ≤ errorCount yes target true ∧
          errorCount no target false ≤ errorCount no target true) ∨
        (errorCount yes target true ≤ errorCount yes target false ∧
          errorCount no target true ≤ errorCount no target false)) := by
  dsimp only
  simp only [optimalErrors]
  rw [errorCount_split sample target readout false, errorCount_split sample target readout true]
  omega

end GCT.Entropy
