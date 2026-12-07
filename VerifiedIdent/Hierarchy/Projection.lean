namespace VerifiedIdent.Hierarchy

def Compatible (upper : Source → Upper) (lower : Source → Lower)
    (drop : Upper → Lower) : Prop :=
  ∀ state, drop (upper state) = lower state

theorem compatible_comp (upper : Source → Upper) (middle : Source → Middle)
    (lower : Source → Lower) (first : Upper → Middle) (second : Middle → Lower)
    (firstCompatible : Compatible upper middle first)
    (secondCompatible : Compatible middle lower second) :
    Compatible upper lower (second ∘ first) := by
  intro state
  exact (congrArg second (firstCompatible state)).trans (secondCompatible state)

theorem agree_on_reached (upper : Source → Upper) (lower : Source → Lower)
    (first second : Upper → Lower) (firstCompatible : Compatible upper lower first)
    (secondCompatible : Compatible upper lower second)
    (reading : Upper) (reached : ∃ state, upper state = reading) :
    first reading = second reading := by
  obtain ⟨state, realizes⟩ := reached
  rw [← realizes]
  exact (firstCompatible state).trans (secondCompatible state).symm

end VerifiedIdent.Hierarchy
