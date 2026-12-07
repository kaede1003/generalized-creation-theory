namespace VerifiedIdent.Clock

abbrev Reading (clock : State → Tick) :=
  { reading : Tick // ∃ state, clock state = reading }

noncomputable def read (clock : State → Tick) (state : State) : Reading clock :=
  ⟨clock state, ⟨state, rfl⟩⟩

theorem decode_iff (clock : State → Tick) (target : State → Target) :
    (∃ decode : Reading clock → Target,
      (∀ state, decode (read clock state) = target state) ∧
      ∀ other : Reading clock → Target,
        (∀ state, other (read clock state) = target state) → other = decode) ↔
      ∀ first second, clock first = clock second → target first = target second := by
  constructor
  · intro ⟨decode, correct, _⟩ first second equal
    have sameReading : read clock first = read clock second := Subtype.ext equal
    exact (correct first).symm.trans ((congrArg decode sameReading).trans (correct second))
  · intro respects
    let decode (reading : Reading clock) := target (Classical.choose reading.property)
    have correct (state : State) : decode (read clock state) = target state :=
      respects _ state (Classical.choose_spec (read clock state).property)
    refine ⟨decode, correct, ?_⟩
    intro other otherCorrect
    funext reading
    obtain ⟨state, realizes⟩ := reading.property
    have sameReading : read clock state = reading := Subtype.ext realizes
    rw [← sameReading, otherCorrect state, correct state]

end VerifiedIdent.Clock
