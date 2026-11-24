import GCT.Time.Clock

namespace GCT.Clock

variable {Branch : Type u} {Visit : Branch → Type v}

def atOccurrence (localValue : (branch : Branch) → Visit branch → Value)
    (event : Sigma Visit) : Value :=
  localValue event.1 event.2

theorem glue_iff (stateAt : (branch : Branch) → Visit branch → State)
    (localTick : (branch : Branch) → Visit branch → Tick) :
    (∃ clock : Reading (atOccurrence stateAt) → Tick,
      (∀ event, clock (read (atOccurrence stateAt) event) = atOccurrence localTick event) ∧
      ∀ other : Reading (atOccurrence stateAt) → Tick,
        (∀ event, other (read (atOccurrence stateAt) event) = atOccurrence localTick event) →
          other = clock) ↔
      ∀ first second, atOccurrence stateAt first = atOccurrence stateAt second →
        atOccurrence localTick first = atOccurrence localTick second :=
  decode_iff (atOccurrence stateAt) (atOccurrence localTick)

end GCT.Clock
