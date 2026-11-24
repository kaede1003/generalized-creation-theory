namespace GCT.Realization

variable {Kind : Type u} {State : Type v} {Value : Kind → Type w}

def HasExactGraph (relation : (kind : Kind) → State → Value kind → Prop) : Prop :=
  ∃ realize : (kind : Kind) → State → Value kind,
    (∀ kind state value, relation kind state value ↔ realize kind state = value) ∧
    ∀ other : (kind : Kind) → State → Value kind,
      (∀ kind state value, relation kind state value ↔ other kind state = value) →
        other = realize

theorem exact_graph_iff (relation : (kind : Kind) → State → Value kind → Prop) :
    HasExactGraph relation ↔
      ∀ kind state, ∃ value,
        relation kind state value ∧
        ∀ other, relation kind state other → other = value := by
  constructor
  · intro ⟨realize, exactGraph, _⟩ kind state
    refine ⟨realize kind state, (exactGraph kind state _).2 rfl, ?_⟩
    intro other allowed
    exact ((exactGraph kind state other).1 allowed).symm
  · intro fibers
    let realize (kind : Kind) (state : State) := Classical.choose (fibers kind state)
    have exactGraph (kind : Kind) (state : State) (value : Value kind) :
        relation kind state value ↔ realize kind state = value := by
      obtain ⟨allowed, unique⟩ := Classical.choose_spec (fibers kind state)
      constructor
      · intro belongs
        exact (unique value belongs).symm
      · intro equal
        rw [← equal]
        exact allowed
    refine ⟨realize, exactGraph, ?_⟩
    intro other otherGraph
    funext kind state
    exact ((exactGraph kind state _).1 ((otherGraph kind state _).2 rfl)).symm

end GCT.Realization
