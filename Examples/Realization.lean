import GCT.Realization.Relation

namespace GCT.Examples.Realization

abbrev Source := Bool × Bool × Bool

def Value : Bool → Type
  | false => Bool
  | true => Nat

def weight (bit : Bool) : Nat := if bit then 1 else 0

noncomputable def realize : (kind : Bool) → Source → Value kind
  | false, state => state.1
  | true, state => weight state.1 + weight state.2.1

def relation (kind : Bool) (state : Source) (value : Value kind) : Prop :=
  realize kind state = value

example : GCT.Realization.HasExactGraph relation :=
  (GCT.Realization.exact_graph_iff relation).2
    (fun kind state => ⟨realize kind state, rfl, fun _ equal => equal.symm⟩)

noncomputable def request : (kind : Bool) → Value kind
  | false => true
  | true => (0 : Nat)

theorem request_separately_reachable (kind : Bool) :
    ∃ state, relation kind state (request kind) := by
  cases kind
  · exact ⟨(true, false, false), rfl⟩
  · exact ⟨(false, false, false), rfl⟩

theorem request_not_jointly_reachable : ¬ ∃ state, ∀ kind, relation kind state (request kind) := by
  intro ⟨state, agrees⟩
  have firstTrue : state.1 = true := agrees false
  have countZero : weight state.1 + weight state.2.1 = 0 := agrees true
  rw [firstTrue, Nat.add_comm] at countZero
  cases countZero

theorem hidden_state_not_identifiable :
    ∃ first second : Source, first ≠ second ∧
      ∀ kind, realize kind first = realize kind second := by
  refine ⟨(false, false, false), (false, false, true), ?_, ?_⟩
  · intro equal
    have impossible : false = true := congrArg (fun state : Source => state.2.2) equal
    cases impossible
  · intro kind
    cases kind <;> rfl

example : ¬ GCT.Realization.HasExactGraph (fun (_ : Unit) (_ : Unit) (_ : Bool) => False) := by
  intro graph
  obtain ⟨_, allowed, _⟩ := (GCT.Realization.exact_graph_iff _).1 graph () ()
  exact allowed

example : ¬ GCT.Realization.HasExactGraph (fun (_ : Unit) (_ : Unit) (_ : Bool) => True) := by
  intro graph
  obtain ⟨_, _, unique⟩ := (GCT.Realization.exact_graph_iff _).1 graph () ()
  have impossible : false = true :=
    (unique false True.intro).trans (unique true True.intro).symm
  cases impossible

end GCT.Examples.Realization
