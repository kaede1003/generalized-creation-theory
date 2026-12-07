import VerifiedIdent.Generator.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs

namespace VerifiedIdent.Branching

variable {Raw : Type u} {Action : Type v} {Observation : Type w}

private theorem reunion_on_finset (model : SourceModel Raw Action Observation)
    (pairwise : ∀ s t : model.State, ∃ word : List Action, model.run word s = model.run word t)
    (states : Finset model.State) :
    ∃ word : List Action, ∀ s ∈ states, ∀ t ∈ states, model.run word s = model.run word t := by
  classical
  induction size_eq : states.card using Nat.strong_induction_on generalizing states with
  | h size ih =>
    by_cases small : states.card ≤ 1
    · exact ⟨[], Finset.card_le_one.mp small⟩
    obtain ⟨s, hs, t, ht, distinct⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
    obtain ⟨first, merged⟩ := pairwise s t
    let next := states.image (model.run first)
    have smaller : next.card < states.card := by
      refine lt_of_le_of_ne Finset.card_image_le ?_
      intro equal_size
      exact distinct ((Finset.card_image_iff.mp equal_size) hs ht merged)
    obtain ⟨rest, collapses⟩ := ih next.card (size_eq ▸ smaller) next rfl
    refine ⟨first ++ rest, ?_⟩
    intro a ha b hb
    simpa only [model.run_append] using
      collapses _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)

/-- On a finite admissible state space, pairwise reunion under shared action words is
equivalent to the existence of a single action word that reunites all states. -/
theorem pairwise_reunion_iff_shared_reunion (model : SourceModel Raw Action Observation)
    [Fintype model.State] :
    (∀ s t : model.State, ∃ word : List Action, model.run word s = model.run word t) ↔
      (∃ word : List Action, ∀ s t : model.State, model.run word s = model.run word t) := by
  constructor
  · intro pairwise
    obtain ⟨word, merges⟩ := reunion_on_finset model pairwise Finset.univ
    exact ⟨word, fun s t => merges s (Finset.mem_univ s) t (Finset.mem_univ t)⟩
  · rintro ⟨word, merges⟩ s t
    exact ⟨word, merges s t⟩

end VerifiedIdent.Branching
