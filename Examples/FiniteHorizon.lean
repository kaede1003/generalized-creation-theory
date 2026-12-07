import VerifiedIdent.Hierarchy.FiniteHorizon

namespace VerifiedIdent.Examples.FiniteHorizon

noncomputable def chain (delay : Nat) : SourceModel (Fin (delay + 2)) Unit Bool where
  admissible := fun _ => True
  act := fun _ state =>
    ⟨⟨state.val.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) state.val.isLt⟩, True.intro⟩
  observe := fun state => decide (state.val.val = 1)

theorem chain_state_finite (delay : Nat) : Finite (chain delay).State :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem chain_state_card (delay : Nat) : Nat.card (chain delay).State = delay + 2 := by
  change Nat.card {state : Fin (delay + 2) // True} = delay + 2
  simp [Nat.card_subtype_true, Nat.card_eq_fintype_card]

theorem chain_response (delay : Nat) (actions : List Unit) (state : (chain delay).State) :
    (chain delay).response state actions = decide (state.val.val - actions.length = 1) := by
  induction actions generalizing state with
  | nil => simp [SourceModel.response, SourceModel.run, chain]
  | cons action rest ih =>
    change (chain delay).response ((chain delay).act action state) rest =
      decide (state.val.val - (rest.length + 1) = 1)
    rw [ih]
    change decide (state.val.val - 1 - rest.length = 1) = _
    rw [Nat.sub_sub, Nat.add_comm 1 rest.length]

theorem state_bound_is_sharp (delay : Nat) :
    ∃ first second : (chain delay).State,
      (∀ actions : List Unit, actions.length < Nat.card (chain delay).State - 2 →
        (chain delay).response first actions = (chain delay).response second actions) ∧
      ∃ actions : List Unit, actions.length = Nat.card (chain delay).State - 2 ∧
        (chain delay).response first actions ≠ (chain delay).response second actions := by
  let dead : (chain delay).State := ⟨0, True.intro⟩
  let waiting : (chain delay).State := ⟨⟨delay + 1, Nat.lt_succ_self _⟩, True.intro⟩
  have bound : Nat.card (chain delay).State - 2 = delay := by
    rw [chain_state_card]
    omega
  rw [bound]
  refine ⟨dead, waiting, ?_, List.replicate delay (), by simp, ?_⟩
  · intro actions shorter
    have stillAbove : delay + 1 - actions.length ≠ 1 := by omega
    simp [chain_response, dead, waiting, stillAbove]
  · have reachesOne : delay + 1 - delay = 1 := by omega
    simp [chain_response, dead, waiting, reachesOne]

end VerifiedIdent.Examples.FiniteHorizon
