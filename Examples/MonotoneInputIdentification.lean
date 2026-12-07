import VerifiedIdent.Causality.MonotoneInputIdentification
import Mathlib.Data.Nat.Basic

namespace VerifiedIdent.Examples.MonotoneInputIdentification

open VerifiedIdent.Causality.MonotoneInputIdentification

def responds (_state actualInput : Bool) : Bool := actualInput

def holds (state _actualInput : Bool) : Bool := state

theorem natural_matches_override_separates :
    (∀ state, responds state state = holds state state) ∧
      responds false true ≠ holds false true :=
  ⟨fun _ => rfl, by decide⟩

private def measuredTrue : ({1} : Set ℕ) → Bool := fun _ => true

theorem input_two_is_forced : ∀ table : ℕ → Bool,
    Compatible measuredTrue table → table 2 = true := by
  intro table compatible
  have bound := lower_le compatible 2
  have forced : lower measuredTrue 2 = true := lower_eq_true_iff.mpr ⟨⟨1, rfl⟩, rfl, by decide⟩
  rw [forced] at bound
  exact Bool.eq_true_of_true_le bound

theorem input_zero_is_ambiguous :
    (∃ table : ℕ → Bool, Compatible measuredTrue table ∧ table 0 = true) ∧
    (∃ table : ℕ → Bool, Compatible measuredTrue table ∧ table 0 = false) := by
  have consistent : Consistent measuredTrue := fun _ _ _ => le_rfl
  apply (ambiguous_iff consistent 0).2
  constructor
  · rintro ⟨a, _, order⟩
    have ha : a.val = 1 := a.property
    rw [ha] at order
    exact (by decide : ¬ (1 : ℕ) ≤ 0) order
  · rintro ⟨_, falseLabel, _⟩
    exact Bool.noConfusion falseLabel

theorem without_monotonicity_input_two_can_be_false :
    ∃ table : ℕ → Bool, (∀ a : ({1} : Set ℕ), table a = measuredTrue a) ∧ table 2 = false := by
  refine ⟨fun n => decide (n = 1), fun a => ?_, by decide⟩
  have ha : a.val = 1 := a.property
  simp [measuredTrue, ha]

end VerifiedIdent.Examples.MonotoneInputIdentification
