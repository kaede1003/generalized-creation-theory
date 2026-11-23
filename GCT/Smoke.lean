import Mathlib.Data.Nat.Basic

/-! New CI scaffold only, not a historical GCT proof or a physical claim. -/
namespace GCT.Smoke

theorem zeroWitness : ∃ n : Nat, n = 0 :=
  ⟨0, rfl⟩

end GCT.Smoke
