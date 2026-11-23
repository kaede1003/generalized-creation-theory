import GCT

/-! New infrastructure example: a positive witness and a negative control. -/
namespace GCT.Examples

theorem zeroNotOne : (0 : Nat) ≠ 1 :=
  by
    intro h
    cases h

end GCT.Examples
