import GCT.Time.CausalClock

namespace GCT.Examples.CausalClockBoundary

open GCT.Clock

def swapStep (start finish : Bool) : Prop := finish = !start

theorem swap_cycle : Relation.TransGen swapStep false false :=
  (Relation.TransGen.single (show swapStep false true from rfl)).tail (show swapStep true false from rfl)

theorem swap_has_no_strict_clock : ¬ ∃ clock : Bool → Nat, StrictCausalClock swapStep clock := by
  intro clock
  exact (exists_strict_causal_clock_iff swapStep).mp clock false swap_cycle

def shortcutStep (start finish : Fin 3) : Prop := start.val < finish.val

theorem shortcut_val_is_strict_clock : StrictCausalClock shortcutStep Fin.val :=
  fun _ _ edge => edge

theorem shortcut_is_acyclic (state : Fin 3) : ¬ Relation.TransGen shortcutStep state state :=
  (exists_strict_causal_clock_iff shortcutStep).mp ⟨Fin.val, shortcut_val_is_strict_clock⟩ state

theorem shortcut_has_no_unit_increment_clock :
    ¬ ∃ clock : Fin 3 → Nat, ∀ ⦃start finish⦄, shortcutStep start finish → clock finish = clock start + 1 := by
  rintro ⟨clock, increments⟩
  have first := increments (show shortcutStep 0 1 from Nat.zero_lt_succ 0)
  have second := increments (show shortcutStep 1 2 from Nat.lt_succ_self 1)
  have direct := increments (show shortcutStep 0 2 from Nat.zero_lt_succ 1)
  omega

def reverseNatStep (start finish : Nat) : Prop := start = finish + 1

theorem reverse_nat_is_acyclic (state : Nat) : ¬ Relation.TransGen reverseNatStep state state := by
  intro cycle
  have decreases {start finish : Nat}
      (path : Relation.TransGen reverseNatStep start finish) : finish < start := by
    induction path with
    | single edge =>
      unfold reverseNatStep at edge
      omega
    | tail _ edge ih =>
      unfold reverseNatStep at edge
      omega
  exact (lt_irrefl state) (decreases cycle)

theorem reverse_nat_has_no_strict_clock : ¬ ∃ clock : Nat → Nat, StrictCausalClock reverseNatStep clock := by
  rintro ⟨clock, strict⟩
  have bound (state : Nat) : clock state + state ≤ clock 0 := by
    induction state with
    | zero => simp
    | succ state ih =>
      have drops := strict (show reverseNatStep (state + 1) state from rfl)
      omega
  have impossible := bound (clock 0 + 1)
  omega

end GCT.Examples.CausalClockBoundary
