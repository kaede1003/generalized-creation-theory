import Examples.CausalClockBoundary
import GCT.Time.UnitCausalClock

namespace GCT.Examples.UnitCausalClockBoundary

open GCT.Clock GCT.Generator.Relational
open GCT.Examples.CausalClockBoundary (shortcutStep)

def shortcutLabeledStep (_ : Unit) : Fin 3 → Fin 3 → Prop := shortcutStep

theorem shortcut_root_covers (finish : Fin 3) :
    ∃ word, Reaches shortcutLabeledStep word 0 finish := by
  by_cases atRoot : finish = 0
  · exact ⟨[], atRoot.symm⟩
  · have positive : 0 < finish.val := Nat.pos_of_ne_zero (fun zero => atRoot (Fin.ext zero))
    exact ⟨[()], finish, positive, rfl⟩

theorem shortcut_direct : Reaches shortcutLabeledStep [()] 0 2 :=
  ⟨2, Nat.zero_lt_succ 1, rfl⟩

theorem shortcut_indirect : Reaches shortcutLabeledStep [(), ()] 0 2 :=
  ⟨1, Nat.zero_lt_succ 0, 2, Nat.lt_succ_self 1, rfl⟩

theorem shortcut_has_no_unique_rooted_unit_clock :
    ¬ ∃! clock : Fin 3 → Nat, clock 0 = 0 ∧ UnitCausalClock shortcutLabeledStep clock := by
  intro existsUnique
  have sameLength := (exists_unique_rooted_unit_causal_clock_iff shortcutLabeledStep 0 shortcut_root_covers).mp
    existsUnique 2 [()] [(), ()] shortcut_direct shortcut_indirect
  change (1 : Nat) = 2 at sameLength
  omega

def disconnectedLoop (_ : Unit) (start finish : Bool) : Prop := start = true ∧ finish = true

private theorem disconnected_loop_word_empty {finish : Bool} {word : List Unit}
    (path : Reaches disconnectedLoop word false finish) : word = [] := by
  cases word with
  | nil => rfl
  | cons action rest =>
    obtain ⟨_, ⟨impossible, _⟩, _⟩ := path
    exact (Bool.false_ne_true impossible).elim

theorem disconnected_loop_root_paths_same_length (finish : Bool) (first second : List Unit)
    (firstPath : Reaches disconnectedLoop first false finish) (secondPath : Reaches disconnectedLoop second false finish) :
    first.length = second.length := by
  rw [disconnected_loop_word_empty firstPath, disconnected_loop_word_empty secondPath]

theorem disconnected_loop_misses_coverage :
    ¬ (∀ finish, ∃ word, Reaches disconnectedLoop word false finish) := by
  intro covers
  obtain ⟨word, path⟩ := covers true
  rw [disconnected_loop_word_empty path] at path
  exact Bool.false_ne_true path

theorem disconnected_loop_has_no_unit_clock :
    ¬ ∃ clock : Bool → Nat, UnitCausalClock disconnectedLoop clock := by
  rintro ⟨clock, increments⟩
  have closed : Reaches disconnectedLoop [()] true true := ⟨true, ⟨rfl, rfl⟩, rfl⟩
  have length := unit_causal_clock_reaches_length increments closed
  simp only [List.length_singleton] at length
  omega

def isolated (_ : Unit) (_ _ : Bool) : Prop := False

theorem isolated_root_unit_clock_not_unique :
    ¬ ∃! clock : Bool → Nat, clock false = 0 ∧ UnitCausalClock isolated clock := by
  rintro ⟨_, _, unique⟩
  let first : Bool → Nat := fun _ => 0
  let second : Bool → Nat := fun state => if state then 1 else 0
  have anyClock (clock : Bool → Nat) : UnitCausalClock isolated clock := by
    intro action start finish edge
    exact edge.elim
  have equal := congrFun ((unique first ⟨rfl, anyClock first⟩).trans (unique second ⟨rfl, anyClock second⟩).symm) true
  change (0 : Nat) = 1 at equal
  omega

end GCT.Examples.UnitCausalClockBoundary
