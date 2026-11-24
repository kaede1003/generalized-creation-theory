import GCT.Realization.Stability
import GCT.Realization.Relation

namespace GCT.Examples.Stability

open GCT.Realization

def gap (first second : Nat) : Nat := first - second + (second - first)

def pairGap (first second : Nat × Nat) : Nat := gap first.1 second.1 + gap first.2 second.2

def sum (state : Nat × Nat) : Nat := state.1 + state.2

theorem joint_readout_has_unit_gain :
    HasGainBound pairGap (fun first second : Nat × Nat =>
      max (gap first.1 second.1) (gap first.2 second.2)) (fun state => (state.1, sum state)) 1 := by
  apply (joint_gain_iff pairGap gap gap Prod.fst sum 1).2
  constructor
  · intro first second
    unfold pairGap
    omega
  · intro first second
    unfold pairGap sum gap
    omega

def double (value : Nat) : Nat := value + value

example : HasGainBound pairGap gap (double ∘ sum) 2 := by
  have sumBound := ((joint_gain_iff pairGap gap gap Prod.fst sum 1).1
    joint_readout_has_unit_gain).2
  apply gain_comp pairGap gap gap sum double 1 2 sumBound
  intro first second
  unfold gap double
  omega

def square (state : Nat) : Nat := state * state

example : HasExactGraph (fun (_ : Unit) (state value : Nat) => square state = value) :=
  (exact_graph_iff _).2 (fun _ state => ⟨square state, rfl, fun _ equal => equal.symm⟩)

theorem square_has_no_global_gain : ¬ ∃ gain, HasGainBound gap gap square gain := by
  intro ⟨gain, bounded⟩
  have adjacent := bounded (gain + 1) gain
  have inputGap : gap (gain + 1) gain = 1 := by
    unfold gap
    omega
  rw [inputGap, Nat.mul_one] at adjacent
  unfold gap square at adjacent
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at adjacent
  omega

end GCT.Examples.Stability
