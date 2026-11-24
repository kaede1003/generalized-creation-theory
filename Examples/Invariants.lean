import Examples.Response
import GCT.Energy.Invariant

namespace GCT.Examples.Invariants

open GCT.Examples.Response (swapModel)

def bitWeight (bit : Bool) : Nat := if bit then 1 else 0

noncomputable def total (state : swapModel.State) : Nat :=
  bitWeight state.val.1 + bitWeight state.val.2

theorem total_preserved (actions : List Unit) (state : swapModel.State) :
    total (swapModel.run actions state) = total state := by
  apply (GCT.Energy.preserves_runs_iff swapModel total).2
  intro _ point
  exact Nat.add_comm (bitWeight point.val.2) (bitWeight point.val.1)

example :
    total ⟨(false, false), True.intro⟩ ≠ total ⟨(true, true), True.intro⟩ := by decide

theorem swap_reversible (state : swapModel.State) :
    swapModel.act () (swapModel.act () state) = state := by
  apply Subtype.ext
  exact Prod.ext rfl rfl

theorem first_bit_not_preserved :
    ∃ state : swapModel.State,
      swapModel.observe (swapModel.run [()] state) ≠ swapModel.observe state := by
  refine ⟨⟨(false, true), True.intro⟩, ?_⟩
  decide

end GCT.Examples.Invariants
