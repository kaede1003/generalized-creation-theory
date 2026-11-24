import GCT.Energy.Ledger

namespace GCT.Examples.Ledger

open GCT.Energy

def boundary (action : Bool) (stocks : Int × Int) : Int := if action then stocks.1 else 0
def transfer (action : Bool) : Int := if action then 0 else 1

noncomputable def model : SourceModel (Int × Int) Bool Int where
  admissible := fun _ => True
  act := fun action state =>
    ⟨(state.val.1 - transfer action, state.val.2 + transfer action + boundary action state.val),
      True.intro⟩
  observe := fun state => state.val.1

noncomputable def total (state : model.State) : Int := state.val.1 + state.val.2
noncomputable def flux (action : Bool) (state : model.State) : Int := boundary action state.val

theorem total_balances (actions : List Bool) (state : model.State) :
    total (model.run actions state) = total state + flowAlong model flux actions state := by
  apply (balance_iff model total flux).2
  intro action current
  change (current.val.1 - transfer action) +
      (current.val.2 + transfer action + boundary action current.val) =
      (current.val.1 + current.val.2) + boundary action current.val
  omega

private noncomputable def origin : model.State := ⟨(2, 1), True.intro⟩

theorem boundary_flow_depends_on_order :
    flowAlong model flux [false, true] origin = 1 ∧
      flowAlong model flux [true, false] origin = 2 := by decide

example : total (model.run [false, true] origin) = 4 ∧
    total (model.run [true, false] origin) = 5 := by decide

example : total (model.act false origin) = total origin ∧
    model.observe (model.act false origin) ≠ model.observe origin := by decide

example : total (model.act true origin) ≠ total origin := by decide

end GCT.Examples.Ledger
