import GCT.Energy.Invariant

namespace GCT.Examples.TransferBudget

abbrev Stock := Nat × Nat

def transfer : Stock → Stock
  | (0, right) => (0, right)
  | (left + 1, right) => (left, right + 1)

def total (stock : Stock) : Nat := stock.1 + stock.2

noncomputable def model : SourceModel Stock Unit Stock where
  admissible := fun _ => True
  act := fun _ state => ⟨transfer state.val, True.intro⟩
  observe := Subtype.val

noncomputable def initial (stock : Stock) : model.State := ⟨stock, True.intro⟩

def ReachesWithin (budget : Nat) (start target : Stock) : Prop :=
  ∃ actions : List Unit, actions.length ≤ budget ∧
    model.observe (model.run actions (initial start)) = target

theorem transfer_left (stock : Stock) : (transfer stock).1 = stock.1 - 1 := by
  rcases stock with ⟨left, right⟩
  cases left <;> rfl

theorem transfer_preserves_total (stock : Stock) : total (transfer stock) = total stock := by
  rcases stock with ⟨left, right⟩
  cases left <;> simp [transfer, total] <;> omega

theorem run_left (actions : List Unit) (state : model.State) :
    (model.run actions state).val.1 = state.val.1 - actions.length := by
  induction actions generalizing state with
  | nil => simp [SourceModel.run]
  | cons action rest ih =>
    rw [SourceModel.run, ih]
    change (transfer state.val).1 - rest.length = state.val.1 - (rest.length + 1)
    rw [transfer_left]
    omega

theorem run_preserves_total (actions : List Unit) (state : model.State) :
    total (model.run actions state).val = total state.val :=
  (Energy.preserves_runs_iff model (fun current => total current.val)).mpr
    (fun _ current => transfer_preserves_total current.val) actions state

theorem reaches_within_iff (budget : Nat) (start target : Stock) :
    ReachesWithin budget start target ↔
    total start = total target ∧ target.1 ≤ start.1 ∧ start.1 - target.1 ≤ budget := by
  constructor
  · rintro ⟨actions, within, reached⟩
    change (model.run actions (initial start)).val = target at reached
    have sameTotal := run_preserves_total actions (initial start)
    have remaining := run_left actions (initial start)
    rw [reached] at sameTotal remaining
    change target.1 = start.1 - actions.length at remaining
    exact ⟨sameTotal.symm, by omega, by omega⟩
  · rintro ⟨sameTotal, directed, enough⟩
    let actions := List.replicate (start.1 - target.1) ()
    have within : actions.length ≤ budget := by simpa [actions] using enough
    refine ⟨actions, within, ?_⟩
    let final := (model.run actions (initial start)).val
    have leftCount : final.1 = start.1 - (start.1 - target.1) := by
      simpa [final, actions, initial] using run_left actions (initial start)
    have leftMatches : final.1 = target.1 := by omega
    have totals : total final = total target :=
      (run_preserves_total actions (initial start)).trans sameTotal
    change final = target
    apply Prod.ext leftMatches
    simp only [total] at totals
    omega

theorem reverse_forbidden (budget : Nat) : total (0, 1) = total (1, 0) ∧
    ¬ ReachesWithin budget (0, 1) (1, 0) := by
  refine ⟨rfl, ?_⟩
  intro reaches
  have directed := ((reaches_within_iff budget (0, 1) (1, 0)).mp reaches).2.1
  exact Nat.not_succ_le_zero 0 directed

theorem budget_one_fails_budget_two_succeeds :
    ¬ ReachesWithin 1 (2, 0) (0, 2) ∧ ReachesWithin 2 (2, 0) (0, 2) := by
  constructor
  · intro reaches
    have enough := ((reaches_within_iff 1 (2, 0) (0, 2)).mp reaches).2.2
    omega
  · exact (reaches_within_iff 2 (2, 0) (0, 2)).mpr ⟨rfl, by omega, by omega⟩

theorem total_mismatch_forbidden (budget : Nat) : ¬ ReachesWithin budget (1, 0) (0, 2) := by
  intro reaches
  have sameTotal := ((reaches_within_iff budget (1, 0) (0, 2)).mp reaches).1
  cases sameTotal

theorem bulk_transfer_exceeds_unit_potential_bound :
    let bulk := transfer ∘ transfer
    bulk (2, 0) = (0, 2) ∧ ¬ ((2 : Int) - (bulk (2, 0)).1 ≤ 1) :=
  ⟨rfl, by decide⟩

end GCT.Examples.TransferBudget
