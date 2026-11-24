import GCT.Branching.History

namespace GCT.Causality

theorem mem_region_after_bound (model : SourceModel Raw Action Observation)
    (rank : model.State → Nat) (region : model.State → Prop)
    (zeroInside : ∀ state, rank state = 0 → region state)
    (closed : ∀ action state, region state → region (model.act action state))
    (drops : ∀ action state, ¬ region state → rank (model.act action state) < rank state)
    (actions : List Action) (state : model.State) (enough : rank state ≤ actions.length) :
    region (model.run actions state) := by
  induction actions generalizing state with
  | nil => exact zeroInside state (Nat.eq_zero_of_le_zero enough)
  | cons action rest ih =>
    by_cases inside : region state
    · exact Branching.law_inherited model region closed (action :: rest) state inside
    · exact ih (model.act action state)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (drops action state inside) enough))

end GCT.Causality
