import GCT.Energy.AdaptiveExpectedInvariant
import Examples.ExpectedInvariant

namespace GCT.Examples.AdaptiveExpectedInvariant

open GCT.Causality GCT.Energy GCT.Entropy
open GCT.Examples.ExpectedInvariant (Stock quantity fairTransition fair_step_preserves_expectation)
open scoped BigOperators

private theorem sum_commands (f : Bool → ℝ) : (∑ action : Bool, f action) = f false + f true := by
  have all : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [all]
  simp [Finset.sum_insert]

private noncomputable def fairCommands : Distribution (Finset.univ : Finset Bool) where
  mass _ := 1 / 2
  nonnegative _ _ := by norm_num
  normalized := by rw [sum_commands]; norm_num

private theorem point_expectation (chosen : Stock) :
    (∑ finish : Stock, (pointDistribution chosen).mass finish * quantity finish) = quantity chosen := by
  rw [Finset.sum_eq_single_of_mem chosen (Finset.mem_univ chosen)]
  · simp
  · intro finish _ different
    simp [different]

noncomputable def holdOrFairSplit (action : Bool) (start : Stock) : Distribution (Finset.univ : Finset Stock) :=
  if action then fairTransition () start else pointDistribution start

theorem hold_and_fair_split_preserve_expectation (action : Bool) (start : Stock) :
    (∑ finish : Stock, (holdOrFairSplit action start).mass finish * quantity finish) = quantity start := by
  cases action
  · exact point_expectation start
  · exact fair_step_preserves_expectation () start

theorem hold_or_fair_split_preserves_under_stage_rules
    (rules : List (Stock → Distribution (Finset.univ : Finset Bool))) (start : Stock) :
    expectedAfterStageRules holdOrFairSplit quantity rules start = quantity start :=
  (expected_after_stage_rules_preserves_iff holdOrFairSplit quantity).mpr
    hold_and_fair_split_preserve_expectation rules start

noncomputable def randomizeAtCenter (start : Stock) : Distribution (Finset.univ : Finset Bool) :=
  if start.val = 1 then fairCommands else pointDistribution false

theorem randomize_at_center_holds_elsewhere (start : Stock) (outside : start.val ≠ 1) :
    (randomizeAtCenter start).mass false = 1 := by
  simp [randomizeAtCenter, outside]

theorem randomized_center_stock_probabilities :
    (mixedTransition holdOrFairSplit randomizeAtCenter 1).mass 0 = 1 / 4 ∧
      (mixedTransition holdOrFairSplit randomizeAtCenter 1).mass 1 = 1 / 2 ∧
      (mixedTransition holdOrFairSplit randomizeAtCenter 1).mass 2 = 1 / 4 := by
  have down : (fairTransition () 1).mass 0 = 1 / 2 := rfl
  have middle : (fairTransition () 1).mass 1 = 0 := rfl
  have up : (fairTransition () 1).mass 2 = 1 / 2 := by
    change 1 - (1 / 2 : ℝ) = 1 / 2
    norm_num
  have zeroDifferent : (0 : Stock) ≠ 1 := by decide
  have twoDifferent : (2 : Stock) ≠ 1 := by decide
  simp only [mixedTransition, mixture, sum_commands]
  norm_num [randomizeAtCenter, fairCommands, holdOrFairSplit, down, middle, up, zeroDifferent, twoDifferent]

noncomputable def downOrUp (action : Bool) (start : Stock) : Distribution (Finset.univ : Finset Stock) :=
  pointDistribution (if start.val = 1 then if action then 2 else 0 else start)

noncomputable def uniformRule (_ : Stock) : Distribution (Finset.univ : Finset Bool) := fairCommands

private theorem uniform_step_preserves (start : Stock) :
    (∑ finish : Stock, (mixedTransition downOrUp uniformRule start).mass finish * quantity finish) = quantity start := by
  rw [mixed_transition_expectation, sum_commands]
  by_cases middle : start.val = 1
  · simp [uniformRule, fairCommands, downOrUp, middle, point_expectation]
    norm_num [quantity, middle, Fin.coe_ofNat_eq_mod]
  · simp [uniformRule, fairCommands, downOrUp, middle, point_expectation]
    ring

theorem uniform_repetitions_preserve_expectation (steps : Nat) (start : Stock) :
    expectedAfterStageRules downOrUp quantity (List.replicate steps uniformRule) start = quantity start := by
  unfold expectedAfterStageRules
  induction steps generalizing start with
  | zero => rfl
  | succ _ ih => simpa only [List.replicate_succ, expectedAfter, ih] using uniform_step_preserves start

noncomputable def chooseUpAtCenter (start : Stock) : Distribution (Finset.univ : Finset Bool) :=
  pointDistribution (if start.val = 1 then true else false)

theorem choose_up_at_center_changes_expectation :
    expectedAfterStageRules downOrUp quantity [chooseUpAtCenter] 1 = 2 ∧ quantity 1 = 1 := by
  unfold expectedAfterStageRules
  rw [expected_after_singleton, mixed_transition_expectation, sum_commands]
  simp [chooseUpAtCenter, downOrUp, point_expectation, Fin.coe_ofNat_eq_mod]
  norm_num [quantity, Fin.coe_ofNat_eq_mod]

end GCT.Examples.AdaptiveExpectedInvariant
