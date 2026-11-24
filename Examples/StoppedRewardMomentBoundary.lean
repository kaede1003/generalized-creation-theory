import GCT.Branching.RewardMoments
import GCT.Branching.StoppedFluxProjection
import GCT.Branching.StoppedReward
import GCT.Energy.BoundedResidual

namespace GCT.Examples.StoppedRewardMomentBoundary

open GCT.Branching GCT.Causality GCT.Energy GCT.Entropy
open scoped BigOperators

abbrev State := Bool × Bool

def observe (state : State) : Bool := state.1

noncomputable local instance : DecidableEq ℝ := Classical.decEq _

noncomputable def transition (_ : Unit) (start : State) :
    Distribution (Finset.univ : Finset State) where
  mass finish := if start.1 then (if finish = start then 1 else 0) else (if finish.1 then 1 / 2 else 0)
  nonnegative _ _ := by split <;> split <;> norm_num
  normalized := by
    obtain ⟨stage, bit⟩ := start
    cases stage <;> cases bit <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

noncomputable def stock (state : State) : ℝ := if state.1 && state.2 then 4 else 0

noncomputable def reward (_ : Unit) (start finish : State) : ℝ :=
  if start.1 then 1 else if start.2 = finish.2 then -1 else 1

noncomputable def flux (action : Unit) (start finish : State) : ℝ :=
  stock finish - stock start - reward action start finish

noncomputable def loggedLabel (action : Unit) (start finish : State) : Bool :=
  decide (2 < |flux action start finish|)

theorem residual_eq_reward (action : Unit) (start finish : State) :
    ledgerResidual stock flux action start finish = reward action start finish := by
  unfold ledgerResidual flux
  ring

theorem public_row_mass (action : Unit) (start : State) (target : Bool × Bool) :
    readingProbability (transition action start) (fun finish => (observe finish, loggedLabel action start finish))
        target =
      if observe start then (if (true, false) = target then 1 else 0)
      else (if (true, false) = target then 1 / 2 else 0) + (if (true, true) = target then 1 / 2 else 0) := by
  obtain ⟨stage, bit⟩ := start
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases stage <;> cases bit <;> norm_num [transition, observe, loggedLabel, flux, stock, reward, add_comm]

theorem public_rows_compatible : SameNextReadoutFluxProbabilities transition observe loggedLabel := by
  intro action first second same target
  rw [public_row_mass, public_row_mass, same]

theorem residual_marginal_mass (action : Unit) (start : State) (value : ℝ) :
    readingProbability (transition action start) (ledgerResidual stock flux action start) value =
      if observe start then (if (1 : ℝ) = value then 1 else 0)
      else (if (-1 : ℝ) = value then 1 / 2 else 0) + (if (1 : ℝ) = value then 1 / 2 else 0) := by
  obtain ⟨stage, bit⟩ := start
  simp only [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, residual_eq_reward]
  cases stage <;> cases bit <;> simp [transition, observe, reward, add_comm]

theorem residual_marginals_agree (action : Unit) (first second : State) (same : observe first = observe second)
    (value : ℝ) :
    readingProbability (transition action first) (ledgerResidual stock flux action first) value =
      readingProbability (transition action second) (ledgerResidual stock flux action second) value := by
  rw [residual_marginal_mass, residual_marginal_mass, same]

theorem initial_residual_moments (action : Unit) (hidden : Bool) :
    (∑ finish, (transition action (false, hidden)).mass finish *
      ledgerResidual stock flux action (false, hidden) finish) = 0 ∧
    (∑ finish, (transition action (false, hidden)).mass finish *
      (ledgerResidual stock flux action (false, hidden) finish) ^ 2) = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, residual_eq_reward]
  cases hidden <;> norm_num [transition, reward]

private theorem second_cell_moment_eq_mass (action : Unit) (start : State) (target : Bool × Bool) :
    rewardMomentAt (transition action start) (fun finish => (observe finish, loggedLabel action start finish))
      (ledgerResidual stock flux action start) target 2 =
    readingProbability (transition action start) (fun finish => (observe finish, loggedLabel action start finish))
      target := by
  unfold rewardMomentAt readingProbability
  apply Finset.sum_congr rfl
  intro finish _
  have squareOne : (reward action start finish) ^ 2 = 1 := by
    unfold reward
    split
    · norm_num
    · split <;> norm_num
  rw [residual_eq_reward, squareOne, mul_one]

theorem second_cell_moments_agree (action : Unit) (first second : State) (same : observe first = observe second)
    (target : Bool × Bool) :
    rewardMomentAt (transition action first) (fun finish => (observe finish, loggedLabel action first finish))
      (ledgerResidual stock flux action first) target 2 =
    rewardMomentAt (transition action second) (fun finish => (observe finish, loggedLabel action second finish))
      (ledgerResidual stock flux action second) target 2 := by
  rw [second_cell_moment_eq_mass, second_cell_moment_eq_mass]
  exact public_rows_compatible action first second same target

theorem continuing_cell_first_moments_differ :
    rewardMomentAt (transition () (false, false))
      (fun finish => (observe finish, loggedLabel () (false, false) finish))
      (ledgerResidual stock flux () (false, false)) (true, false) 1 = -(1 / 2) ∧
    rewardMomentAt (transition () (false, true))
      (fun finish => (observe finish, loggedLabel () (false, true) finish))
      (ledgerResidual stock flux () (false, true)) (true, false) 1 = 1 / 2 := by
  simp only [rewardMomentAt, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, residual_eq_reward]
  norm_num [transition, observe, loggedLabel, flux, stock, reward]

abbrev History := List (Unit × (Bool × Bool))

noncomputable def fixedAction (_ : History) (_ : Bool) : Distribution (Finset.univ : Finset Unit) :=
  pointDistribution ()

noncomputable def stopOnLabelOne (history : History) (_ : Bool) : Bool :=
  history.any fun entry => entry.2.2

noncomputable def square (outcome : Bool × ℝ) : ℝ := outcome.2 ^ 2

theorem stopped_second_moments_differ :
    expectedAtObservedRewardStop transition observe loggedLabel (ledgerResidual stock flux)
      fixedAction stopOnLabelOne square 2 [] (false, false) 0 = 1 / 2 ∧
    expectedAtObservedRewardStop transition observe loggedLabel (ledgerResidual stock flux)
      fixedAction stopOnLabelOne square 2 [] (false, true) 0 = 5 / 2 := by
  simp only [expectedAtObservedRewardStop, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    fixedAction, point_distribution_mass_self, one_mul, residual_eq_reward]
  norm_num [transition, observe, loggedLabel, flux, stock, reward, stopOnLabelOne, square]

end GCT.Examples.StoppedRewardMomentBoundary
