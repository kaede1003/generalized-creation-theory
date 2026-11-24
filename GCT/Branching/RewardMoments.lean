import GCT.Branching.ObservationLaw

namespace GCT.Branching

open GCT.Entropy
open scoped BigOperators

variable {First : Type u} {Second : Type v} {Target : Type w} [DecidableEq Target]
variable {firstBranches : Finset First} {secondBranches : Finset Second}

/-- The probability-weighted reward moment in a single observed cell. -/
noncomputable def rewardMomentAt (weights : Distribution firstBranches) (read : First → Target)
    (reward : First → ℝ) (target : Target) (k : ℕ) : ℝ :=
  ∑ branch ∈ firstBranches with read branch = target, weights.mass branch * reward branch ^ k

theorem reward_moment_at_pushforward {Intermediate : Type z} [DecidableEq Intermediate]
    (weights : Distribution firstBranches) (observe : First → Intermediate) (readings : Finset Intermediate)
    (covers : ∀ branch ∈ firstBranches, observe branch ∈ readings)
    (read : Intermediate → Target) (reward : Intermediate → ℝ) (target : Target) (k : ℕ) :
    rewardMomentAt (pushforwardDistribution weights observe readings covers) read reward target k =
      rewardMomentAt weights (read ∘ observe) (reward ∘ observe) target k := by
  simpa only [rewardMomentAt, pushforwardDistribution, Finset.sum_filter, mul_ite, mul_zero, Function.comp_apply] using
    (sum_weighted_by_reading weights observe
      (fun reading => if read reading = target then reward reading ^ k else 0) readings covers).symm

private theorem sum_weighted_quadratic_by_cell
    (weights : Distribution firstBranches) (read : First → Target) (reward : First → ℝ)
    (targets : Finset Target) (covers : ∀ branch ∈ firstBranches, read branch ∈ targets)
    (constant linear quadratic : Target → ℝ) :
    (∑ branch ∈ firstBranches, weights.mass branch *
        (constant (read branch) + linear (read branch) * reward branch + quadratic (read branch) * reward branch ^ 2)) =
      ∑ target ∈ targets, (constant target * rewardMomentAt weights read reward target 0 +
        linear target * rewardMomentAt weights read reward target 1 +
        quadratic target * rewardMomentAt weights read reward target 2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := read) (t := targets) covers]
  apply Finset.sum_congr rfl
  intro target _
  unfold rewardMomentAt
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro branch included
  rw [(Finset.mem_filter.mp included).2]
  ring

theorem sum_weighted_quadratics_eq_of_moments
    (firstWeights : Distribution firstBranches) (secondWeights : Distribution secondBranches)
    (firstRead : First → Target) (secondRead : Second → Target) (firstReward : First → ℝ) (secondReward : Second → ℝ)
    (same : ∀ target k, k ≤ 2 → rewardMomentAt firstWeights firstRead firstReward target k =
      rewardMomentAt secondWeights secondRead secondReward target k)
    (constant linear quadratic : Target → ℝ) :
    (∑ branch ∈ firstBranches, firstWeights.mass branch * (constant (firstRead branch) +
      linear (firstRead branch) * firstReward branch + quadratic (firstRead branch) * firstReward branch ^ 2)) =
    ∑ branch ∈ secondBranches, secondWeights.mass branch * (constant (secondRead branch) +
      linear (secondRead branch) * secondReward branch + quadratic (secondRead branch) * secondReward branch ^ 2) := by
  let targets := firstBranches.image firstRead ∪ secondBranches.image secondRead
  have firstCovers : ∀ branch ∈ firstBranches, firstRead branch ∈ targets :=
    fun _ included => Finset.mem_union_left _ (Finset.mem_image_of_mem _ included)
  have secondCovers : ∀ branch ∈ secondBranches, secondRead branch ∈ targets :=
    fun _ included => Finset.mem_union_right _ (Finset.mem_image_of_mem _ included)
  rw [sum_weighted_quadratic_by_cell firstWeights firstRead firstReward targets firstCovers,
    sum_weighted_quadratic_by_cell secondWeights secondRead secondReward targets secondCovers]
  apply Finset.sum_congr rfl
  intro target _
  rw [same target 0 (by decide), same target 1 (by decide), same target 2 (by decide)]

theorem reward_moments_eq_iff_quadratic_tests
    (firstWeights : Distribution firstBranches) (secondWeights : Distribution secondBranches)
    (firstRead : First → Target) (secondRead : Second → Target) (firstReward : First → ℝ) (secondReward : Second → ℝ) :
    (∀ target k, k ≤ 2 → rewardMomentAt firstWeights firstRead firstReward target k =
      rewardMomentAt secondWeights secondRead secondReward target k) ↔
    ∀ constant linear quadratic : Target → ℝ,
      (∑ branch ∈ firstBranches, firstWeights.mass branch * (constant (firstRead branch) +
        linear (firstRead branch) * firstReward branch + quadratic (firstRead branch) * firstReward branch ^ 2)) =
      ∑ branch ∈ secondBranches, secondWeights.mass branch * (constant (secondRead branch) +
        linear (secondRead branch) * secondReward branch + quadratic (secondRead branch) * secondReward branch ^ 2) := by
  constructor
  · exact sum_weighted_quadratics_eq_of_moments firstWeights secondWeights firstRead secondRead firstReward secondReward
  · intro tests target k bound
    let indicator : Target → ℝ := fun reading => if reading = target then 1 else 0
    interval_cases k
    · simpa [rewardMomentAt, indicator, Finset.sum_filter, mul_ite] using tests indicator (fun _ => 0) (fun _ => 0)
    · simpa [rewardMomentAt, indicator, Finset.sum_filter, ite_mul, mul_ite] using tests (fun _ => 0) indicator (fun _ => 0)
    · simpa [rewardMomentAt, indicator, Finset.sum_filter, ite_mul, mul_ite] using tests (fun _ => 0) (fun _ => 0) indicator

end GCT.Branching
