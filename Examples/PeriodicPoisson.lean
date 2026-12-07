import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedIdent.Examples.PeriodicPoisson

abbrev Profile := ℚ × ℚ × ℚ

noncomputable def total (profile : Profile) : ℚ := profile.1 + profile.2.1 + profile.2.2

noncomputable def laplacian (potential : Profile) : Profile :=
  let sum := total potential
  (sum - 3 * potential.1, sum - 3 * potential.2.1, sum - 3 * potential.2.2)

noncomputable def normalizedPotential (source : Profile) : Profile :=
  (-source.1 / 3, -source.2.1 / 3, -source.2.2 / 3)

noncomputable def add (first second : Profile) : Profile :=
  (first.1 + second.1, first.2.1 + second.2.1, first.2.2 + second.2.2)

noncomputable def difference (first second : Profile) : Profile :=
  (first.1 - second.1, first.2.1 - second.2.1, first.2.2 - second.2.2)

theorem laplacian_total_zero (potential : Profile) : total (laplacian potential) = 0 := by
  simp only [total, laplacian]
  ring

theorem normalized_potential_solves (source : Profile) (balanced : total source = 0) :
    total (normalizedPotential source) = 0 ∧ laplacian (normalizedPotential source) = source := by
  have zeroMean : total (normalizedPotential source) = 0 := by
    simp only [total] at balanced
    simp only [total, normalizedPotential]
    linarith only [balanced]
  refine ⟨zeroMean, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    simp only [laplacian, zeroMean] <;> simp only [normalizedPotential] <;> ring

theorem solvable_iff_zero_total (source : Profile) :
    (∃ potential, laplacian potential = source) ↔ total source = 0 := by
  constructor
  · rintro ⟨potential, rfl⟩
    exact laplacian_total_zero potential
  · intro balanced
    exact ⟨normalizedPotential source, (normalized_potential_solves source balanced).2⟩

theorem same_source_iff_constant_shift (first second : Profile) :
    laplacian first = laplacian second ↔
      ∃ shift : ℚ, second = add first (shift, shift, shift) := by
  constructor
  · intro same
    have firstEq := congrArg Prod.fst same
    have secondEq := congrArg (fun profile : Profile => profile.2.1) same
    have thirdEq := congrArg (fun profile : Profile => profile.2.2) same
    dsimp only [laplacian] at firstEq secondEq thirdEq
    refine ⟨(total second - total first) / 3, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · dsimp only [add]
      linarith only [firstEq]
    · dsimp only [add]
      linarith only [secondEq]
    · dsimp only [add]
      linarith only [thirdEq]
  · rintro ⟨shift, rfl⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [add, laplacian, total] <;> ring

theorem nonnegative_source_must_vanish (source : Profile)
    (first : 0 ≤ source.1) (second : 0 ≤ source.2.1) (third : 0 ≤ source.2.2)
    (solves : ∃ potential, laplacian potential = source) : source = (0, 0, 0) := by
  have balanced := (solvable_iff_zero_total source).mp solves
  simp only [total] at balanced
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> linarith only [balanced, first, second, third]

noncomputable def exchange (start potential : Profile) : Profile := add start (laplacian potential)

theorem total_add (first second : Profile) : total (add first second) = total first + total second := by
  simp only [total, add]
  ring

theorem exchange_preserves_total (start potential : Profile) :
    total (exchange start potential) = total start := by
  rw [exchange, total_add, laplacian_total_zero, add_zero]

theorem momentum_target_iff (start target : Profile) :
    (∃ potential, exchange start potential = target) ↔ total target = total start := by
  constructor
  · rintro ⟨potential, rfl⟩
    exact exchange_preserves_total start potential
  · intro sameTotal
    have balanced : total (difference target start) = 0 := by
      simp only [total, difference] at sameTotal ⊢
      linarith only [sameTotal]
    obtain ⟨potential, solves⟩ := (solvable_iff_zero_total (difference target start)).mpr balanced
    refine ⟨potential, ?_⟩
    rw [exchange, solves]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [add, difference] <;> ring

theorem external_impulse_total (start potential external : Profile) :
    total (add (exchange start potential) external) = total start + total external := by
  rw [total_add, exchange_preserves_total]

def Bounded (bound : ℚ) (profile : Profile) : Prop :=
  (-bound ≤ profile.1 ∧ profile.1 ≤ bound) ∧
    (-bound ≤ profile.2.1 ∧ profile.2.1 ≤ bound) ∧
    (-bound ≤ profile.2.2 ∧ profile.2.2 ≤ bound)

theorem laplacian_bounded (bound : ℚ) (potential : Profile) (bounded : Bounded bound potential) :
    Bounded (4 * bound) (laplacian potential) := by
  rcases bounded with ⟨⟨firstLow, firstHigh⟩, ⟨secondLow, secondHigh⟩, thirdLow, thirdHigh⟩
  dsimp only [Bounded, laplacian, total]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem target_reachable_with_unrestricted_drive :
    ∃ potential, exchange (0, 0, 0) potential = (5, -5, 0) :=
  (momentum_target_iff (0, 0, 0) (5, -5, 0)).mpr (by norm_num [total])

theorem bounded_exchange_cannot_reach (potential : Profile) (bounded : Bounded 1 potential) :
    exchange (0, 0, 0) potential ≠ (5, -5, 0) := by
  intro reached
  have upper := (laplacian_bounded 1 potential bounded).1.2
  have firstEq := congrArg Prod.fst reached
  change 0 + (laplacian potential).1 = 5 at firstEq
  linarith only [upper, firstEq]

theorem balanced_source_example :
    laplacian ((-1 : ℚ) / 3, (1 : ℚ) / 3, 0) = (1, -1, 0) := by
  norm_num [laplacian, total]

theorem nonzero_total_source_impossible :
    ¬ ∃ potential : Profile, laplacian potential = (1, 0, 0) := by
  intro solvable
  have balanced := (solvable_iff_zero_total (1, 0, 0)).mp solvable
  norm_num [total] at balanced

end VerifiedIdent.Examples.PeriodicPoisson
