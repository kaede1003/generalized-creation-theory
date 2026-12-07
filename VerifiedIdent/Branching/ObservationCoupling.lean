import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

variable {Left : Type u} {Right : Type v} {Overlap : Type w}
variable [Fintype Left] [Fintype Right] [DecidableEq Overlap]

private noncomputable def matchingMass
    (left : Distribution (Finset.univ : Finset Left))
    (right : Distribution (Finset.univ : Finset Right))
    (leftRead : Left → Overlap) (rightRead : Right → Overlap) (a : Left) (b : Right) : ℝ :=
  if leftRead a = rightRead b then
    left.mass a / readingProbability left leftRead (leftRead a) * right.mass b
  else 0

private theorem sum_matching_mass_right
    (left : Distribution (Finset.univ : Finset Left))
    (right : Distribution (Finset.univ : Finset Right))
    (leftRead : Left → Overlap) (rightRead : Right → Overlap)
    (agrees : ∀ readout, readingProbability left leftRead readout =
      readingProbability right rightRead readout) (a : Left) :
    (∑ b, matchingMass left right leftRead rightRead a b) = left.mass a := by
  let overlap := readingProbability left leftRead (leftRead a)
  calc
    _ = ∑ b ∈ Finset.univ with rightRead b = leftRead a, left.mass a / overlap * right.mass b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases matched : leftRead a = rightRead b
      · simp [matchingMass, overlap, matched]
      · simp [matchingMass, matched, Ne.symm matched]
    _ = left.mass a / overlap * overlap := by
      rw [← Finset.mul_sum]
      change left.mass a / overlap * readingProbability right rightRead (leftRead a) =
        left.mass a / overlap * overlap
      rw [← agrees (leftRead a)]
    _ = left.mass a := by
      by_cases zero : overlap = 0
      · have bound : left.mass a ≤ overlap :=
          Finset.single_le_sum (f := left.mass)
            (fun b listed => left.nonnegative b (Finset.mem_filter.mp listed).1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
        have massZero := le_antisymm (bound.trans_eq zero) (left.nonnegative a (Finset.mem_univ a))
        simp [massZero, zero]
      · exact div_mul_cancel₀ _ zero

private theorem matching_mass_swap
    (left : Distribution (Finset.univ : Finset Left))
    (right : Distribution (Finset.univ : Finset Right))
    (leftRead : Left → Overlap) (rightRead : Right → Overlap)
    (agrees : ∀ readout, readingProbability left leftRead readout =
      readingProbability right rightRead readout) (a : Left) (b : Right) :
    matchingMass left right leftRead rightRead a b = matchingMass right left rightRead leftRead b a := by
  by_cases matched : leftRead a = rightRead b
  · simp only [matchingMass, if_pos matched, if_pos matched.symm, ← matched, agrees, div_eq_mul_inv]
    ac_rfl
  · simp [matchingMass, matched, Ne.symm matched]

private theorem reading_probability_fst_eq_sum [DecidableEq Left]
    (joint : Distribution (Finset.univ : Finset (Left × Right))) (a : Left) :
    readingProbability joint Prod.fst a = ∑ b, joint.mass (a, b) := by
  rw [readingProbability, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  · intro other _ different
    simp [different]

private theorem reading_probability_snd_eq_sum [DecidableEq Right]
    (joint : Distribution (Finset.univ : Finset (Left × Right))) (b : Right) :
    readingProbability joint Prod.snd b = ∑ a, joint.mass (a, b) := by
  rw [readingProbability, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · simp
  · intro other _ different
    simp [different]

/-- Two laws have a joint law supported on agreeing readouts exactly when every
overlap reading has the same probability under both laws. -/
theorem exists_observation_coupling_iff_reading_probabilities_agree
    [DecidableEq Left] [DecidableEq Right]
    (left : Distribution (Finset.univ : Finset Left))
    (right : Distribution (Finset.univ : Finset Right))
    (leftRead : Left → Overlap) (rightRead : Right → Overlap) :
    (∃ joint : Distribution (Finset.univ : Finset (Left × Right)),
        (∀ a, readingProbability joint Prod.fst a = left.mass a) ∧
        (∀ b, readingProbability joint Prod.snd b = right.mass b) ∧
        (∀ a b, leftRead a ≠ rightRead b → joint.mass (a, b) = 0)) ↔
      ∀ readout, readingProbability left leftRead readout = readingProbability right rightRead readout := by
  constructor
  · rintro ⟨joint, agreesLeft, agreesRight, supported⟩ readout
    have leftMarginal : pushforwardDistribution joint Prod.fst (Finset.univ : Finset Left)
        (fun _ _ => Finset.mem_univ _) = left :=
      distribution_eq_of_mass (funext agreesLeft)
    have rightMarginal : pushforwardDistribution joint Prod.snd (Finset.univ : Finset Right)
        (fun _ _ => Finset.mem_univ _) = right :=
      distribution_eq_of_mass (funext agreesRight)
    calc
      readingProbability left leftRead readout =
          readingProbability joint (leftRead ∘ Prod.fst) readout := by
        rw [← leftMarginal, reading_probability_pushforward]
      _ = readingProbability joint (rightRead ∘ Prod.snd) readout := by
        simp only [readingProbability, Finset.sum_filter, Function.comp_apply]
        apply Finset.sum_congr rfl
        rintro ⟨a, b⟩ _
        by_cases matched : leftRead a = rightRead b
        · simp [matched]
        · simp [supported a b matched]
      _ = readingProbability right rightRead readout := by
        rw [← rightMarginal, reading_probability_pushforward]
  · intro agrees
    let joint : Distribution (Finset.univ : Finset (Left × Right)) :=
      { mass := fun pair => matchingMass left right leftRead rightRead pair.1 pair.2
        nonnegative := by
          rintro ⟨a, b⟩ _
          unfold matchingMass
          split
          · exact mul_nonneg (div_nonneg (left.nonnegative a (Finset.mem_univ a))
              (Finset.sum_nonneg fun _ included => left.nonnegative _ (Finset.mem_filter.mp included).1))
              (right.nonnegative b (Finset.mem_univ b))
          · exact le_rfl
        normalized := by
          rw [Fintype.sum_prod_type]
          simp only [sum_matching_mass_right left right leftRead rightRead agrees]
          exact left.normalized }
    refine ⟨joint, ?_, ?_, ?_⟩
    · intro a
      rw [reading_probability_fst_eq_sum]
      exact sum_matching_mass_right left right leftRead rightRead agrees a
    · intro b
      rw [reading_probability_snd_eq_sum]
      change (∑ a, matchingMass left right leftRead rightRead a b) = right.mass b
      simp_rw [matching_mass_swap left right leftRead rightRead agrees]
      exact sum_matching_mass_right right left rightRead leftRead (fun readout => (agrees readout).symm) b
    · intro a b different
      exact if_neg different

theorem exists_observation_coupling_iff_pushforward_eq
    [DecidableEq Left] [DecidableEq Right] [Fintype Overlap]
    (left : Distribution (Finset.univ : Finset Left))
    (right : Distribution (Finset.univ : Finset Right))
    (leftRead : Left → Overlap) (rightRead : Right → Overlap) :
    (∃ joint : Distribution (Finset.univ : Finset (Left × Right)),
        (∀ a, readingProbability joint Prod.fst a = left.mass a) ∧
        (∀ b, readingProbability joint Prod.snd b = right.mass b) ∧
        (∀ a b, leftRead a ≠ rightRead b → joint.mass (a, b) = 0)) ↔
      pushforwardDistribution left leftRead Finset.univ (fun _ _ => Finset.mem_univ _) =
        pushforwardDistribution right rightRead Finset.univ (fun _ _ => Finset.mem_univ _) := by
  rw [exists_observation_coupling_iff_reading_probabilities_agree]
  constructor
  · intro agrees
    exact distribution_eq_of_mass (funext agrees)
  · intro same readout
    exact congrArg (fun law => law.mass readout) same

end VerifiedIdent.Branching
