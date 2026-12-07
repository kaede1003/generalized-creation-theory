import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Examples.TripleObservationCoupling

open VerifiedIdent.Branching VerifiedIdent.Entropy

abbrev PairLaw := Distribution (Finset.univ : Finset (Bool × Bool))
abbrev Triple := Bool × Bool × Bool

/-- The two equal outcomes or the two unequal outcomes each receive mass one half. -/
noncomputable def fairPair (equal : Bool) : PairLaw where
  mass pair := if decide (pair.1 = pair.2) = equal then 1 / 2 else 0
  nonnegative _ _ := by split <;> norm_num
  normalized := by
    cases equal <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

def pairAB (triple : Triple) : Bool × Bool := (triple.1, triple.2.1)

def pairBC (triple : Triple) : Bool × Bool := (triple.2.1, triple.2.2)

def pairAC (triple : Triple) : Bool × Bool := (triple.1, triple.2.2)

theorem every_pair_coordinate_is_fair (equal bit : Bool) :
    readingProbability (fairPair equal) Prod.fst bit = 1 / 2 ∧
      readingProbability (fairPair equal) Prod.snd bit = 1 / 2 := by
  cases equal <;> cases bit <;>
    norm_num [readingProbability, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, fairPair]

theorem local_pair_laws_agree_on_all_overlaps (bit : Bool) :
    readingProbability (fairPair true) Prod.fst bit = readingProbability (fairPair false) Prod.fst bit ∧
      readingProbability (fairPair true) Prod.snd bit = readingProbability (fairPair true) Prod.fst bit ∧
      readingProbability (fairPair true) Prod.snd bit = readingProbability (fairPair false) Prod.snd bit := by
  obtain ⟨equalFirst, equalSecond⟩ := every_pair_coordinate_is_fair true bit
  obtain ⟨unequalFirst, unequalSecond⟩ := every_pair_coordinate_is_fair false bit
  exact ⟨equalFirst.trans unequalFirst.symm, equalSecond.trans equalFirst.symm, equalSecond.trans unequalSecond.symm⟩

private theorem mass_zero_when_pair_probability_zero
    (joint : Distribution (Finset.univ : Finset Triple)) (project : Triple → Bool × Bool) (triple : Triple)
    (zero : readingProbability joint project (project triple) = 0) :
    joint.mass triple = 0 := by
  have upper : joint.mass triple ≤ readingProbability joint project (project triple) := by
    unfold readingProbability
    exact Finset.single_le_sum (fun other included => joint.nonnegative other (Finset.mem_filter.mp included).1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ triple, rfl⟩)
  exact le_antisymm (upper.trans_eq zero) (joint.nonnegative triple (Finset.mem_univ triple))

/-- AB and BC agree almost surely while AC disagrees almost surely, so no triple law realizes these marginals. -/
theorem no_joint_realizes_the_three_pair_laws :
    ¬ ∃ joint : Distribution (Finset.univ : Finset Triple),
      (∀ pair, readingProbability joint pairAB pair = (fairPair true).mass pair) ∧
      (∀ pair, readingProbability joint pairBC pair = (fairPair true).mass pair) ∧
      (∀ pair, readingProbability joint pairAC pair = (fairPair false).mass pair) := by
  rintro ⟨joint, abLaw, bcLaw, acLaw⟩
  have allZero (triple : Triple) : joint.mass triple = 0 := by
    rcases triple with ⟨a, b, c⟩
    by_cases ab : a = b
    · by_cases bc : b = c
      · apply mass_zero_when_pair_probability_zero joint pairAC
        rw [acLaw]
        simp [fairPair, pairAC, ab.trans bc]
      · apply mass_zero_when_pair_probability_zero joint pairBC
        rw [bcLaw]
        simp [fairPair, pairBC, bc]
    · apply mass_zero_when_pair_probability_zero joint pairAB
      rw [abLaw]
      simp [fairPair, pairAB, ab]
  have total := joint.normalized
  simp [allZero] at total

end VerifiedIdent.Examples.TripleObservationCoupling
