import VerifiedIdent.Causality.BinaryWordReturn

namespace VerifiedIdent.Examples.BinaryWordReturn

open VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev State := Fin 4
abbrev Prior := Distribution (Finset.univ : Finset State)

noncomputable def channel (state : State) : BinaryLaw :=
  binaryDistribution ((2 * (state.val : ℝ) + 1) / 8) (by positivity) (by
    have valueBound : (state.val : ℝ) ≤ 3 := by
      exact_mod_cast (show state.val ≤ 3 by omega)
    linarith)

noncomputable def firstPrior : Prior where
  mass state := if state.val = 0 then 1 / 4 else if state.val = 2 then 3 / 4 else 0
  nonnegative _ _ := by split_ifs <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]

noncomputable def secondPrior : Prior where
  mass state := if state.val = 1 then 3 / 4 else if state.val = 3 then 1 / 4 else 0
  nonnegative _ _ := by split_ifs <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]

theorem first_two_moments_agree (k : ℕ) (bounded : k ≤ 2) :
    expectation firstPrior (fun state => (channel state).mass true ^ k) =
      expectation secondPrior (fun state => (channel state).mass true ^ k) := by
  interval_cases k <;>
    norm_num [expectation, firstPrior, secondPrior, channel, binaryDistribution, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]

theorem agree_for_up_to_two_reads (reads : ℕ) (bounded : reads ≤ 2) :
    mixture firstPrior (binaryWordChannel channel reads) = mixture secondPrior (binaryWordChannel channel reads) :=
  (binary_word_return_eq_iff_moments firstPrior secondPrior channel reads).mpr
    (fun k withinReads => first_two_moments_agree k (Nat.le_trans withinReads bounded))

theorem zero_read_laws_agree :
    mixture firstPrior (binaryWordChannel channel 0) = mixture secondPrior (binaryWordChannel channel 0) :=
  agree_for_up_to_two_reads 0 (by decide)

theorem third_moments_differ :
    expectation firstPrior (fun state => (channel state).mass true ^ 3) = 47 / 256 ∧
    expectation secondPrior (fun state => (channel state).mass true ^ 3) = 53 / 256 := by
  norm_num [expectation, firstPrior, secondPrior, channel, binaryDistribution, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]

theorem three_read_all_true_probabilities :
    (mixture firstPrior (binaryWordChannel channel 3)).mass (fun _ => true) = 47 / 256 ∧
    (mixture secondPrior (binaryWordChannel channel 3)).mass (fun _ => true) = 53 / 256 := by
  have allTrue (prior : Prior) : (mixture prior (binaryWordChannel channel 3)).mass (fun _ => true) =
      expectation prior (fun state => (channel state).mass true ^ 3) := by
    simp only [mixture, expectation, binary_word_channel_all_true]
  simpa only [allTrue] using third_moments_differ

theorem three_read_laws_differ :
    mixture firstPrior (binaryWordChannel channel 3) ≠ mixture secondPrior (binaryWordChannel channel 3) := by
  intro same
  have third := (binary_word_return_eq_iff_moments firstPrior secondPrior channel 3).mp same 3 (by decide)
  rw [third_moments_differ.1, third_moments_differ.2] at third
  norm_num at third

end VerifiedIdent.Examples.BinaryWordReturn
