import Examples.IntegratedMechanism
import GCT.Branching.ObservationDiscrimination

namespace GCT.Examples.IntegratedMechanismBoundary

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.IntegratedMechanism
open scoped BigOperators

abbrev LowLaw := Distribution (Finset.univ : Finset (Bool × Bool))

theorem natural_low_laws_survive_shared_postprocessing {Readout : Type u} [Fintype Readout] [DecidableEq Readout]
    (read : Bool × Bool → Readout) :
    observedLaw (sharedLowLaw none) read = observedLaw (directLowLaw none) read :=
  congrArg (fun law : LowLaw => observedLaw law read) ordinary_low_laws_agree

noncomputable def secondVisibleLaw (law : LowLaw) : BinaryLaw := observedLaw law Prod.snd

private theorem second_visible_mass (law : LowLaw) (bit : Bool) :
    (secondVisibleLaw law).mass bit = law.mass (true, bit) + law.mass (false, bit) := by
  change readingProbability law Prod.snd bit = _
  rw [readingProbability, Finset.sum_filter, Fintype.sum_prod_type]
  cases bit <;> simp [Fintype.sum_bool]

theorem false_arm_second_visible_probabilities :
    (secondVisibleLaw (sharedLowLaw (some false))).mass true = 0 ∧
      (secondVisibleLaw (directLowLaw (some false))).mass true = 3 / 4 := by
  have shared (first second : Bool) := (clamped_low_record_probabilities false first second).1
  have direct (first second : Bool) := (clamped_low_record_probabilities false first second).2
  constructor <;> norm_num [second_visible_mass, shared, direct]

/-- A true reading in any trial excludes the exact shared-memory law after setting memory false. -/
theorem false_arm_shared_law_any_true_probability_zero (count : ℕ) :
    predicateProbability (independentSamples (secondVisibleLaw (sharedLowLaw (some false))) count)
      (fun batch => ∃ trial : Fin count, batch trial = true) = 0 := by
  classical
  rw [predicate_probability_eq_sum_ite]
  apply Finset.sum_eq_zero
  intro batch _
  by_cases someTrue : ∃ trial : Fin count, batch trial = true
  · rw [if_pos someTrue]
    obtain ⟨trial, hit⟩ := someTrue
    exact Finset.prod_eq_zero (Finset.mem_univ trial) (by rw [hit, false_arm_second_visible_probabilities.1])
  · simp [someTrue]

/-- Under the exact direct law, the probability of an all-false independent batch is `(1/4)^count`. -/
theorem false_arm_direct_law_all_false_probability (count : ℕ) :
    predicateProbability (independentSamples (secondVisibleLaw (directLowLaw (some false))) count)
      (fun batch => batch = fun _ => false) = (1 / 4 : ℝ) ^ count := by
  classical
  let law := secondVisibleLaw (directLowLaw (some false))
  have falseMass : law.mass false = 1 / 4 := by
    rw [binary_law_false_mass]
    change 1 - (secondVisibleLaw (directLowLaw (some false))).mass true = _
    rw [false_arm_second_visible_probabilities.2]
    norm_num
  calc
    _ = (independentSamples law count).mass (fun _ => false) := by
      rw [predicate_probability_eq_sum_ite]
      rw [Finset.sum_eq_single_of_mem (fun _ : Fin count => false) (Finset.mem_univ _)]
      · simp [law]
      · intro batch _ different
        simp [different]
    _ = _ := by simp [independentSamples, falseMass]

end GCT.Examples.IntegratedMechanismBoundary
