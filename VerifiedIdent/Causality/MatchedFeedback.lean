import VerifiedIdent.Branching.InfiniteTrace
import VerifiedIdent.Causality.BinaryPairReturn
import VerifiedIdent.Causality.ProbabilisticFeedback
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace VerifiedIdent.Causality.MatchedFeedback

open VerifiedIdent.Branching VerifiedIdent.Entropy
open scoped BigOperators

/-- The first observed bit is delivered to the second-round channel in the self-feedback arm. -/
noncomputable def selfJointLaw (prior : BinaryLaw) (channel : Bool → BinaryLaw) : BinaryPairLaw where
  mass outcomes := prior.mass outcomes.1 * (channel outcomes.1).mass outcomes.2
  nonnegative outcomes _ := mul_nonneg (prior.nonnegative outcomes.1 (Finset.mem_univ _))
    ((channel outcomes.1).nonnegative outcomes.2 (Finset.mem_univ _))
  normalized := by
    rw [Fintype.sum_prod_type]
    change (∑ first : Bool, ∑ next : Bool, prior.mass first * (channel first).mass next) = 1
    simp_rw [← Finset.mul_sum, Distribution.normalized, mul_one]
    exact prior.normalized

/-- The supplied input is independently prerecorded and averaged over its own law. -/
noncomputable def prerecordedJointLaw (prior prerecorded : BinaryLaw) (channel : Bool → BinaryLaw) :
    BinaryPairLaw := independentBinaryPair prior (mixture prerecorded channel)

/-- Prerecorded inputs have the first observation's distribution and are sampled independently. -/
noncomputable def matchedJointLaw (prior : BinaryLaw) (channel : Bool → BinaryLaw) : BinaryPairLaw :=
  prerecordedJointLaw prior prior channel

/-- Both arms have the same first marginal and the same full second marginal. -/
theorem matched_marginals (prior : BinaryLaw) (channel : Bool → BinaryLaw) :
    (∀ first, (∑ next : Bool, (selfJointLaw prior channel).mass (first, next)) = prior.mass first ∧
      (∑ next : Bool, (matchedJointLaw prior channel).mass (first, next)) = prior.mass first) ∧
    (∀ next, (∑ first : Bool, (selfJointLaw prior channel).mass (first, next)) =
        (mixture prior channel).mass next ∧
      (∑ first : Bool, (matchedJointLaw prior channel).mass (first, next)) =
        (mixture prior channel).mass next) := by
  constructor
  · intro first
    simp only [selfJointLaw, matchedJointLaw, prerecordedJointLaw, independentBinaryPair,
      ← Finset.mul_sum, Distribution.normalized, mul_one, and_self]
  · intro next
    refine ⟨rfl, ?_⟩
    simp only [matchedJointLaw, prerecordedJointLaw, independentBinaryPair, ← Finset.sum_mul,
      prior.normalized, one_mul]

/-- The difference on the prespecified event `Y₁ = Y₂ = true` is the variance of `Y₁`
    times the second channel's true-outcome rate difference. -/
theorem matched_both_true_sub (prior : BinaryLaw) (channel : Bool → BinaryLaw) :
    (selfJointLaw prior channel).mass (true, true) - (matchedJointLaw prior channel).mass (true, true) =
      prior.mass true * (1 - prior.mass true) * ((channel true).mass true - (channel false).mass true) := by
  change prior.mass true * (channel true).mass true -
      prior.mass true * (mixture prior channel).mass true = _
  rw [binary_return_true_mass]
  ring

/-- The entire pair laws agree exactly for a deterministic first observation or a flat channel. -/
theorem matched_joint_eq_iff (prior : BinaryLaw) (channel : Bool → BinaryLaw) :
    selfJointLaw prior channel = matchedJointLaw prior channel ↔
      prior.mass true = 0 ∨ prior.mass true = 1 ∨ (channel true).mass true = (channel false).mass true := by
  constructor
  · intro same
    have zero := matched_both_true_sub prior channel
    rw [same, sub_self, eq_comm, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at zero
    rcases zero with (none | all) | flat
    · exact Or.inl none
    · exact Or.inr (Or.inl all.symm)
    · exact Or.inr (Or.inr flat)
  · intro collapsed
    apply distribution_eq_of_mass
    funext pair
    obtain ⟨first, next⟩ := pair
    simp only [selfJointLaw, matchedJointLaw, prerecordedJointLaw, independentBinaryPair, mixture,
      Fintype.sum_bool, binary_law_false_mass prior]
    rcases collapsed with none | all | flat
    · cases first <;> simp [none]
    · have none : prior.mass false = 0 := by rw [binary_law_false_mass, all, sub_self]
      cases first <;> simp [all, none]
    · have sameChannel := (binary_law_eq_iff_true_mass _ _).mpr flat
      cases first <;> rw [sameChannel] <;> ring

/-- The passive common-cause model reads the latent bit itself first, then applies the channel to
    the same latent bit. The recorded observation is never supplied to the second channel. -/
noncomputable def commonCauseJointLaw (latent : BinaryLaw) (channel : Bool → BinaryLaw) : BinaryPairLaw :=
  mixture latent fun cause => independentBinaryPair (pointDistribution cause) (channel cause)

private theorem point_selects (weights : BinaryLaw) (value : Bool) (quantity : Bool → ℝ) :
    (∑ bit : Bool, weights.mass bit * (pointDistribution bit).mass value * quantity bit) =
      weights.mass value * quantity value := by
  rw [Finset.sum_eq_single_of_mem value (Finset.mem_univ _)]
  · rw [point_distribution_mass_self, mul_one]
  · intro other _ different
    rw [point_distribution_mass_of_ne _ _ (Ne.symm different), mul_zero, zero_mul]

/-- Hiding the latent bit makes the passive joint law identical to self-feedback. -/
theorem common_cause_joint_eq_self (prior : BinaryLaw) (channel : Bool → BinaryLaw) :
    commonCauseJointLaw prior channel = selfJointLaw prior channel := by
  apply distribution_eq_of_mass
  funext pair
  simp only [commonCauseJointLaw, mixture, independentBinaryPair, selfJointLaw, ← mul_assoc]
  exact point_selects prior pair.1 (fun cause => (channel cause).mass pair.2)

/-- Overwriting the visible bit leaves the root cause and its downstream response law intact. -/
noncomputable def overwrittenCommonCauseLaw (latent : BinaryLaw) (channel : Bool → BinaryLaw)
    (forced : Bool) : BinaryPairLaw := independentBinaryPair (pointDistribution forced) (mixture latent channel)

/-- Forcing the delivered bit in the self-feedback arm sets the input of the second channel. -/
noncomputable def forcedFeedbackLaw (channel : Bool → BinaryLaw) (forced : Bool) : BinaryPairLaw :=
  selfJointLaw (pointDistribution forced) channel

/-- A genuine setting of the delivered bit separates the mechanisms when the channel is responsive.
    The cell `(forced, true)` is the second true marginal because the visible first bit is fixed. -/
theorem forced_feedback_vs_common_cause (prior : BinaryLaw) (channel : Bool → BinaryLaw) :
    (forcedFeedbackLaw channel true).mass (true, true) -
        (forcedFeedbackLaw channel false).mass (false, true) =
      (channel true).mass true - (channel false).mass true ∧
    (overwrittenCommonCauseLaw prior channel true).mass (true, true) -
        (overwrittenCommonCauseLaw prior channel false).mass (false, true) = 0 := by
  simp [forcedFeedbackLaw, overwrittenCommonCauseLaw, selfJointLaw, independentBinaryPair]

/-- Overwriting only the routed input preserves the first record's law. -/
theorem routed_input_overwrite_joint (prior : BinaryLaw) (channel : Bool → BinaryLaw)
    (forced first next : Bool) :
    (prerecordedJointLaw prior (pointDistribution forced) channel).mass (first, next) =
      prior.mass first * (channel forced).mass next := by
  cases forced <;> simp [prerecordedJointLaw, independentBinaryPair, mixture,
    Fintype.sum_bool, point_distribution_mass_of_ne]

/-- A local state stores the first reading and the actual bit selected by the command plan. -/
noncomputable def sameLayerJointLaw (prior : BinaryLaw) (plan channel : Bool → BinaryLaw) : BinaryPairLaw :=
  mixture (selfJointLaw prior plan) fun state => independentBinaryPair (pointDistribution state.1) (channel state.2)

/-- Within the binary interface, every plan mapping the visible first bit to a command law
    gives the same observations when the command is implemented as a same-layer state coordinate. -/
theorem same_layer_joint_eq_controlled (prior : BinaryLaw) (plan channel : Bool → BinaryLaw) :
    sameLayerJointLaw prior plan channel = selfJointLaw prior (fun first => mixture (plan first) channel) := by
  apply distribution_eq_of_mass
  funext pair
  simp only [sameLayerJointLaw, mixture, Fintype.sum_prod_type, selfJointLaw, independentBinaryPair]
  calc
    _ = ∑ first : Bool, prior.mass first * (pointDistribution first).mass pair.1 *
        (∑ command : Bool, (plan first).mass command * (channel command).mass pair.2) := by
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro command _
      ring
    _ = _ := point_selects prior pair.1 _

section Trajectory

open MeasureTheory

/-- Embed the normalized joint law in the measure interface used by path prefixes. -/
noncomputable def roundPMF (rounds : BinaryPairLaw) : PMF (Bool × Bool) :=
  PMF.ofFinset (fun outcomes => ENNReal.ofReal (rounds.mass outcomes)) Finset.univ
    (by rw [← ENNReal.ofReal_sum_of_nonneg rounds.nonnegative, rounds.normalized, ENNReal.ofReal_one])
    (fun _ absent => (absent (Finset.mem_univ _)).elim)

/-- Start at the fixed pretrial reading, then retain the last reading after the end of the trial. -/
def fixedStartPath (start : Bool) (outcomes : Bool × Bool) : ℕ → Bool
  | 0 => start
  | 1 => outcomes.1
  | _ => outcomes.2

private theorem measurable_fixed_start_path (start : Bool) : Measurable (fixedStartPath start) :=
  measurable_of_countable _

noncomputable def fixedStartTrajectoryLaw (start : Bool) (rounds : BinaryPairLaw) : Measure (ℕ → Bool) :=
  (roundPMF rounds).toMeasure.map (fixedStartPath start)

instance fixedStartTrajectoryLaw_probability (start : Bool) (rounds : BinaryPairLaw) :
    IsProbabilityMeasure (fixedStartTrajectoryLaw start rounds) :=
  isProbabilityMeasure_map (measurable_fixed_start_path start).aemeasurable

/-- Read times one and two jointly from the complete prefix through time two. -/
noncomputable def roundReadouts (history : PathPrefix Bool 2) : Bool × Bool :=
  (history ⟨1, Finset.mem_Iic.mpr (by decide)⟩, history ⟨2, Finset.mem_Iic.mpr le_rfl⟩)

/-- The complete prefix through time two recovers the two-round law when read at both rounds. -/
theorem fixed_start_prefix_rounds (start : Bool) (rounds : BinaryPairLaw) :
    (pathPrefixLaw (fixedStartTrajectoryLaw start rounds) 2).map roundReadouts = (roundPMF rounds).toMeasure := by
  have measured : Measurable roundReadouts :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  rw [pathPrefixLaw, fixedStartTrajectoryLaw,
    Measure.map_map (Finset.measurable_restrict _) (measurable_fixed_start_path start),
    Measure.map_map measured ((Finset.measurable_restrict _).comp (measurable_fixed_start_path start))]
  change (roundPMF rounds).toMeasure.map id = _
  rw [Measure.map_id]

theorem fixed_start_prefix_event (start : Bool) (rounds : BinaryPairLaw) (outcomes : Bool × Bool) :
    ((pathPrefixLaw (fixedStartTrajectoryLaw start rounds) 2).map roundReadouts) {outcomes} =
      ENNReal.ofReal (rounds.mass outcomes) := by
  rw [fixed_start_prefix_rounds, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- At time zero the complete trajectory reads the specified initial bit with probability one. -/
theorem fixed_start_trajectory_zero (start : Bool) (rounds : BinaryPairLaw) :
    (fixedStartTrajectoryLaw start rounds).map (fun path => path 0) = Measure.dirac start := by
  rw [fixedStartTrajectoryLaw,
    Measure.map_map (measurable_pi_apply 0) (measurable_fixed_start_path start)]
  change (roundPMF rounds).toMeasure.map (fun _ => start) = _
  rw [Measure.map_const, measure_univ, one_smul]

end Trajectory

end VerifiedIdent.Causality.MatchedFeedback
