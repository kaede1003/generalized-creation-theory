import VerifiedIdent.Causality.TwoStageFeedbackSharpness
import VerifiedIdent.Entropy.IndependentSamples

namespace VerifiedIdent.Examples.TwoStageFeedback

open VerifiedIdent.Causality.TwoStageFeedback VerifiedIdent.Entropy

/-- Both endpoints are possible with the same four arm rates and both stage gaps equal to `1/2`. -/
theorem half_gap_endpoints (r : ℝ) (endpoint : r = 0 ∨ r = 1 / 2) :
    ∃ law : Law TrialBits, ∃ first second : TrialBits → Bool → Bool,
      ResponseMonotone first ∧ ResponseMonotone second ∧
      armRate law first false = 1 / 8 ∧ armRate law first true = 5 / 8 ∧
      armRate law second false = 1 / 8 ∧ armRate law second true = 5 / 8 ∧
      riskGap law (composeStages first second) = r := by
  rcases endpoint with rfl | rfl <;>
    apply exists_exact_arm_rates <;> norm_num [max_def, min_def]

/-- Both endpoints are possible with the same four arm rates and both stage gaps equal to `3/4`. -/
theorem three_quarter_gap_endpoints (r : ℝ) (endpoint : r = 1 / 2 ∨ r = 3 / 4) :
    ∃ law : Law TrialBits, ∃ first second : TrialBits → Bool → Bool,
      ResponseMonotone first ∧ ResponseMonotone second ∧
      armRate law first false = 1 / 8 ∧ armRate law first true = 7 / 8 ∧
      armRate law second false = 1 / 8 ∧ armRate law second true = 7 / 8 ∧
      riskGap law (composeStages first second) = r := by
  rcases endpoint with rfl | rfl <;>
    apply exists_exact_arm_rates <;> norm_num [max_def, min_def]

/-- `none` represents identity, and `some bit` represents the constant response `bit`. -/
noncomputable def threeQuarterResponseLaw : Law (Option Bool) where
  mass
    | none => 3 / 4
    | some _ => 1 / 8
  nonnegative responseType _ := by cases responseType <;> norm_num
  normalized := by norm_num [Fintype.sum_option, Fintype.sum_bool]

/-- Each leg reads its own independent response type under the control law. -/
def coordinateResponse (leg : Fin 2) (trial : Fin 2 → Option Bool) (input : Bool) : Bool :=
  (trial leg).getD input

private theorem coordinateResponse_monotone (leg : Fin 2) :
    ResponseMonotone (coordinateResponse leg) := by
  intro trial
  cases h : trial leg <;> simp [coordinateResponse, h]

private theorem coordinate_armRate (leg : Fin 2) (input : Bool) :
    armRate (independentSamples threeQuarterResponseLaw 2) (coordinateResponse leg) input =
      if input then 7 / 8 else 1 / 8 := by
  unfold armRate coordinateResponse
  rw [expectation_independent_sample_coordinate threeQuarterResponseLaw 2
    (fun responseType => bitValue (responseType.getD input)) leg]
  cases input <;>
    norm_num [expectation, threeQuarterResponseLaw, Fintype.sum_option, Fintype.sum_bool, bitValue]

/-- Independent leg types give a composed gap of `9/16` at the same four arm rates. -/
theorem independent_three_quarter_gap :
    let law := independentSamples threeQuarterResponseLaw 2
    let first := coordinateResponse 0
    let second := coordinateResponse 1
    ResponseMonotone first ∧ ResponseMonotone second ∧
      armRate law first false = 1 / 8 ∧ armRate law first true = 7 / 8 ∧
      armRate law second false = 1 / 8 ∧ armRate law second true = 7 / 8 ∧
      riskGap law (composeStages first second) = 9 / 16 := by
  dsimp only
  refine ⟨coordinateResponse_monotone 0, coordinateResponse_monotone 1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using coordinate_armRate 0 false
  · simpa using coordinate_armRate 0 true
  · simpa using coordinate_armRate 1 false
  · simpa using coordinate_armRate 1 true
  · rw [compose_gap_eq_expectation]
    let score (responseType : Option Bool) :=
      bitValue (responseType.getD true) - bitValue (responseType.getD false)
    change expectation (independentSamples threeQuarterResponseLaw 2)
      (fun trial => score (trial 0) * score (trial 1)) = 9 / 16
    rw [expectation_independent_sample_distinct_coordinates_mul
      threeQuarterResponseLaw 2 score score 0 1 (by decide)]
    norm_num [score, expectation, threeQuarterResponseLaw, Fintype.sum_option, Fintype.sum_bool,
      bitValue]

/-- A fair type selects identity or negation simultaneously for both legs. -/
noncomputable def fairTypeLaw : Law Bool where
  mass _ := 1 / 2
  nonnegative _ _ := by norm_num
  normalized := by norm_num [Fintype.sum_bool]

def sharedResponse (negated input : Bool) : Bool := if negated then !input else input

/-- The shared mixture has two zero stage gaps, although its composite always copies the input. -/
theorem shared_nonmonotone_gaps :
    ¬ ResponseMonotone sharedResponse ∧
      riskGap fairTypeLaw sharedResponse = 0 ∧
      riskGap fairTypeLaw (composeStages sharedResponse sharedResponse) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro monotone
    have impossible := monotone true (by decide)
    simp [sharedResponse] at impossible
  all_goals
    norm_num [riskGap, armRate, expectation, Fintype.sum_bool, fairTypeLaw,
      sharedResponse, composeStages, bitValue]

/-- Both legs are constant false, while an endpoint with direct input access has unit gap. -/
theorem direct_bypass_gaps {Trial : Type u} [Fintype Trial] (law : Law Trial) :
    ResponseMonotone (fun (_ : Trial) _ => false) ∧
      riskGap law (fun _ _ => false) = 0 ∧
      riskGap law (composeStages (fun _ _ => false) (fun _ _ => false)) = 0 ∧
      riskGap law (fun _ input => input) = 1 := by
  simp [ResponseMonotone, riskGap, armRate, expectation, bitValue, composeStages, law.normalized]

/-- A same-layer state stores the trial type and one hidden Boolean coordinate. -/
def sameLayerSet {Trial : Type u} (state : Trial × Bool) (bit : Bool) : Trial × Bool :=
  (state.1, bit)

def sameLayerUpdate {Trial : Type u} (first : Trial → Bool → Bool) (state : Trial × Bool)
    (input : Bool) : Trial × Bool :=
  sameLayerSet state (first state.1 input)

def sameLayerReadout {Trial : Type u} (second : Trial → Bool → Bool) (state : Trial × Bool) : Bool :=
  second state.1 state.2

/-- Updating or setting a coordinate of the same state reproduces every arm and the composed gap. -/
theorem same_layer_realization_matches {Trial : Type u} [Fintype Trial] (law : Law Trial)
    (first second : Trial → Bool → Bool) (initial : Bool) :
    (∀ input, armRate law (fun trial command => (sameLayerUpdate first (trial, initial) command).2)
        input = armRate law first input) ∧
      (∀ input, armRate law (fun trial command => sameLayerReadout second
        (sameLayerSet (trial, initial) command)) input = armRate law second input) ∧
      (∀ input, armRate law (fun trial command => sameLayerReadout second
        (sameLayerUpdate first (trial, initial) command)) input =
        armRate law (composeStages first second) input) ∧
      riskGap law (fun trial command => sameLayerReadout second
        (sameLayerUpdate first (trial, initial) command)) =
        riskGap law (composeStages first second) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

end VerifiedIdent.Examples.TwoStageFeedback
