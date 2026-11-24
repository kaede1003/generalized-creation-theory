import GCT.Causality.ProbabilisticFeedback

namespace GCT.Branching

open GCT.Entropy
open GCT.Causality (pointDistribution point_distribution_mass_self point_distribution_mass_of_ne)
open scoped BigOperators

variable {State : Type u} {Action : Type v} {Readout : Type w} {Flux : Type x}
variable [Fintype State] [DecidableEq Readout] [DecidableEq Flux]

def SameNextReadoutFluxProbabilities (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (flux : Action → State → State → Flux) : Prop :=
  ∀ action first second, observe first = observe second → ∀ label : Readout × Flux,
    readingProbability (transition action first) (fun finish => (observe finish, flux action first finish)) label =
      readingProbability (transition action second) (fun finish => (observe finish, flux action second finish)) label

private theorem weighted_by_reading {Label : Type x} [DecidableEq Label]
    (weights : Distribution (Finset.univ : Finset State)) (labelOf : State → Label)
    (payoff : Label → ℝ) (labels : Finset Label) (covers : ∀ finish, labelOf finish ∈ labels) :
    (∑ finish, weights.mass finish * payoff (labelOf finish)) =
      ∑ label ∈ labels, readingProbability weights labelOf label * payoff label := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := labelOf) (t := labels) (fun finish _ => covers finish)]
  apply Finset.sum_congr rfl
  intro label _
  rw [readingProbability, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro finish included
  rw [(Finset.mem_filter.mp included).2]

variable [Fintype Action] [AddZeroClass Flux]

/-- The payoff reads only the stopped observation and the accumulated flux. -/
noncomputable def expectedAtObservedFluxStop
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (flux : Action → State → State → Flux)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (payoff : Readout × Flux → ℝ) :
    Nat → List (Action × (Readout × Flux)) → State → Flux → ℝ
  | 0, _, start, carried => payoff (observe start, carried)
  | cap + 1, history, start, carried =>
    if stop history (observe start) then payoff (observe start, carried)
    else
      ∑ action, (policy history (observe start)).mass action *
        (∑ finish, (transition action start).mass finish *
          expectedAtObservedFluxStop transition observe flux policy stop payoff cap
            (history ++ [(action, (observe finish, flux action start finish))])
            finish (carried + flux action start finish))

private theorem weighted_bounds {Choice : Type*} {choices : Finset Choice}
    (weights : Distribution choices) (value : Choice → ℝ) (lower upper : ℝ)
    (inBounds : ∀ choice, lower ≤ value choice ∧ value choice ≤ upper) :
    lower ≤ ∑ choice ∈ choices, weights.mass choice * value choice ∧
      (∑ choice ∈ choices, weights.mass choice * value choice) ≤ upper := by
  have constant (bound : ℝ) : (∑ choice ∈ choices, weights.mass choice * bound) = bound := by
    rw [← Finset.sum_mul, weights.normalized, one_mul]
  constructor
  · rw [← constant lower]
    exact Finset.sum_le_sum fun choice listed =>
      mul_le_mul_of_nonneg_left (inBounds choice).1 (weights.nonnegative choice listed)
  · rw [← constant upper]
    exact Finset.sum_le_sum fun choice listed =>
      mul_le_mul_of_nonneg_left (inBounds choice).2 (weights.nonnegative choice listed)

omit [DecidableEq Readout] [DecidableEq Flux] in
theorem expected_at_observed_flux_stop_bounds
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (flux : Action → State → State → Flux)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (payoff : Readout × Flux → ℝ)
    (lower upper : ℝ) (bounds : ∀ outcome, lower ≤ payoff outcome ∧ payoff outcome ≤ upper)
    (cap : Nat) (history : List (Action × (Readout × Flux))) (start : State) (carried : Flux) :
    lower ≤ expectedAtObservedFluxStop transition observe flux policy stop payoff cap history start carried ∧
      expectedAtObservedFluxStop transition observe flux policy stop payoff cap history start carried ≤ upper := by
  induction cap generalizing history start carried with
  | zero => exact bounds _
  | succ cap ih =>
    by_cases stopped : stop history (observe start) = true
    · simpa only [expectedAtObservedFluxStop, stopped, if_true] using bounds (observe start, carried)
    · simp only [expectedAtObservedFluxStop, stopped, if_false]
      exact weighted_bounds (policy history (observe start)) _ lower upper fun action =>
        weighted_bounds (transition action start) _ lower upper fun finish => ih _ finish _

theorem expected_at_observed_flux_stop_eq_of_same_next
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (flux : Action → State → State → Flux)
    (stable : SameNextReadoutFluxProbabilities transition observe flux)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (payoff : Readout × Flux → ℝ)
    (cap : Nat) (history : List (Action × (Readout × Flux))) (first second : State)
    (same : observe first = observe second) (carried : Flux) :
    expectedAtObservedFluxStop transition observe flux policy stop payoff cap history first carried =
      expectedAtObservedFluxStop transition observe flux policy stop payoff cap history second carried := by
  induction cap generalizing history first second carried with
  | zero => simp only [expectedAtObservedFluxStop, same]
  | succ cap ih =>
    by_cases stopped : stop history (observe first) = true
    · simp only [expectedAtObservedFluxStop, ← same, stopped, if_true]
    · simp only [expectedAtObservedFluxStop, ← same, stopped, if_false]
      apply Finset.sum_congr rfl
      intro action _
      congr 1
      let labelOf (start finish : State) : Readout × Flux := (observe finish, flux action start finish)
      let labels := Finset.univ.image (labelOf first) ∪ Finset.univ.image (labelOf second)
      classical
      let continuation (label : Readout × Flux) : ℝ :=
        if realized : ∃ representative, observe representative = label.1 then
          expectedAtObservedFluxStop transition observe flux policy stop payoff cap
            (history ++ [(action, label)]) (Classical.choose realized) (carried + label.2)
        else 0
      have factor (start : State) (covered : ∀ finish, labelOf start finish ∈ labels) :
          (∑ finish, (transition action start).mass finish *
            expectedAtObservedFluxStop transition observe flux policy stop payoff cap
              (history ++ [(action, labelOf start finish)]) finish (carried + flux action start finish)) =
            ∑ label ∈ labels, readingProbability (transition action start) (labelOf start) label * continuation label := by
        rw [← weighted_by_reading (transition action start) (labelOf start) continuation labels covered]
        apply Finset.sum_congr rfl
        intro finish _
        have realized : ∃ representative, observe representative = (labelOf start finish).1 := ⟨finish, rfl⟩
        simp only [continuation, dif_pos realized]
        rw [ih _ _ _ (Classical.choose_spec realized).symm]
      have coveredFirst (finish : State) : labelOf first finish ∈ labels :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ finish))
      have coveredSecond (finish : State) : labelOf second finish ∈ labels :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ finish))
      rw [factor first coveredFirst, factor second coveredSecond]
      exact Finset.sum_congr rfl (fun label _ => by rw [stable action first second same label])

noncomputable def stoppedReadoutFluxProbability
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (flux : Action → State → State → Flux)
    (policy : List (Action × (Readout × Flux)) → Readout → Distribution (Finset.univ : Finset Action))
    (stop : List (Action × (Readout × Flux)) → Readout → Bool) (cap : Nat)
    (history : List (Action × (Readout × Flux))) (start : State) (carried : Flux) (target : Readout × Flux) : ℝ :=
  expectedAtObservedFluxStop transition observe flux policy stop
    (fun outcome => if outcome = target then 1 else 0) cap history start carried

theorem stopped_readout_flux_probability_one_action
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (flux : Action → State → State → Flux)
    (start : State) (action : Action) (target : Readout × Flux) :
    stoppedReadoutFluxProbability transition observe flux (fun _ _ => pointDistribution action)
      (fun _ _ => false) 1 [] start 0 target =
    readingProbability (transition action start) (fun finish => (observe finish, flux action start finish)) target := by
  simp only [stoppedReadoutFluxProbability, expectedAtObservedFluxStop, Bool.false_eq_true, if_false, zero_add]
  rw [Finset.sum_eq_single_of_mem action (Finset.mem_univ action)]
  · simp only [point_distribution_mass_self, one_mul, readingProbability, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  · intro other _ different
    simp only [point_distribution_mass_of_ne action other different, zero_mul]

theorem same_next_readout_flux_iff_stopped_probabilities
    (transition : Action → State → Distribution (Finset.univ : Finset State))
    (observe : State → Readout) (flux : Action → State → State → Flux) :
    SameNextReadoutFluxProbabilities transition observe flux ↔
      ∀ policy stop cap history first second, observe first = observe second → ∀ target,
        stoppedReadoutFluxProbability transition observe flux policy stop cap history first 0 target =
          stoppedReadoutFluxProbability transition observe flux policy stop cap history second 0 target := by
  constructor
  · intro stable policy stop cap history first second same target
    exact expected_at_observed_flux_stop_eq_of_same_next transition observe flux stable policy stop
      (fun outcome => if outcome = target then 1 else 0) cap history first second same 0
  · intro agrees action first second same target
    simpa only [stopped_readout_flux_probability_one_action] using
      agrees (fun _ _ => pointDistribution action) (fun _ _ => false) 1 [] first second same target

end GCT.Branching
