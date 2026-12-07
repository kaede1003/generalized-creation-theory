import VerifiedIdent.Branching.ObservationBayesRisk

namespace VerifiedIdent.Branching

open VerifiedIdent.Causality (pointDistribution)
open VerifiedIdent.Entropy

variable {Outcome : Type u} {Reading : Type v} {outcomes : Finset Outcome}

/-- Two records with the same readout cannot strictly favor opposite candidates. -/
def NoOppositeLikelihoodInFiber (first second : Distribution outcomes) (observe : Outcome → Reading) : Prop :=
  ∀ left ∈ outcomes, ∀ right ∈ outcomes, observe left = observe right →
    first.mass left < second.mass left → ¬ second.mass right < first.mass right

variable [DecidableEq Reading]

theorem average_decision_error_pushforward (first second : Distribution outcomes)
    (observe : Outcome → Reading) (readings : Finset Reading)
    (covers : ∀ outcome ∈ outcomes, observe outcome ∈ readings)
    (decision : Reading → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError (pushforwardDistribution first observe readings covers)
      (pushforwardDistribution second observe readings covers) decision =
      averageDecisionError first second (decision ∘ observe) := by
  exact congrArg (fun cost : ℝ => cost / 2) (congrArg₂ (· + ·)
    (sum_weighted_by_reading first observe (fun reading => (decision reading).mass true) readings covers).symm
    (sum_weighted_by_reading second observe (fun reading => (decision reading).mass false) readings covers).symm)

theorem optimal_likelihood_decision_error_le_pushforward (first second : Distribution outcomes)
    (observe : Outcome → Reading) (readings : Finset Reading)
    (covers : ∀ outcome ∈ outcomes, observe outcome ∈ readings) :
    let coarseFirst := pushforwardDistribution first observe readings covers
    let coarseSecond := pushforwardDistribution second observe readings covers
    averageDecisionError first second (likelihoodDecision first second) ≤
      averageDecisionError coarseFirst coarseSecond (likelihoodDecision coarseFirst coarseSecond) := by
  let coarseFirst := pushforwardDistribution first observe readings covers
  let coarseSecond := pushforwardDistribution second observe readings covers
  let decision := likelihoodDecision coarseFirst coarseSecond
  have bound := average_decision_error_ge_total_variation first second (decision ∘ observe)
  rw [← average_decision_error_pushforward first second observe readings covers decision,
    ← optimal_likelihood_decision_error_eq first second] at bound
  exact bound

/-- Coarsening preserves the optimal equal-prior risk exactly when no fiber merges opposite preferences. -/
theorem optimal_likelihood_decision_error_pushforward_eq_iff_no_opposite_likelihood
    (first second : Distribution outcomes) (observe : Outcome → Reading) (readings : Finset Reading)
    (covers : ∀ outcome ∈ outcomes, observe outcome ∈ readings) :
    let coarseFirst := pushforwardDistribution first observe readings covers
    let coarseSecond := pushforwardDistribution second observe readings covers
    averageDecisionError coarseFirst coarseSecond (likelihoodDecision coarseFirst coarseSecond) =
      averageDecisionError first second (likelihoodDecision first second) ↔
      NoOppositeLikelihoodInFiber first second observe := by
  let coarseFirst := pushforwardDistribution first observe readings covers
  let coarseSecond := pushforwardDistribution second observe readings covers
  let coarseLikelihood := likelihoodDecision coarseFirst coarseSecond
  change averageDecisionError coarseFirst coarseSecond coarseLikelihood = _ ↔ _
  constructor
  · intro sameRisk
    have fineOptimal : averageDecisionError first second (coarseLikelihood ∘ observe) =
        (1 - totalVariation first second) / 2 := by
      rw [← average_decision_error_pushforward first second observe readings covers coarseLikelihood,
        sameRisk, optimal_likelihood_decision_error_eq]
    have respects := (average_decision_error_eq_optimal_iff first second _).mp fineOptimal
    intro left leftIncluded right rightIncluded same favorsSecond favorsFirst
    have falseZero : (coarseLikelihood (observe left)).mass false = 0 :=
      (respects left leftIncluded).1 favorsSecond
    have trueZero : (coarseLikelihood (observe right)).mass true = 0 :=
      (respects right rightIncluded).2 favorsFirst
    rw [← same] at trueZero
    have normalized := (coarseLikelihood (observe left)).normalized
    rw [Fintype.sum_bool, trueZero, falseZero, zero_add] at normalized
    norm_num at normalized
  · intro noOpposite
    classical
    let favorsSecond (reading : Reading) : Prop := ∃ outcome ∈ outcomes,
      observe outcome = reading ∧ first.mass outcome < second.mass outcome
    let decision (reading : Reading) := pointDistribution (if favorsSecond reading then true else false)
    have optimal : averageDecisionError first second (decision ∘ observe) = (1 - totalVariation first second) / 2 := by
      apply (average_decision_error_eq_optimal_iff first second _).mpr
      intro outcome included
      constructor
      · intro strict
        have selectsSecond : favorsSecond (observe outcome) := ⟨outcome, included, rfl, strict⟩
        simp [Function.comp_apply, decision, selectsSecond]
      · intro strict
        have selectsFirst : ¬ favorsSecond (observe outcome) := by
          rintro ⟨other, otherIncluded, same, prefersSecond⟩
          exact noOpposite other otherIncluded outcome included same prefersSecond strict
        simp [Function.comp_apply, decision, selectsFirst]
    have bestCoarse : averageDecisionError coarseFirst coarseSecond coarseLikelihood ≤
        averageDecisionError coarseFirst coarseSecond decision := by
      change averageDecisionError coarseFirst coarseSecond (likelihoodDecision coarseFirst coarseSecond) ≤ _
      rw [optimal_likelihood_decision_error_eq]
      exact average_decision_error_ge_total_variation coarseFirst coarseSecond decision
    rw [average_decision_error_pushforward first second observe readings covers decision, optimal,
      ← optimal_likelihood_decision_error_eq first second] at bestCoarse
    exact le_antisymm bestCoarse (optimal_likelihood_decision_error_le_pushforward first second observe readings covers)

theorem total_variation_pushforward_le (first second : Distribution outcomes)
    (observe : Outcome → Reading) (readings : Finset Reading)
    (covers : ∀ outcome ∈ outcomes, observe outcome ∈ readings) :
    totalVariation (pushforwardDistribution first observe readings covers)
      (pushforwardDistribution second observe readings covers) ≤ totalVariation first second := by
  have risk := optimal_likelihood_decision_error_le_pushforward first second observe readings covers
  dsimp only at risk
  simp only [optimal_likelihood_decision_error_eq] at risk
  linarith only [risk]

theorem total_variation_pushforward_eq_iff_no_opposite_likelihood
    (first second : Distribution outcomes) (observe : Outcome → Reading) (readings : Finset Reading)
    (covers : ∀ outcome ∈ outcomes, observe outcome ∈ readings) :
    totalVariation (pushforwardDistribution first observe readings covers)
      (pushforwardDistribution second observe readings covers) = totalVariation first second ↔
      NoOppositeLikelihoodInFiber first second observe := by
  have criterion :=
    optimal_likelihood_decision_error_pushforward_eq_iff_no_opposite_likelihood first second observe readings covers
  dsimp only at criterion
  simp only [optimal_likelihood_decision_error_eq] at criterion
  constructor
  · intro same
    exact criterion.mp (by rw [same])
  · intro noOpposite
    linarith only [criterion.mpr noOpposite]

end VerifiedIdent.Branching
