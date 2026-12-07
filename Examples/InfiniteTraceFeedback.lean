import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedIdent.Examples.InfiniteTraceFeedback

open MeasureTheory ProbabilityTheory Set

def alarmPath (waitingTime step : ℕ) : Bool := decide (waitingTime < step)

def alarmAt (step : ℕ) : Set (ℕ → Bool) := {path | path step = true}

def everAlarm : Set (ℕ → Bool) := ⋃ step, alarmAt step

noncomputable def feedbackLaw {rate : ℝ} (positive : 0 < rate) (atMostOne : rate ≤ 1) :
    Measure (ℕ → Bool) := (geometricMeasure positive atMostOne).map alarmPath

noncomputable def quietLaw : Measure (ℕ → Bool) := Measure.dirac (fun _ => false)

private theorem measurable_alarm_path : Measurable alarmPath :=
  measurable_pi_lambda _ (fun _ => measurable_of_countable _)

private theorem measurable_alarm_at (step : ℕ) : MeasurableSet (alarmAt step) := by
  have evaluate : Measurable (fun path : ℕ → Bool => path step) := measurable_pi_apply step
  exact evaluate (measurableSet_singleton true)

private theorem geometric_before {rate : ℝ} (positive : 0 < rate) (atMostOne : rate ≤ 1)
    (step : ℕ) : geometricMeasure positive atMostOne (Iio step) =
      ENNReal.ofReal (1 - (1 - rate) ^ step) := by
  induction step with
  | zero => simp [Nat.not_lt_zero]
  | succ step previous =>
    have split : Iio (step + 1) = Iio step ∪ {step} := by
      ext waitingTime
      simp only [mem_Iio, mem_union, mem_singleton_iff]
      omega
    have disjoint : Disjoint (Iio step) {step} := by simp
    have atom : geometricMeasure positive atMostOne {step} =
        ENNReal.ofReal ((1 - rate) ^ step * rate) := by
      exact (geometricPMF positive atMostOne).toMeasure_apply_singleton _ (measurableSet_singleton _)
    have nonnegative : 0 ≤ 1 - rate := sub_nonneg.mpr atMostOne
    have survival_at_most_one : (1 - rate) ^ step ≤ 1 :=
      pow_le_one₀ nonnegative (by linarith)
    rw [split, measure_union disjoint (measurableSet_singleton _), previous, atom,
      ← ENNReal.ofReal_add (sub_nonneg.mpr survival_at_most_one)
        (mul_nonneg (pow_nonneg nonnegative _) positive.le)]
    congr 1
    rw [pow_succ]
    ring

/-- The absorbing alarm is true at step n exactly when it has fired by that step. -/
theorem feedback_alarm_at {rate : ℝ} (positive : 0 < rate) (atMostOne : rate ≤ 1)
    (step : ℕ) : feedbackLaw positive atMostOne (alarmAt step) =
      ENNReal.ofReal (1 - (1 - rate) ^ step) := by
  have before : alarmPath ⁻¹' alarmAt step = Iio step := by
    ext waitingTime
    simp [alarmPath, alarmAt]
  rw [feedbackLaw, Measure.map_apply measurable_alarm_path (measurable_alarm_at step), before]
  exact geometric_before positive atMostOne step

/-- Every positive feedback rate separates the two models on the complete trajectory. -/
theorem feedback_ever_alarm {rate : ℝ} (positive : 0 < rate) (atMostOne : rate ≤ 1) :
    quietLaw everAlarm = 0 ∧ feedbackLaw positive atMostOne everAlarm = 1 := by
  have measurable : MeasurableSet everAlarm := MeasurableSet.iUnion measurable_alarm_at
  constructor
  · rw [quietLaw, Measure.dirac_apply' _ measurable]
    simp [everAlarm, alarmAt]
  · have preimage : alarmPath ⁻¹' everAlarm = univ := by
      ext waitingTime
      simp only [mem_preimage, mem_univ, iff_true, everAlarm, mem_iUnion]
      exact ⟨waitingTime + 1, by simp [alarmAt, alarmPath]⟩
    rw [feedbackLaw, Measure.map_apply measurable_alarm_path measurable, preimage]
    exact (isProbabilityMeasureGeometric positive atMostOne).measure_univ

end VerifiedIdent.Examples.InfiniteTraceFeedback
