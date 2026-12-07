import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace VerifiedIdent.Causality.IntervalInputIdentification

variable {A : Type*} [Preorder A]

/-- The measured intervals are nonempty and lie in the unit interval. -/
def ValidInputIntervals (measured : Finset A) (lower upper : A → ℝ) : Prop :=
  ∀ i ∈ measured, 0 ≤ lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1

/-- A measured predecessor's lower endpoint does not exceed a measured successor's upper endpoint. -/
def OrderConsistentInputIntervals (measured : Finset A) (lower upper : A → ℝ) : Prop :=
  ∀ i ∈ measured, ∀ j ∈ measured, i ≤ j → lower i ≤ upper j

/-- A monotone probability table takes values in every measured interval at its input. -/
def CompatibleIntervalInputTable (measured : Finset A) (lower upper table : A → ℝ) : Prop :=
  Monotone table ∧ (∀ x, 0 ≤ table x ∧ table x ≤ 1) ∧
    ∀ i ∈ measured, lower i ≤ table i ∧ table i ≤ upper i

/-- The maximum of zero and the lower endpoints of the measured predecessors. -/
noncomputable def intervalInputLower (measured : Finset A) (lower : A → ℝ) (x : A) : ℝ := by
  classical
  let values := (measured.filter fun i => i ≤ x).image lower
  exact (insert 0 values).max' (values.insert_nonempty 0)

/-- The minimum of one and the upper endpoints of the measured successors. -/
noncomputable def intervalInputUpper (measured : Finset A) (upper : A → ℝ) (x : A) : ℝ := by
  classical
  let values := (measured.filter fun i => x ≤ i).image upper
  exact (insert 1 values).min' (values.insert_nonempty 1)

variable {measured : Finset A} {lower upper table : A → ℝ}

theorem intervalInputLower_le_iff {x : A} {r : ℝ} :
    intervalInputLower measured lower x ≤ r ↔
      0 ≤ r ∧ ∀ i ∈ measured, i ≤ x → lower i ≤ r := by
  classical
  simp only [intervalInputLower, Finset.max'_le_iff, Finset.forall_mem_insert,
    Finset.forall_mem_image, Finset.mem_filter, and_imp]

theorem le_intervalInputUpper_iff {x : A} {r : ℝ} :
    r ≤ intervalInputUpper measured upper x ↔
      r ≤ 1 ∧ ∀ i ∈ measured, x ≤ i → r ≤ upper i := by
  classical
  simp only [intervalInputUpper, Finset.le_min'_iff, Finset.forall_mem_insert,
    Finset.forall_mem_image, Finset.mem_filter, and_imp]

theorem intervalInputLower_monotone : Monotone (intervalInputLower measured lower) := by
  intro x y hxy
  obtain ⟨hZero, hPred⟩ := intervalInputLower_le_iff.mp
    (le_rfl : intervalInputLower measured lower y ≤ _)
  exact intervalInputLower_le_iff.mpr ⟨hZero, fun i hi hix => hPred i hi (hix.trans hxy)⟩

theorem intervalInputUpper_monotone : Monotone (intervalInputUpper measured upper) := by
  intro x y hxy
  obtain ⟨hOne, hSucc⟩ := le_intervalInputUpper_iff.mp
    (le_rfl : _ ≤ intervalInputUpper measured upper x)
  exact le_intervalInputUpper_iff.mpr ⟨hOne, fun i hi hyi => hSucc i hi (hxy.trans hyi)⟩

theorem intervalInputLower_compatible (hValid : ValidInputIntervals measured lower upper)
    (hOrder : OrderConsistentInputIntervals measured lower upper) :
    CompatibleIntervalInputTable measured lower upper (intervalInputLower measured lower) := by
  refine ⟨intervalInputLower_monotone, fun x => ⟨?_, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · exact (intervalInputLower_le_iff.mp le_rfl).1
  · exact intervalInputLower_le_iff.mpr ⟨zero_le_one, fun i hi _ =>
      (hValid i hi).2.1.trans (hValid i hi).2.2⟩
  · exact (intervalInputLower_le_iff.mp le_rfl).2 i hi le_rfl
  · exact intervalInputLower_le_iff.mpr ⟨(hValid i hi).1.trans (hValid i hi).2.1,
      fun j hj hji => hOrder j hj i hi hji⟩

theorem intervalInputUpper_compatible (hValid : ValidInputIntervals measured lower upper)
    (hOrder : OrderConsistentInputIntervals measured lower upper) :
    CompatibleIntervalInputTable measured lower upper (intervalInputUpper measured upper) := by
  refine ⟨intervalInputUpper_monotone, fun x => ⟨?_, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · exact le_intervalInputUpper_iff.mpr ⟨zero_le_one, fun i hi _ =>
      (hValid i hi).1.trans (hValid i hi).2.1⟩
  · exact (le_intervalInputUpper_iff.mp le_rfl).1
  · exact le_intervalInputUpper_iff.mpr ⟨(hValid i hi).2.1.trans (hValid i hi).2.2,
      fun j hj hij => hOrder i hi j hj hij⟩
  · exact (le_intervalInputUpper_iff.mp le_rfl).2 i hi le_rfl

/-- A compatible table exists for valid intervals exactly when all measured order constraints hold. -/
theorem compatibleIntervalInputTable_exists_iff
    (hValid : ValidInputIntervals measured lower upper) :
    (∃ table : A → ℝ, CompatibleIntervalInputTable measured lower upper table) ↔
      OrderConsistentInputIntervals measured lower upper := by
  constructor
  · rintro ⟨table, hMono, _, hMeasured⟩ i hi j hj hij
    exact (hMeasured i hi).1.trans ((hMono hij).trans (hMeasured j hj).2)
  · exact fun hOrder => ⟨_, intervalInputLower_compatible hValid hOrder⟩

/-- Every compatible table lies between the two envelopes at every input. -/
theorem intervalInput_bounds (hTable : CompatibleIntervalInputTable measured lower upper table)
    (x : A) : intervalInputLower measured lower x ≤ table x ∧
      table x ≤ intervalInputUpper measured upper x := by
  refine ⟨intervalInputLower_le_iff.mpr ⟨(hTable.2.1 x).1, ?_⟩,
    le_intervalInputUpper_iff.mpr ⟨(hTable.2.1 x).2, ?_⟩⟩
  · exact fun i hi hix => (hTable.2.2 i hi).1.trans (hTable.1 hix)
  · exact fun i hi hxi => (hTable.1 hxi).trans (hTable.2.2 i hi).2

private theorem compatible_convexCombination {f g : A → ℝ} {t : ℝ}
    (hf : CompatibleIntervalInputTable measured lower upper f)
    (hg : CompatibleIntervalInputTable measured lower upper g) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    CompatibleIntervalInputTable measured lower upper (fun x => (1 - t) * f x + t * g x) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr h₁
  have weight_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
      (1 - t) * a + t * c ≤ (1 - t) * b + t * d :=
    add_le_add (mul_le_mul_of_nonneg_left hab hs) (mul_le_mul_of_nonneg_left hcd h₀)
  have weight_eq (r : ℝ) : (1 - t) * r + t * r = r := by ring
  refine ⟨fun _ _ hxy => weight_le (hf.1 hxy) (hg.1 hxy), fun x => ?_, fun i hi => ?_⟩
  · exact ⟨(weight_eq 0).symm.trans_le (weight_le (hf.2.1 x).1 (hg.2.1 x).1),
      (weight_le (hf.2.1 x).2 (hg.2.1 x).2).trans_eq (weight_eq 1)⟩
  · exact ⟨(weight_eq (lower i)).symm.trans_le
        (weight_le (hf.2.2 i hi).1 (hg.2.2 i hi).1),
      (weight_le (hf.2.2 i hi).2 (hg.2.2 i hi).2).trans_eq (weight_eq (upper i))⟩

/-- At a fixed query, the two envelopes delimit exactly the attainable values. -/
theorem intervalInput_value_exists_iff (hValid : ValidInputIntervals measured lower upper)
    (hOrder : OrderConsistentInputIntervals measured lower upper) (x : A) (r : ℝ) :
    (∃ table : A → ℝ, CompatibleIntervalInputTable measured lower upper table ∧ table x = r) ↔
      intervalInputLower measured lower x ≤ r ∧ r ≤ intervalInputUpper measured upper x := by
  constructor
  · rintro ⟨table, hTable, rfl⟩
    exact intervalInput_bounds hTable x
  · let L := intervalInputLower measured lower
    let U := intervalInputUpper measured upper
    intro hBounds
    obtain ⟨hL, hU⟩ : L x ≤ r ∧ r ≤ U x := hBounds
    have hLTable : CompatibleIntervalInputTable measured lower upper L :=
      intervalInputLower_compatible hValid hOrder
    have hUTable : CompatibleIntervalInputTable measured lower upper U :=
      intervalInputUpper_compatible hValid hOrder
    by_cases hEqual : L x = U x
    · exact ⟨L, hLTable, hL.antisymm (hU.trans_eq hEqual.symm)⟩
    have hGap : 0 < U x - L x := sub_pos.mpr (lt_of_le_of_ne (hL.trans hU) hEqual)
    let t := (r - L x) / (U x - L x)
    have h₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hL) hGap.le
    have h₁ : t ≤ 1 := (div_le_iff₀ hGap).mpr (by simpa using sub_le_sub_right hU (L x))
    refine ⟨fun y => (1 - t) * L y + t * U y,
      compatible_convexCombination hLTable hUTable h₀ h₁, ?_⟩
    dsimp only [t]
    field_simp [hGap.ne']
    ring

end VerifiedIdent.Causality.IntervalInputIdentification
