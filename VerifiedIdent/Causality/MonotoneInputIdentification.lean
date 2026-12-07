import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic

namespace VerifiedIdent.Causality.MonotoneInputIdentification

variable {A : Type*} [Preorder A] {measured : Set A}

/-- The measured Boolean responses are monotone in the inherited input order. -/
def Consistent (label : measured → Bool) : Prop := Monotone label

/-- A monotone table agrees with every measured response. -/
def Compatible (label : measured → Bool) (table : A → Bool) : Prop :=
  Monotone table ∧ ∀ a : measured, table a = label a

/-- A measured true response propagates upward. -/
def ForcedTrue (label : measured → Bool) (x : A) : Prop :=
  ∃ a : measured, label a = true ∧ (a : A) ≤ x

/-- A measured false response propagates downward. -/
def ForcedFalse (label : measured → Bool) (x : A) : Prop :=
  ∃ a : measured, label a = false ∧ x ≤ (a : A)

noncomputable def lower (label : measured → Bool) (x : A) : Bool := by
  classical
  exact decide (ForcedTrue label x)

noncomputable def upper (label : measured → Bool) (x : A) : Bool := by
  classical
  exact decide (¬ ForcedFalse label x)

variable {label : measured → Bool} {table : A → Bool}

@[simp] theorem lower_eq_true_iff {x : A} : lower label x = true ↔ ForcedTrue label x := by
  simp [lower]

@[simp] theorem lower_eq_false_iff {x : A} : lower label x = false ↔ ¬ ForcedTrue label x := by
  simp [lower]

@[simp] theorem upper_eq_true_iff {x : A} : upper label x = true ↔ ¬ ForcedFalse label x := by
  simp [upper]

@[simp] theorem upper_eq_false_iff {x : A} : upper label x = false ↔ ForcedFalse label x := by
  classical
  simp [upper]

theorem lower_monotone (label : measured → Bool) : Monotone (lower label) := by
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  intro hx
  obtain ⟨a, ha, hax⟩ := lower_eq_true_iff.mp hx
  exact lower_eq_true_iff.mpr ⟨a, ha, hax.trans hxy⟩

theorem upper_monotone (label : measured → Bool) : Monotone (upper label) := by
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  intro hx
  apply upper_eq_true_iff.mpr
  rintro ⟨a, ha, hya⟩
  exact upper_eq_true_iff.mp hx ⟨a, ha, hxy.trans hya⟩

private theorem not_both_forced (h : Consistent label) {x : A}
    (hTrue : ForcedTrue label x) (hFalse : ForcedFalse label x) : False := by
  obtain ⟨a, ha, hax⟩ := hTrue
  obtain ⟨b, hb, hxb⟩ := hFalse
  have hOrder : a ≤ b := hax.trans hxb
  have hLabels := Bool.le_iff_imp.mp (h hOrder)
  simp [ha, hb] at hLabels

theorem lower_compatible (h : Consistent label) : Compatible label (lower label) := by
  refine ⟨lower_monotone label, fun a => ?_⟩
  cases ha : label a
  · exact lower_eq_false_iff.mpr fun hTrue => not_both_forced h hTrue ⟨a, ha, le_rfl⟩
  · exact lower_eq_true_iff.mpr ⟨a, ha, le_rfl⟩

theorem upper_compatible (h : Consistent label) : Compatible label (upper label) := by
  refine ⟨upper_monotone label, fun a => ?_⟩
  cases ha : label a
  · exact upper_eq_false_iff.mpr ⟨a, ha, le_rfl⟩
  · exact upper_eq_true_iff.mpr (not_both_forced h ⟨a, ha, le_rfl⟩)

theorem consistent_iff_exists_compatible (label : measured → Bool) :
    Consistent label ↔ ∃ table : A → Bool, Compatible label table := by
  constructor
  · intro h
    exact ⟨lower label, lower_compatible h⟩
  · rintro ⟨table, hMono, hAgree⟩ a b hab
    simpa only [hAgree a, hAgree b] using hMono (show (a : A) ≤ (b : A) from hab)

theorem lower_le (h : Compatible label table) (x : A) : lower label x ≤ table x := by
  apply Bool.le_iff_imp.mpr
  intro hx
  obtain ⟨a, ha, hax⟩ := lower_eq_true_iff.mp hx
  exact Bool.le_iff_imp.mp (h.1 hax) ((h.2 a).trans ha)

theorem le_upper (h : Compatible label table) (x : A) : table x ≤ upper label x := by
  apply Bool.le_iff_imp.mpr
  intro hx
  apply upper_eq_true_iff.mpr
  rintro ⟨a, ha, hxa⟩
  have hTrue := Bool.le_iff_imp.mp (h.1 hxa) hx
  simp [h.2 a, ha] at hTrue

/-- At a fixed input, every Boolean value between the compatible extremes is attained. -/
theorem compatible_value_iff (h : Consistent label) (x : A) (b : Bool) :
    (∃ table : A → Bool, Compatible label table ∧ table x = b) ↔
      lower label x ≤ b ∧ b ≤ upper label x := by
  constructor
  · rintro ⟨table, hTable, rfl⟩
    exact ⟨lower_le hTable x, le_upper hTable x⟩
  · rintro ⟨hLower, hUpper⟩
    cases b
    · exact ⟨lower label, lower_compatible h, Bool.eq_false_of_le_false hLower⟩
    · exact ⟨upper label, upper_compatible h, Bool.eq_true_of_true_le hUpper⟩

/-- A query has two possible responses exactly when neither label propagates to it. -/
theorem ambiguous_iff (h : Consistent label) (x : A) :
    ((∃ table : A → Bool, Compatible label table ∧ table x = true) ∧
      (∃ table : A → Bool, Compatible label table ∧ table x = false)) ↔
      ¬ ForcedTrue label x ∧ ¬ ForcedFalse label x := by
  rw [compatible_value_iff h, compatible_value_iff h]
  simp [Bool.le_iff_imp, and_comm]

end VerifiedIdent.Causality.MonotoneInputIdentification
