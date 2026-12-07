import VerifiedIdent.Hierarchy.Projection
import VerifiedIdent.Time.Clock
import Mathlib.Data.Setoid.Basic

namespace VerifiedIdent.Hierarchy

def Refines (fine : Source → Fine) (coarse : Source → Coarse) : Prop :=
  ∀ first second, fine first = fine second → coarse first = coarse second

theorem refines_refl (observe : Source → View) : Refines observe observe :=
  fun _ _ same => same

theorem refines_trans {fine : Source → Fine} {middle : Source → Middle} {coarse : Source → Coarse}
    (first : Refines fine middle) (second : Refines middle coarse) : Refines fine coarse :=
  fun left right same => second left right (first left right same)

theorem refines_iff_unique_drop (fine : Source → Fine) (coarse : Source → Coarse) :
    Refines fine coarse ↔
      ∃ drop : Clock.Reading fine → Clock.Reading coarse,
        Compatible (Clock.read fine) (Clock.read coarse) drop ∧
        ∀ other, Compatible (Clock.read fine) (Clock.read coarse) other → other = drop := by
  constructor
  · intro refines
    exact (Clock.decode_iff fine (Clock.read coarse)).mpr
      (fun first second same => Subtype.ext (refines first second same))
  · intro factors first second same
    exact congrArg Subtype.val ((Clock.decode_iff fine (Clock.read coarse)).mp factors first second same)

theorem refines_iff_kernel_le (fine : Source → Fine) (coarse : Source → Coarse) :
    Refines fine coarse ↔ Setoid.ker fine ≤ Setoid.ker coarse := by
  constructor
  · intro refines first second same
    exact refines first second same
  · intro refines first second same
    exact refines same

theorem mutual_refinement_iff_kernel_eq (first : Source → First) (second : Source → Second) :
    Refines first second ∧ Refines second first ↔ Setoid.ker first = Setoid.ker second := by
  rw [refines_iff_kernel_le, refines_iff_kernel_le]
  exact ⟨fun ⟨forward, backward⟩ => le_antisymm forward backward,
    fun same => ⟨le_of_eq same, le_of_eq same.symm⟩⟩

section Indexed

variable {Index : Type u} {View : Index → Type v}

def jointReadout (observations : (index : Index) → Source → View index)
    (state : Source) (index : Index) : View index :=
  observations index state

theorem joint_refines (observations : (index : Index) → Source → View index)
    (index : Index) : Refines (jointReadout observations) (observations index) :=
  fun _ _ same => congrFun same index

theorem refines_joint_iff (observations : (index : Index) → Source → View index)
    (fine : Source → Fine) :
    Refines fine (jointReadout observations) ↔ ∀ index, Refines fine (observations index) := by
  constructor
  · intro refines index first second same
    exact congrFun (refines first second same) index
  · intro refines first second same
    exact funext fun index => refines index first second same

theorem kernel_joint_eq_iInf (observations : (index : Index) → Source → View index) :
    Setoid.ker (jointReadout observations) = ⨅ index, Setoid.ker (observations index) := by
  apply le_antisymm
  · exact le_iInf fun index => (refines_iff_kernel_le _ _).mp (joint_refines observations index)
  · intro first second same
    change jointReadout observations first = jointReadout observations second
    funext index
    exact (iInf_le (fun index => Setoid.ker (observations index)) index) same

end Indexed

end VerifiedIdent.Hierarchy
