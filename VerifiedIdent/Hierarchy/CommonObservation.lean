import VerifiedIdent.Hierarchy.ObservationOrder

namespace VerifiedIdent.Hierarchy

variable {Source : Type w} {Index : Type u} {View : Index → Type v}

noncomputable def commonReadout (observations : (index : Index) → Source → View index) (state : Source) :
    Quotient (⨆ index, Setoid.ker (observations index)) :=
  Quotient.mk _ state

theorem kernel_common_eq_iSup (observations : (index : Index) → Source → View index) :
    Setoid.ker (commonReadout observations) = ⨆ index, Setoid.ker (observations index) :=
  Setoid.ker_mk_eq _

theorem observation_refines_common (observations : (index : Index) → Source → View index)
    (index : Index) : Refines (observations index) (commonReadout observations) := by
  rw [refines_iff_kernel_le, kernel_common_eq_iSup]
  exact le_iSup (fun index => Setoid.ker (observations index)) index

theorem common_refines_iff {Target : Type z} (observations : (index : Index) → Source → View index)
    (target : Source → Target) :
    Refines (commonReadout observations) target ↔ ∀ index, Refines (observations index) target := by
  rw [refines_iff_kernel_le, kernel_common_eq_iSup]
  constructor
  · intro refines index
    exact (refines_iff_kernel_le _ _).mpr ((le_iSup _ index).trans refines)
  · intro refines
    exact iSup_le fun index => (refines_iff_kernel_le _ _).mp (refines index)

theorem common_eq_iff_chain (observations : (index : Index) → Source → View index)
    (first second : Source) :
    commonReadout observations first = commonReadout observations second ↔
      Relation.ReflTransGen (fun left right => ∃ index, observations index left = observations index right)
        first second := by
  let agreesInOne := fun left right => ∃ index, observations index left = observations index right
  have edgesSymmetric : Symmetric agreesInOne := by
    rintro _ _ ⟨index, same⟩
    exact ⟨index, same.symm⟩
  let connected : Setoid Source :=
    ⟨Relation.ReflTransGen agreesInOne,
      ⟨fun _ => Relation.ReflTransGen.refl,
        fun chain => Relation.ReflTransGen.symmetric edgesSymmetric chain,
        fun left right => left.trans right⟩⟩
  have kernelLe : (⨆ index, Setoid.ker (observations index)) ≤ connected :=
    iSup_le fun index _ _ same => Relation.ReflTransGen.single ⟨index, same⟩
  constructor
  · intro same
    exact kernelLe (Quotient.exact same)
  · intro chain
    induction chain with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨index, same⟩ := edge
      exact ih.trans (observation_refines_common observations index _ _ same)

end VerifiedIdent.Hierarchy
