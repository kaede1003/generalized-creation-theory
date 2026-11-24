import GCT.Hierarchy.ObservationOrder
import Mathlib.Topology.Separation.Hausdorff

namespace GCT.Hierarchy

variable {Source : Type u} {Fine : Type v} {Coarse : Type w}

theorem realized_read_surjective (observe : Source → Fine) : Function.Surjective (Clock.read observe) := by
  intro reading
  obtain ⟨state, reads⟩ := reading.property
  exact ⟨state, Subtype.ext reads⟩

variable [TopologicalSpace Source] [TopologicalSpace Fine] [TopologicalSpace Coarse]

theorem continuous_realized_read_iff (observe : Source → Fine) :
    Continuous (Clock.read observe) ↔ Continuous observe := by
  constructor
  · intro continuous
    exact continuous_subtype_val.comp continuous
  · intro continuous
    exact continuous.subtype_mk _

theorem continuous_drop_iff (fine : Source → Fine) (coarse : Source → Coarse)
    (quotient : Topology.IsQuotientMap (Clock.read fine))
    {drop : Clock.Reading fine → Clock.Reading coarse}
    (compatible : Compatible (Clock.read fine) (Clock.read coarse) drop) :
    Continuous drop ↔ Continuous coarse := by
  have composition : drop ∘ Clock.read fine = Clock.read coarse := funext compatible
  rw [quotient.continuous_iff, composition, continuous_realized_read_iff]

theorem continuous_factorization_iff (fine : Source → Fine) (coarse : Source → Coarse)
    (quotient : Topology.IsQuotientMap (Clock.read fine)) :
    (∃ drop : Clock.Reading fine → Clock.Reading coarse,
      Compatible (Clock.read fine) (Clock.read coarse) drop ∧ Continuous drop ∧
        ∀ other, Compatible (Clock.read fine) (Clock.read coarse) other → other = drop) ↔
    Refines fine coarse ∧ Continuous coarse := by
  constructor
  · rintro ⟨drop, compatible, continuous, unique⟩
    exact ⟨(refines_iff_unique_drop fine coarse).mpr ⟨drop, compatible, unique⟩,
      (continuous_drop_iff fine coarse quotient compatible).mp continuous⟩
  · rintro ⟨refines, continuous⟩
    obtain ⟨drop, compatible, unique⟩ := (refines_iff_unique_drop fine coarse).mp refines
    exact ⟨drop, compatible, (continuous_drop_iff fine coarse quotient compatible).mpr continuous, unique⟩

theorem realized_isQuotientMap_of_compact [CompactSpace Source] [T2Space Fine]
    (observe : Source → Fine) (continuous : Continuous observe) :
    Topology.IsQuotientMap (Clock.read observe) :=
  IsQuotientMap.of_surjective_continuous (realized_read_surjective observe)
    ((continuous_realized_read_iff observe).mpr continuous)

theorem realized_quotient_iff_continuity_descends (observe : Source → Fine)
    (continuous : Continuous observe) :
    Topology.IsQuotientMap (Clock.read observe) ↔
    ∀ (Target : Type v) [TopologicalSpace Target] (drop : Clock.Reading observe → Target),
      Continuous (drop ∘ Clock.read observe) → Continuous drop := by
  constructor
  · intro quotient _ _ drop composition
    exact (quotient.continuous_iff (g := drop)).mpr composition
  · intro descends
    have continuousRead := (continuous_realized_read_iff observe).mpr continuous
    refine ⟨realized_read_surjective observe, le_antisymm ?_ continuousRead.coinduced_le⟩
    let quotientTopology := TopologicalSpace.coinduced (Clock.read observe)
      (inferInstance : TopologicalSpace Source)
    have composition : @Continuous Source (Clock.Reading observe) _ quotientTopology
        (id ∘ Clock.read observe) := continuous_coinduced_rng
    exact continuous_id_iff_le.mp (@descends (Clock.Reading observe) quotientTopology id composition)

end GCT.Hierarchy
