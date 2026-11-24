import GCT.Realization.ContinuousFactorization

namespace GCT.Examples.ContinuousFactorization

open GCT.Hierarchy

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩
local instance : TopologicalSpace (Option Bool) := ⊤

def firstBit : Bool × Bool → Bool := Prod.fst

def negatedFirstBit (state : Bool × Bool) : Bool := !state.1

theorem first_bit_has_nontrivial_fiber :
    ∃ first second : Bool × Bool, first ≠ second ∧ firstBit first = firstBit second :=
  ⟨(false, false), (false, true), by decide, rfl⟩

theorem compact_projection_has_continuous_drop :
    ∃ drop : Clock.Reading firstBit → Clock.Reading negatedFirstBit,
      Compatible (Clock.read firstBit) (Clock.read negatedFirstBit) drop ∧ Continuous drop := by
  have quotient := realized_isQuotientMap_of_compact firstBit continuous_fst
  have refines : Refines firstBit negatedFirstBit := fun _ _ same => congrArg Bool.not same
  have continuous : Continuous negatedFirstBit := continuous_of_discreteTopology.comp continuous_fst
  obtain ⟨drop, compatible, continuousDrop, _⟩ :=
    (continuous_factorization_iff firstBit negatedFirstBit quotient).mpr ⟨refines, continuous⟩
  exact ⟨drop, compatible, continuousDrop⟩

def indiscreteEncoding : Bool → Option Bool := some

def discreteReading : Bool → Bool := id

theorem continuous_readouts_without_continuous_drop :
    Continuous indiscreteEncoding ∧ Continuous discreteReading ∧
      Refines indiscreteEncoding discreteReading ∧
      ∀ drop : Clock.Reading indiscreteEncoding → Clock.Reading discreteReading,
        Compatible (Clock.read indiscreteEncoding) (Clock.read discreteReading) drop →
          ¬ Continuous drop := by
  refine ⟨continuous_of_discreteTopology, continuous_id, fun _ _ same => Option.some.inj same, ?_⟩
  intro drop compatible continuousDrop
  let event : Set (Clock.Reading indiscreteEncoding) :=
    (fun reading => (drop reading).val) ⁻¹' ({true} : Set Bool)
  have openEvent : IsOpen event :=
    (continuous_subtype_val.comp continuousDrop).isOpen_preimage _ (isOpen_discrete _)
  have indiscrete : (inferInstance : TopologicalSpace (Clock.Reading indiscreteEncoding)) = ⊤ := by
    change (⊤ : TopologicalSpace (Option Bool)).induced Subtype.val = ⊤
    exact induced_top
  have only := (TopologicalSpace.isOpen_top_iff event).mp (indiscrete ▸ openEvent)
  have atTrue : Clock.read indiscreteEncoding true ∈ event := by
    change (drop (Clock.read indiscreteEncoding true)).val ∈ ({true} : Set Bool)
    rw [compatible true]
    rfl
  have notFalse : Clock.read indiscreteEncoding false ∉ event := by
    change (drop (Clock.read indiscreteEncoding false)).val ∉ ({true} : Set Bool)
    rw [compatible false]
    simp [Clock.read, discreteReading]
  rcases only with empty | full
  · rw [empty] at atTrue
    exact Set.not_mem_empty _ atTrue
  · rw [full] at notFalse
    exact notFalse (Set.mem_univ _)

theorem indiscrete_encoding_not_quotient : ¬ Topology.IsQuotientMap (Clock.read indiscreteEncoding) := by
  intro quotient
  obtain ⟨_, continuousCoarse, refines, noContinuousDrop⟩ := continuous_readouts_without_continuous_drop
  obtain ⟨drop, compatible, continuousDrop, _⟩ :=
    (continuous_factorization_iff indiscreteEncoding discreteReading quotient).mpr ⟨refines, continuousCoarse⟩
  exact noContinuousDrop drop compatible continuousDrop

theorem indiscrete_encoding_allows_constant_drop :
    let coarse : Bool → Bool := fun _ => false
    ∃ drop : Clock.Reading indiscreteEncoding → Clock.Reading coarse,
      Compatible (Clock.read indiscreteEncoding) (Clock.read coarse) drop ∧ Continuous drop :=
  ⟨fun _ => Clock.read (fun _ : Bool => false) false, fun _ => rfl, continuous_const⟩

end GCT.Examples.ContinuousFactorization
