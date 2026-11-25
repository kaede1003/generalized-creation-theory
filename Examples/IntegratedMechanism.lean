import Examples.IntegratedGenerationBoundary

namespace GCT.Examples.IntegratedMechanism

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.Integrated (model)
open GCT.Examples.IntegratedGeneration
open GCT.Examples.IntegratedGenerationBoundary (initial)
open scoped BigOperators

abbrev Record := model.State × model.State

/-- Set the actual memory between the two actions, preserving the visible bit and tag. -/
noncomputable def overwriteMemory (clamp : Option Bool) (state : model.State) : model.State :=
  ⟨(state.val.1, clamp.getD state.val.2.1, state.val.2.2), True.intro⟩

theorem overwrite_memory_none (state : model.State) : overwriteMemory none state = state := rfl

private theorem source_action_value (command : Bool) (state : model.State) :
    (model.act command state).val = (state.val.2.1, command, state.val.2.2) := rfl

private theorem source_visible_value (state : model.State) : model.observe state = state.val.1 := rfl

noncomputable def sharedSecond (first : model.State) : Distribution (Finset.univ : Finset model.State) :=
  stochasticTransition false first

/-- Draw a fresh bit using the public first command to supply the second visible bit.
The second memory law and tag update still use the common source transition. -/
noncomputable def directSecond (first : model.State) : Distribution (Finset.univ : Finset model.State) :=
  mixture (noisyCommand true) (fun independent =>
    stochasticTransition false (overwriteMemory (some independent) first))

/-- Record the first state after the override and the second state after its update. -/
noncomputable def recordLaw (clamp : Option Bool)
    (second : model.State → Distribution (Finset.univ : Finset model.State)) :
    Distribution (Finset.univ : Finset Record) :=
  mixture (stochasticTransition true initial) (fun sampled =>
    let first := overwriteMemory clamp sampled
    pushforwardDistribution (second first) (fun finish => (first, finish))
      Finset.univ (fun _ _ => Finset.mem_univ _))

noncomputable def sharedRecordLaw (clamp : Option Bool) := recordLaw clamp sharedSecond

noncomputable def directRecordLaw (clamp : Option Bool) := recordLaw clamp directSecond

noncomputable def lowRecord (record : Record) : Bool × Bool :=
  (model.observe record.1, model.observe record.2)

noncomputable def sharedLowLaw (clamp : Option Bool) : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  pushforwardDistribution (sharedRecordLaw clamp) lowRecord Finset.univ (fun _ _ => Finset.mem_univ _)

noncomputable def directLowLaw (clamp : Option Bool) : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  pushforwardDistribution (directRecordLaw clamp) lowRecord Finset.univ (fun _ _ => Finset.mem_univ _)

noncomputable def memoryMatchesSecondVisible (record : Record) : Bool :=
  record.1.val.2.1 == model.observe record.2

private theorem reading_probability_mixture {Cell Outcome Readout : Type*}
    {cells : Finset Cell} {outcomes : Finset Outcome} [DecidableEq Readout]
    (weights : Distribution cells) (kernel : Cell → Distribution outcomes)
    (observe : Outcome → Readout) (reading : Readout) :
    readingProbability (mixture weights kernel) observe reading =
      ∑ cell ∈ cells, weights.mass cell * readingProbability (kernel cell) observe reading := by
  simp only [readingProbability, mixture]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem reading_probability_record_law {Readout : Type u} [DecidableEq Readout]
    (clamp : Option Bool) (second : model.State → Distribution (Finset.univ : Finset model.State))
    (observe : Record → Readout) (reading : Readout) :
    readingProbability (recordLaw clamp second) observe reading =
      ∑ sampled : Bool, (noisyCommand true).mass sampled *
        readingProbability (second (overwriteMemory clamp (model.act sampled initial)))
          (fun finish => observe (overwriteMemory clamp (model.act sampled initial), finish)) reading := by
  unfold recordLaw
  rw [reading_probability_mixture]
  simp only [reading_probability_pushforward, Function.comp_apply]
  exact (sum_weighted_by_reading (noisyCommand true) (fun sampled => model.act sampled initial)
    (fun state => readingProbability (second (overwriteMemory clamp state))
      (fun finish => observe (overwriteMemory clamp state, finish)) reading)
    Finset.univ (fun _ _ => Finset.mem_univ _)).symm

/-- On the public two-bit record the two mechanisms have the same ordinary law. -/
theorem ordinary_low_record_probabilities (first second : Bool) :
    (sharedLowLaw none).mass (first, second) = (if first then 0 else if second then 3 / 4 else 1 / 4) ∧
      (directLowLaw none).mass (first, second) = (if first then 0 else if second then 3 / 4 else 1 / 4) := by
  change readingProbability (recordLaw none sharedSecond) lowRecord (first, second) = _ ∧
    readingProbability (recordLaw none directSecond) lowRecord (first, second) = _
  simp only [reading_probability_record_law, directSecond, sharedSecond, reading_probability_mixture,
    stochasticTransition, generationTransition, reading_probability_pushforward, Function.comp_apply]
  cases first <;> cases second <;>
    norm_num [lowRecord, overwriteMemory, source_visible_value, source_action_value, initial, noisyCommand, binaryDistribution,
      readingProbability, Finset.sum_filter, Fintype.sum_bool]

theorem ordinary_low_laws_agree : sharedLowLaw none = directLowLaw none := by
  apply distribution_eq_of_mass
  funext record
  rcases record with ⟨first, second⟩
  exact (ordinary_low_record_probabilities first second).1.trans
    (ordinary_low_record_probabilities first second).2.symm

/-- The shared mechanism copies the set memory into the next visible bit. -/
theorem clamped_low_record_probabilities (bit first second : Bool) :
    (sharedLowLaw (some bit)).mass (first, second) =
        (if first then 0 else if second = bit then 1 else 0) ∧
      (directLowLaw (some bit)).mass (first, second) =
        (if first then 0 else if second then 3 / 4 else 1 / 4) := by
  change readingProbability (recordLaw (some bit) sharedSecond) lowRecord (first, second) = _ ∧
    readingProbability (recordLaw (some bit) directSecond) lowRecord (first, second) = _
  simp only [reading_probability_record_law, directSecond, sharedSecond, reading_probability_mixture,
    stochasticTransition, generationTransition, reading_probability_pushforward, Function.comp_apply]
  cases bit <;> cases first <;> cases second <;>
    norm_num [lowRecord, overwriteMemory, source_visible_value, source_action_value, initial, noisyCommand, binaryDistribution,
      readingProbability, Finset.sum_filter, Fintype.sum_bool]

theorem ordinary_memory_match_probabilities :
    readingProbability (sharedRecordLaw none) memoryMatchesSecondVisible true = 1 ∧
      readingProbability (directRecordLaw none) memoryMatchesSecondVisible true = 5 / 8 := by
  simp only [sharedRecordLaw, directRecordLaw, reading_probability_record_law, directSecond, sharedSecond,
    reading_probability_mixture, stochasticTransition, generationTransition, reading_probability_pushforward,
    Function.comp_apply]
  norm_num [memoryMatchesSecondVisible, overwriteMemory, source_visible_value, source_action_value, initial,
    noisyCommand, binaryDistribution,
    readingProbability, Finset.sum_filter, Fintype.sum_bool]

end GCT.Examples.IntegratedMechanism
