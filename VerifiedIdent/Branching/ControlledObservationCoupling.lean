import VerifiedIdent.Branching.ObservationCoupling
import VerifiedIdent.Branching.ProbabilisticProjection

namespace VerifiedIdent.Branching

open VerifiedIdent.Entropy
open scoped BigOperators

private noncomputable def restrictSupportedLaw {State : Type u} [Fintype State]
    (predicate : State → Prop) [DecidablePred predicate]
    (law : Distribution (Finset.univ : Finset State))
    (supported : ∀ state, ¬ predicate state → law.mass state = 0) :
    Distribution (Finset.univ : Finset (Subtype predicate)) where
  mass state := law.mass state.val
  nonnegative state _ := law.nonnegative state.val (Finset.mem_univ _)
  normalized := by
    rw [← Finset.sum_subtype (Finset.univ.filter predicate) (fun state => by simp) law.mass]
    calc
      _ = ∑ state, law.mass state := Finset.sum_subset (Finset.filter_subset _ _)
        (fun state _ omitted => supported state (fun valid => omitted (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, valid⟩)))
      _ = 1 := law.normalized

private theorem pushforward_restrict_supported_law {State : Type u} [Fintype State] [DecidableEq State]
    (predicate : State → Prop) [DecidablePred predicate]
    (law : Distribution (Finset.univ : Finset State))
    (supported : ∀ state, ¬ predicate state → law.mass state = 0) :
    pushforwardDistribution (restrictSupportedLaw predicate law supported) Subtype.val
      Finset.univ (fun _ _ => Finset.mem_univ _) = law := by
  apply distribution_eq_of_mass
  funext state
  change (∑ next ∈ (Finset.univ : Finset (Subtype predicate)) with next.val = state,
    law.mass next.val) = law.mass state
  by_cases valid : predicate state
  · rw [Finset.sum_filter, Finset.sum_eq_single_of_mem (⟨state, valid⟩ : Subtype predicate) (Finset.mem_univ _)]
    · simp
    · intro next _ different
      exact if_neg (fun same => different (Subtype.ext same))
  · have empty : (Finset.univ.filter fun next : Subtype predicate => next.val = state) = ∅ :=
      Finset.filter_false_of_mem (fun next _ same => valid (same ▸ next.property))
    rw [empty, Finset.sum_empty, supported state valid]

variable {Left : Type u} {Right : Type v} {Overlap : Type w} {Action : Type x}

/-- Joint states whose two views agree on the common readout. -/
abbrev CompatibleState (leftRead : Left → Overlap) (rightRead : Right → Overlap) :=
  {pair : Left × Right // leftRead pair.1 = rightRead pair.2}

variable [Fintype Left] [Fintype Right] [DecidableEq Left] [DecidableEq Right] [DecidableEq Overlap]

/-- Controlled rows have a common transition on the compatible states exactly
when their next shared readout laws agree at every compatible start. -/
theorem exists_controlled_observation_coupling_iff
    (leftKernel : Action → Left → Distribution (Finset.univ : Finset Left))
    (rightKernel : Action → Right → Distribution (Finset.univ : Finset Right))
    (leftRead : Left → Overlap) (rightRead : Right → Overlap) :
    (∃ joint : Action → CompatibleState leftRead rightRead →
          Distribution (Finset.univ : Finset (CompatibleState leftRead rightRead)),
        (∀ action start next, readingProbability (joint action start) (fun state => state.val.1) next =
          (leftKernel action start.val.1).mass next) ∧
        (∀ action start next, readingProbability (joint action start) (fun state => state.val.2) next =
          (rightKernel action start.val.2).mass next)) ↔
      ∀ action (start : CompatibleState leftRead rightRead) reading,
        readingProbability (leftKernel action start.val.1) leftRead reading =
          readingProbability (rightKernel action start.val.2) rightRead reading := by
  constructor
  · rintro ⟨joint, leftRows, rightRows⟩ action start reading
    have leftMarginal : pushforwardDistribution (joint action start) (fun state => state.val.1)
        Finset.univ (fun _ _ => Finset.mem_univ _) = leftKernel action start.val.1 :=
      distribution_eq_of_mass (funext (leftRows action start))
    have rightMarginal : pushforwardDistribution (joint action start) (fun state => state.val.2)
        Finset.univ (fun _ _ => Finset.mem_univ _) = rightKernel action start.val.2 :=
      distribution_eq_of_mass (funext (rightRows action start))
    calc
      _ = readingProbability (joint action start) (leftRead ∘ fun state => state.val.1) reading := by
        rw [← leftMarginal, reading_probability_pushforward]
      _ = readingProbability (joint action start) (rightRead ∘ fun state => state.val.2) reading := by
        exact congrArg (fun read => readingProbability (joint action start) read reading)
          (funext fun state => state.property)
      _ = _ := by rw [← rightMarginal, reading_probability_pushforward]
  · intro agrees
    have hasRow (action : Action) (start : CompatibleState leftRead rightRead) :
        ∃ row : Distribution (Finset.univ : Finset (CompatibleState leftRead rightRead)),
          (∀ next, readingProbability row (fun state => state.val.1) next =
            (leftKernel action start.val.1).mass next) ∧
          (∀ next, readingProbability row (fun state => state.val.2) next =
            (rightKernel action start.val.2).mass next) := by
      obtain ⟨full, leftRow, rightRow, supported⟩ :=
        (exists_observation_coupling_iff_reading_probabilities_agree
          (leftKernel action start.val.1) (rightKernel action start.val.2) leftRead rightRead).mpr
            (agrees action start)
      let valid (pair : Left × Right) := leftRead pair.1 = rightRead pair.2
      have supportedPairs : ∀ pair, ¬ valid pair → full.mass pair = 0 :=
        fun pair => supported pair.1 pair.2
      let row := restrictSupportedLaw valid full supportedPairs
      have extension := pushforward_restrict_supported_law valid full supportedPairs
      refine ⟨row, ?_, ?_⟩
      · intro next
        change readingProbability row (Prod.fst ∘ Subtype.val) next = _
        rw [← reading_probability_pushforward row Subtype.val Finset.univ (fun _ _ => Finset.mem_univ _),
          extension]
        exact leftRow next
      · intro next
        change readingProbability row (Prod.snd ∘ Subtype.val) next = _
        rw [← reading_probability_pushforward row Subtype.val Finset.univ (fun _ _ => Finset.mem_univ _),
          extension]
        exact rightRow next
    choose joint rows using hasRow
    exact ⟨joint, fun action start => (rows action start).1, fun action start => (rows action start).2⟩

/-- Exact projection of each transition row preserves every finite observed trace. -/
theorem trace_probability_eq_of_transition_projection
    {Source : Type u} {Target : Type v} {Readout : Type w}
    [Fintype Source] [Fintype Target] [DecidableEq Target] [DecidableEq Readout]
    (joint : Action → Source → Distribution (Finset.univ : Finset Source))
    (localKernel : Action → Target → Distribution (Finset.univ : Finset Target))
    (project : Source → Target)
    (rows : ∀ action start finish, readingProbability (joint action start) project finish =
      (localKernel action (project start)).mass finish)
    (observe : Target → Readout) (start : Source) (trace : List (Action × Readout)) :
    traceProbability joint (observe ∘ project) start trace =
      traceProbability localKernel observe (project start) trace := by
  induction trace generalizing start with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨action, reading⟩ := entry
    simp only [traceProbability, Function.comp_apply, ih]
    let payoff (finish : Target) :=
      if observe finish = reading then traceProbability localKernel observe finish rest else 0
    simpa only [payoff, rows, mul_ite, mul_zero, ← Finset.sum_filter] using
      (sum_weighted_by_reading (joint action start) project payoff Finset.univ
        (fun _ _ => Finset.mem_univ _))

end VerifiedIdent.Branching
