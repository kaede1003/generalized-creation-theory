namespace GCT.Entropy

noncomputable def fiber [DecidableEq Reading] (sample : List State) (observe : State → Reading)
    (reading : Reading) : List State :=
  sample.filter fun state => decide (observe state = reading)

theorem length_le_and_eq_iff [DecidableEq Fine] [DecidableEq Coarse]
    (sample : List State) (fine : State → Fine) (coarse : Fine → Coarse) (reading : Fine) :
    (fiber sample fine reading).length ≤ (fiber sample (coarse ∘ fine) (coarse reading)).length ∧
    ((fiber sample fine reading).length = (fiber sample (coarse ∘ fine) (coarse reading)).length ↔
      ∀ state ∈ sample, coarse (fine state) = coarse reading → fine state = reading) := by
  have nested :
      (fiber sample (coarse ∘ fine) (coarse reading)).filter
        (fun state => decide (fine state = reading)) = fiber sample fine reading := by
    simp only [fiber, List.filter_filter, Function.comp_apply]
    apply List.filter_congr
    intro state _
    by_cases equal : fine state = reading <;> simp [equal]
  have included : List.Sublist (fiber sample fine reading)
      (fiber sample (coarse ∘ fine) (coarse reading)) :=
    nested ▸ List.filter_sublist
  refine ⟨included.length_le, ?_⟩
  constructor
  · intro equal state sampled sameCoarse
    have inCoarse : state ∈ fiber sample (coarse ∘ fine) (coarse reading) :=
      List.mem_filter.2 ⟨sampled, decide_eq_true sameCoarse⟩
    rw [← included.eq_of_length equal] at inCoarse
    exact of_decide_eq_true (List.mem_filter.1 inCoarse).2
  · intro unchanged
    have keepsAll :
        (fiber sample (coarse ∘ fine) (coarse reading)).filter
          (fun state => decide (fine state = reading)) =
        fiber sample (coarse ∘ fine) (coarse reading) := by
      apply List.filter_eq_self.2
      intro state member
      obtain ⟨sampled, sameCoarse⟩ := List.mem_filter.1 member
      exact decide_eq_true (unchanged state sampled (of_decide_eq_true sameCoarse))
    exact congrArg List.length (nested.symm.trans keepsAll)

end GCT.Entropy
