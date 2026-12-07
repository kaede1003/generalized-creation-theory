import VerifiedIdent.Entropy.PredicateProbability

namespace VerifiedIdent.Causality.RefinedMediator

open VerifiedIdent.Entropy

variable {Trial : Type u} {trials : Finset Trial}
variable {Arm : Type v} {Fine : Type w} {Coarse : Type x} {Outlet : Type y}

/-- Two requests give different outcomes even though their actual mediator agrees. -/
def returnViolation (mediator : Arm → Trial → Fine) (outlet : Arm → Trial → Outlet)
    (trial : Trial) : Prop :=
  ∃ first second, mediator first trial = mediator second trial ∧
    outlet first trial ≠ outlet second trial

/-- On a common trial law, exact refinement can only remove exclusion violations. -/
theorem refined_violation_le_coarse (law : Distribution trials)
    (mediator : Arm → Trial → Fine) (outlet : Arm → Trial → Outlet)
    (project : Fine → Coarse) :
    predicateProbability law (returnViolation mediator outlet) ≤
      predicateProbability law (returnViolation (fun arm trial => project (mediator arm trial)) outlet) := by
  apply predicate_probability_mono
  intro trial conflict
  obtain ⟨first, second, sameMediator, differentOutlet⟩ := conflict
  exact ⟨first, second, congrArg project sameMediator, differentOutlet⟩

/-- With invisible within-bin values, any recorded outlet can be encoded by a finer mediator. -/
theorem tagged_mediator_violation_eq_zero (law : Distribution trials)
    (mediator : Arm → Trial → Fine) (outlet : Arm → Trial → Outlet) :
    predicateProbability law
        (returnViolation (fun arm trial => (mediator arm trial, outlet arm trial)) outlet) = 0 := by
  classical
  have noConflict : ∀ trial,
      ¬ returnViolation (fun arm trial => (mediator arm trial, outlet arm trial)) outlet trial := by
    rintro trial ⟨first, second, sameRecord, differentOutlet⟩
    exact differentOutlet (congrArg Prod.snd sameRecord)
  simp [predicateProbability, noConflict]

end VerifiedIdent.Causality.RefinedMediator
