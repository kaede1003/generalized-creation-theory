import GCT.Branching.Retrospective

namespace GCT.Examples.HistoryRecovery

open GCT.Retrospective

abbrev State := Bool × Bool

def step (state : State) : State := (state.2, false)

theorem after_one_step_with_early_record : Recoverable (withRecord step Prod.fst) id := by
  apply (with_record_iff step Prod.fst id).mpr
  intro first second presentEqual archiveEqual
  exact Prod.ext archiveEqual (congrArg Prod.fst presentEqual)

theorem after_one_step_without_record_cannot_recover_first : ¬ Recoverable step Prod.fst := by
  intro recovers
  have impossible : false = true :=
    (recoverable_iff step Prod.fst).mp recovers (false, false) (true, false) rfl
  cases impossible

theorem after_one_step_late_record_cannot_recover_first (capture : State → Record) :
    ¬ Recoverable (withRecord step (capture ∘ step)) Prod.fst :=
  fun recovers => after_one_step_without_record_cannot_recover_first
    ((late_record_recovery_iff step capture Prod.fst).mp recovers)

theorem after_two_steps_recovers_retained_bit :
    Recoverable (withRecord (step ∘ step) Prod.fst) Prod.fst := by
  apply (with_record_iff (step ∘ step) Prod.fst Prod.fst).mpr
  intro _ _ _ archiveEqual
  exact archiveEqual

theorem after_two_steps_cannot_recover_unrecorded_bit :
    ¬ Recoverable (withRecord (step ∘ step) Prod.fst) Prod.snd := by
  intro recovers
  have impossible : false = true := (with_record_iff (step ∘ step) Prod.fst Prod.snd).mp
    recovers (false, false) (false, true) rfl rfl
  cases impossible

theorem external_first_bit_restores_recovery :
    Recoverable (Prod.fst : State → Bool) Prod.fst ∧
      ¬ ∃ later : State → Bool, later ∘ step = Prod.fst := by
  constructor
  · exact ⟨Subtype.val, fun _ => rfl⟩
  · rintro ⟨later, factors⟩
    have impossible : false = true :=
      (congrFun factors (false, false)).symm.trans (congrFun factors (true, false))
    cases impossible

end GCT.Examples.HistoryRecovery
