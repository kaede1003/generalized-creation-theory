import GCT.Causality.Feedback

namespace GCT.Examples.Feedback

open GCT.Causality

abbrev State := Bool × Bool

noncomputable def visible : Loop State Bool Bool Bool Bool where
  sense := Prod.snd
  drive := fun input sensed => if input then !sensed else sensed
  update := fun state command => (command, state.1)
  observe := Prod.fst

theorem input_changes_output :
    visible.output false (false, true) ≠ visible.output true (false, true) := by
  apply (visible.outputs_ne_iff_commands_ne (false, true)
    (fun _ _ equal => congrArg Prod.fst equal)
    (fun _ _ equal => Prod.ext equal rfl) false true).2
  decide

example : visible.sense (visible.step false (visible.step false (false, true))) = true := rfl
example : visible.sense (visible.step false (visible.step true (false, true))) = false := rfl

noncomputable def blind : Loop State Bool Bool Bool Bool :=
  { visible with observe := Prod.snd }

theorem output_can_hide_state_change :
    blind.step false (false, true) ≠ blind.step true (false, true) ∧
      blind.output false (false, true) = blind.output true (false, true) := by
  refine ⟨?_, rfl⟩
  intro equal
  have impossible : true = false := congrArg Prod.fst equal
  cases impossible

example :
    let stalled := { visible with update := fun state _ => state }
    stalled.command false (false, true) ≠ stalled.command true (false, true) ∧
      stalled.output false (false, true) = stalled.output true (false, true) := by decide

theorem instantaneous_negation_has_no_solution : ¬ ∃ bit : Bool, bit = !bit := by
  intro ⟨bit, equation⟩
  cases bit <;> cases equation

end GCT.Examples.Feedback
