import GCT.Time.LongestPathClock
import Examples.UnitCausalClock

namespace GCT.Examples.LongestPathClock

open GCT.Clock GCT.Generator.Relational
open GCT.Examples.CausalClock (Event diamond_predecessor_clock_values explicitClock explicit_clock_strict step)
open GCT.Examples.UnitCausalClock (every_diamond_event_reached explicit_diamond_increments labeledStep)

theorem explicit_clock_strict_for_labeled_diamond :
    StrictCausalClock (fun start finish => ∃ action, labeledStep action start finish) explicitClock := by
  intro start finish direct
  obtain ⟨action, edge⟩ := direct
  exact explicit_clock_strict edge

theorem diamond_incoming_lengths_bounded : IncomingPathLengthsBounded labeledStep :=
  incoming_path_lengths_bounded_of_strict_clock explicit_clock_strict_for_labeled_diamond

theorem diamond_longest_path_clock_strict :
    StrictCausalClock (fun start finish => ∃ action, labeledStep action start finish)
      (longestPathClock labeledStep diamond_incoming_lengths_bounded) :=
  longest_path_clock_strict labeledStep diamond_incoming_lengths_bounded

theorem diamond_longest_path_clock_eq_explicit (finish : Event) :
    longestPathClock labeledStep diamond_incoming_lengths_bounded finish = explicitClock finish := by
  apply le_antisymm
  · exact longest_path_clock_le labeledStep diamond_incoming_lengths_bounded
      explicit_clock_strict_for_labeled_diamond finish
  · obtain ⟨actions, path⟩ := every_diamond_event_reached finish
    have clockLength := unit_causal_clock_reaches_length explicit_diamond_increments path
    change explicitClock finish = 0 + actions.length at clockLength
    have incoming : IncomingPathLength labeledStep finish (explicitClock finish) :=
      ⟨Event.bottom, actions, path, by simpa using clockLength.symm⟩
    exact incoming_path_length_le_longest_path_clock labeledStep diamond_incoming_lengths_bounded incoming

theorem diamond_longest_path_clock_values :
    longestPathClock labeledStep diamond_incoming_lengths_bounded Event.bottom = 0 ∧
      longestPathClock labeledStep diamond_incoming_lengths_bounded Event.left = 1 ∧
      longestPathClock labeledStep diamond_incoming_lengths_bounded Event.right = 1 ∧
      longestPathClock labeledStep diamond_incoming_lengths_bounded Event.top = 2 := by
  simp [diamond_longest_path_clock_eq_explicit, explicitClock]

theorem diamond_longest_path_clock_improves_top :
    longestPathClock labeledStep diamond_incoming_lengths_bounded Event.top < causalPredecessorClock step Event.top := by
  rw [diamond_longest_path_clock_values.2.2.2, diamond_predecessor_clock_values.2.2.2]
  decide

end GCT.Examples.LongestPathClock
