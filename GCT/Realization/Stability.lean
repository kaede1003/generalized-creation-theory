namespace GCT.Realization

def HasGainBound (inputCost : Source → Source → Nat) (outputCost : Target → Target → Nat)
    (realize : Source → Target) (gain : Nat) : Prop :=
  ∀ first second, outputCost (realize first) (realize second) ≤ gain * inputCost first second

theorem joint_gain_iff (inputCost : Source → Source → Nat)
    (leftCost : Left → Left → Nat) (rightCost : Right → Right → Nat)
    (left : Source → Left) (right : Source → Right) (gain : Nat) :
    HasGainBound inputCost
      (fun first second : Left × Right => max (leftCost first.1 second.1) (rightCost first.2 second.2))
      (fun state => (left state, right state)) gain ↔
      HasGainBound inputCost leftCost left gain ∧ HasGainBound inputCost rightCost right gain := by
  constructor
  · intro joint
    exact ⟨fun first second => (Nat.max_le.1 (joint first second)).1,
      fun first second => (Nat.max_le.1 (joint first second)).2⟩
  · intro ⟨leftBound, rightBound⟩ first second
    exact Nat.max_le.2 ⟨leftBound first second, rightBound first second⟩

theorem gain_comp (inputCost : Source → Source → Nat) (middleCost : Middle → Middle → Nat)
    (outputCost : Target → Target → Nat) (first : Source → Middle) (second : Middle → Target)
    (innerGain outerGain : Nat) (innerBound : HasGainBound inputCost middleCost first innerGain)
    (outerBound : HasGainBound middleCost outputCost second outerGain) :
    HasGainBound inputCost outputCost (second ∘ first) (outerGain * innerGain) := by
  intro left right
  have scaled := Nat.mul_le_mul_left outerGain (innerBound left right)
  exact Nat.le_trans (outerBound (first left) (first right))
    (by simpa [Nat.mul_assoc] using scaled)

end GCT.Realization
