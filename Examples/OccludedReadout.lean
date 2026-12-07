namespace VerifiedIdent.Examples.OccludedReadout

abbrev Scene := Bool × Bool

def camera (scene : Scene) : Bool := scene.1

def auxiliary (bias : Bool) (scene : Scene) : Bool := (scene.1 ^^ scene.2) ^^ bias

def joint (bias : Bool) (scene : Scene) : Bool × Bool :=
  (camera scene, auxiliary bias scene)

def decode (bias : Bool) (reading : Bool × Bool) : Bool :=
  (reading.1 ^^ reading.2) ^^ bias

theorem calibrated_joint_recovers (bias : Bool) (scene : Scene) :
    decode bias (joint bias scene) = scene.2 := by
  rcases scene with ⟨visible, hidden⟩
  cases bias <;> cases visible <;> cases hidden <;> rfl

theorem camera_has_no_decoder : ¬ ∃ read : Bool → Bool, ∀ scene : Scene,
    read (camera scene) = scene.2 := by
  rintro ⟨read, correct⟩
  have impossible : false = true :=
    (correct (false, false)).symm.trans (correct (false, true))
  cases impossible

theorem auxiliary_has_no_decoder (bias : Bool) : ¬ ∃ read : Bool → Bool, ∀ scene : Scene,
    read (auxiliary bias scene) = scene.2 := by
  rintro ⟨read, correct⟩
  have impossible : false = true :=
    (correct (false, false)).symm.trans (correct (true, true))
  cases impossible

theorem bias_can_mimic_target (visible : Bool) :
    joint false (visible, false) = joint true (visible, true) := by
  cases visible <;> rfl

theorem unknown_bias_has_no_decoder : ¬ ∃ read : (Bool × Bool) → Bool,
    ∀ (bias : Bool) (scene : Scene), read (joint bias scene) = scene.2 := by
  rintro ⟨read, correct⟩
  have readingsAgree := congrArg read (bias_can_mimic_target false)
  have impossible : false = true :=
    (correct false (false, false)).symm.trans (readingsAgree.trans (correct true (false, true)))
  cases impossible

theorem reference_reads_bias (bias : Bool) : auxiliary bias (false, false) = bias := by
  cases bias <;> rfl

theorem stable_reference_recovers (bias : Bool) (scene : Scene) :
    decode (auxiliary bias (false, false)) (joint bias scene) = scene.2 := by
  rw [reference_reads_bias]
  exact calibrated_joint_recovers bias scene

theorem flipped_reference_reverses_target (bias : Bool) (scene : Scene) :
    decode (auxiliary (!bias) (false, false)) (joint bias scene) = !scene.2 := by
  rcases scene with ⟨visible, hidden⟩
  cases bias <;> cases visible <;> cases hidden <;> rfl

end VerifiedIdent.Examples.OccludedReadout
