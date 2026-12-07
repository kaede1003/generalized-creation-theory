namespace VerifiedIdent

universe u v w

structure SourceModel (Raw : Type u) (Action : Type v) (Observation : Type w) where
  admissible : Raw → Prop
  act : Action → { state : Raw // admissible state } → { state : Raw // admissible state }
  observe : { state : Raw // admissible state } → Observation

abbrev SourceModel.State (model : SourceModel Raw Action Observation) :=
  { state : Raw // model.admissible state }

end VerifiedIdent
