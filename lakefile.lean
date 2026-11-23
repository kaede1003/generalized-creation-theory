import Lake
open Lake DSL

package gct where
  leanOptions := #[⟨`warningAsError, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target]
lean_lib GCT where
  globs := #[.andSubmodules `GCT]

@[default_target]
lean_lib Examples where
  globs := #[.andSubmodules `Examples]
