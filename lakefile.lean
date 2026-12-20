import Lake
open Lake DSL

package aguilar_r5 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.20.0"

@[default_target]
lean_lib Aguilar where
  globs := #[.andSubmodules `Aguilar]

lean_lib Verify
