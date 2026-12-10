import Lake
open Lake DSL

package registry_klein_gordon where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Registry» where
  srcDir := "."
