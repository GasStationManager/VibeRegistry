import Lake
open Lake DSL

package registry_einstein_green_slice where
  leanOptions := #[âŸ¨`autoImplicit, falseâŸ©]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

@[default_target]
lean_lib Â«RegistryÂ» where
  srcDir := "."
