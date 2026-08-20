import Lake
open Lake DSL

package tightnessRing where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]

@[default_target]
lean_lib TightnessRing

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "master"
