import Lake
open Lake DSL

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.32.1"

package "flowa_architecture_proofs" where

@[default_target]
lean_lib QTDSLeanCore where
  roots := #[
    `Research.NoiseSelectedRectification.P1UniformlySeparatedCleanFibreClass
  ]
