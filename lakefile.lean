import Lake
open Lake DSL

package gell where
  leanOptions := #[ ⟨`pp.unicode.fun, true⟩ ]

@[default_target]
lean_lib GELL

-- Pinned to the Mathlib revision GELL is tested against (also in `lake-manifest.json`).
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "02a839bc624a28155c9f37ede1e7945c955633f4"

