import Lake
open Lake DSL

require aeneas from "aeneas"

package «frodo-ref»

@[default_target]
lean_lib «Spec»

@[default_target]
lean_lib «Code»

@[default_target]
lean_lib «Axioms»

@[default_target]
lean_lib «Properties»

lean_lib «SpecTests» where
  globs := #[.andSubmodules `SpecTests]

lean_exe FrodoKEMTests where
  root := `SpecTests.FrodoKEM.TestVectors
