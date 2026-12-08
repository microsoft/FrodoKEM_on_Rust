/-
  Foundation for the standalone FrodoKEM implementation proof.

  This file is the bridge between the Aeneas-extracted Rust code in
  `Code/Funs.lean` and the
  IETF FrodoKEM spec in `Spec/FrodoKEM/Spec.lean`.  Every other proof
  file under `Properties/FrodoKEM/` builds on the conversion functions,
  well-formedness predicates, and bridge lemmas declared here.

  ## Layout

  Split into three sub-files that can compile in parallel; this file
  re-exports them so `import Properties.FrodoKEM.Basic` consumers
  don't need to change.

  * `Basic/Params.lean`       — Parameter-trait specialisations
    (`FrodoImpl`, `paramsToSpec`, the three `Frodo640/976/1344_wf`
    instances), length constants, irreducible-constant `_val` lemmas
    (`NBAR_val`, `BYTES_SEED_A_val`, `PK_LEN_val`, …), and the
    `frodokem.Params.*.spec` axioms.  **No Mathlib.**
  * `Basic/Conversions.lean`  — Coefficient / matrix bridges
    (`u16ToZq`, `toMatrixQ`, `MatrixU16`, `wfMatrixShape`), bit/bool
    conversions (`u8ToBits`, `bitsToU8`), and the `RandomTape` model
    matching deterministic tape model (§6.6 wrapper).
    **Imports `Mathlib.Data.ZMod.Basic`.**
  * `Basic/Bytes.lean`        — Byte bridges (`arrayToSpecBytes`,
    `sliceToSpecBytes`, `sliceWindowToSpecBytes`, plus the dual
    `bytesToU16LE` / `u16ToBytesLE` round-trip lemmas needed by
    `bytes_to_u16_le_into` / `u16_to_bytes_le_into`) plus generic
    loop helpers (`Vector_get_ofFn`, `List.forIn'_id_invariant`,
    `forIn'_getElem_indexed`).
    **No Mathlib.**

  New files that only need parameter metadata or byte bridges should
  import the relevant sub-file directly to avoid pulling in ZMod.

  ## Conventions

  * **No `sorry` in `def` bodies, ever.** Every bridge here has a
    concrete body; a `sorry`'d definition would make every dependent
    theorem vacuously true (see `aeneas-lean-core`, "Sorry'd definitions
    vs sorry'd theorems").
  * **Spec helpers only — no theorem statements about Rust functions.**
    Those live next to their proofs (`Matrix/`, `Encoding/`, …). The
    only theorems here are arithmetic identities about the bridge
    functions themselves, plus the constant `_val` lemmas.
  * **Naming.**  Implementation-side bridges are camelCase
    (`toMatrixQ`, `wfMatrixShape`); spec-side names are kept exactly
    as in `Spec.FrodoKEM` (`MatrixQ`, `Pack`, `Encode`, `KeyGen`,
    `Encapsulate`, `Decapsulate`).
-/
import Properties.FrodoKEM.Basic.Params
import Properties.FrodoKEM.Basic.Conversions
import Properties.FrodoKEM.Basic.Bytes
import Properties.FrodoKEM.Basic.CtHelpers
import Properties.FrodoKEM.Basic.FoldlHelpers
import Properties.FrodoKEM.Wipe
