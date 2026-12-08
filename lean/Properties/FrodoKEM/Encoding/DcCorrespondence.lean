/-
Copyright (c) 2025 FrodoKEM proof contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import Properties.FrodoKEM.Basic

/-! # `dc` correspondence (impl ↔ spec)

  Proves that the Nat-level implementation arithmetic
  `((x &&& QMASK) + rounding) % 2^16 / 2^shift &&& mask`
  matches `Spec.FrodoKEM.dc` for every `U16` input.

  The proof uses `native_decide` over all `2^16 = 65536` U16 values per
  security level. To avoid stack overflow from a single huge
  `native_decide`, the domain is split into `256 × 256` chunks. -/

open Aeneas Aeneas.Std
open Spec
open Spec.FrodoKEM

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/-- The Nat-level implementation of `dc`: mimics the Rust code's arithmetic
chain `((x &&& QMASK) + rounding) % 2^16 / 2^shift &&& mask`. -/
def implDcNat (sl : SecurityLevel) (x : ℕ) : ℕ :=
  let qmask    := 2 ^ D sl - 1
  let rounding := 2 ^ (D sl - B sl - 1)
  let shift    := D sl - B sl
  let mask     := 2 ^ B sl - 1
  let x_val    := x &&& qmask
  let y_val    := (x_val + rounding) % 2 ^ 16
  let z_val    := y_val / 2 ^ shift
  z_val &&& mask

/-- Computable form of the spec-level `dc`, taking a `ℕ` and casting to
`ZMod (q sl)`.  Used so `native_decide` can evaluate the spec without
opening `ZMod` lemmas at type-checking time. -/
def specDcComputable (sl : SecurityLevel) (x : ℕ) : ℕ :=
  dc sl ((x : ZMod (q sl)))

/-! ### Chunked `native_decide` over the U16 domain

A single `native_decide` over `2^16 = 65536` values overflows the kernel
stack on Linux with the default `ulimit -s`.  We split into 256 chunks
of 256 values each. -/

@[reducible] private def dc_eq_chunk (sl : SecurityLevel) (base : ℕ) : Prop :=
  ∀ x : Fin 256, implDcNat sl (base + x.val) = specDcComputable sl (base + x.val)

@[reducible] private def dc_eq_all_chunks (sl : SecurityLevel) (n : ℕ) : Prop :=
  ∀ k : Fin n, dc_eq_chunk sl (k.val * 256)

private theorem dc_640_chunks : dc_eq_all_chunks .SL640 256 := by native_decide

private theorem dc_976_chunks : dc_eq_all_chunks .SL976 256 := by native_decide

private theorem dc_1344_chunks : dc_eq_all_chunks .SL1344 256 := by native_decide

/-- **DC correspondence**: for every security level and every `x < 2^16`,
the implementation arithmetic chain equals the spec-level `dc` (read out
as a `ℕ` via `.val`).  Proof: case-split on `sl`, then case-split on
`(x / 256, x % 256)` and apply the corresponding chunked `native_decide`
lemma. -/
theorem dc_nat_eq (sl : SecurityLevel) (x : ℕ) (hx : x < 2 ^ 16) :
    implDcNat sl x = specDcComputable sl x := by
  have hk : x / 256 < 256 := by omega
  have hr : x % 256 < 256 := Nat.mod_lt _ (by omega)
  have hx_eq : x = (x / 256) * 256 + x % 256 := by omega
  rw [hx_eq]
  cases sl
  · exact dc_640_chunks ⟨x / 256, hk⟩ ⟨x % 256, hr⟩
  · exact dc_976_chunks ⟨x / 256, hk⟩ ⟨x % 256, hr⟩
  · exact dc_1344_chunks ⟨x / 256, hk⟩ ⟨x % 256, hr⟩

end Properties.FrodoKEM
