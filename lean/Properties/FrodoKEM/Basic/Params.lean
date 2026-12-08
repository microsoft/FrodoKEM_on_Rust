/-
  FrodoKEM parameter-set bridge — sub-file of `Properties/FrodoKEM/Basic`.

  Carries:
  * the `FrodoImpl` 3-way tag identifying which Rust struct
    (`Frodo640` / `Frodo976` / `Frodo1344`) backs a given proof, the
    `paramsToSpec : FrodoImpl → Spec.FrodoKEM.Params` mapping, and the
    `wfFrodoImpl` predicate;
  * per-impl `_val` lemmas for the irreducible direct constants
    (`Frodo640_N_val`, `Frodo640_LOGQ_val`, `Frodo640_BYTES_LENSEC_val`,
    …), registered in every solver attribute pack so callers don't need
    explicit `unfold`s;
  * `@[step]` theorems for the per-impl resolved trait-method
    calls (`PK_LEN`, `SK_LEN`, `CT_LEN`, `SS_LEN`, `PACKED_LEN`,
    `CT1_LEN`, `CT2_LEN`, `QMASK`), proved by unfolding the `_default`
    body and chaining the inner-constant `_val` lemmas;
  * `frodokem.NBAR_val` and `frodokem.BYTES_SEED_A_val` shared scalar
    lemmas.

  Imports no Mathlib — keep it that way so consumers that only need
  parameter metadata don't pay the ZMod load cost.

  ## Choice of representation: `FrodoImpl` enum vs `[Inst : frodokem.Params Self]`

  Rust models FrodoKEM parameter sets via a typeclass `frodokem::Params`
  with three concrete impls (`Frodo640`, `Frodo976`, `Frodo1344`).
  After Aeneas extraction the typeclass-polymorphic call
  `<P as Params>::PK_LEN` becomes a `(Inst : frodokem.Params Self) →
  Result Std.Usize` thunk that resolves *at extraction time* to the
  matching `Insts.FrodokemFrodokemParams.*` definition.

  We chose to **state every `@[step]` theorem against a concrete
  monomorphised call site** (e.g.
  `frodokem.Frodo640.Insts.FrodokemFrodokemParams.PK_LEN`) and to
  duplicate the three-instance boilerplate by hand, rather than
  parameterising over a hypothetical `class FrodoParamsWf Self` that
  pins every Rust constant to its spec image.  Rationale:
  * Step-spec resolution is purely syntactic — the parametric form
    requires an `instance` declaration to fire, but Aeneas's
    `step*` does not yet match through user typeclass coercions.
  * The three impls share the same trait *default* bodies, so the
    structural part of each per-impl theorem is identical and can be
    factored via a shared `_default.spec` lemma over a generic
    `frodokem.Params Self`.
  * The cost of three vs one entry-point spec is bounded (the proof
    has 3 top-level public APIs × 3 instances = 9 monomorphic specs)
    and the proofs delegate to a single shared inner proof.
-/
import Code
import Spec.FrodoKEM.Spec
import Properties.Bridges.EnumToBitVec

open Aeneas Aeneas.Std Result

namespace Properties.FrodoKEM

open Spec
open Spec.FrodoKEM
open frodokem

/-- Override `get_elem_tactic` so that `a[i]` auto-discharges bounds with
`agrind`.  Active inside `namespace Properties.FrodoKEM` and in any
file that does `open Properties.FrodoKEM`. -/
scoped macro_rules
  | `(tactic| get_elem_tactic) => `(tactic| agrind)

/- ## Top-level shared scalars -/

/-- `frodokem.NBAR = 8#usize`; irreducible in the extracted code so
register the `_val` lemma in every solver pack. -/
@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem NBAR_val : frodokem.NBAR.val = 8 := by
  unfold frodokem.NBAR; rfl

/-- `frodokem.BYTES_SEED_A = 16#usize`; matches `Spec.FrodoKEM.lenA / 8`. -/
@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem BYTES_SEED_A_val : frodokem.BYTES_SEED_A.val = 16 := by
  unfold frodokem.BYTES_SEED_A; rfl

/-! ### Matrix-loop block constants

The two matrix routines (`frodo_mul_add_as_plus_e`, `frodo_mul_add_sa_plus_e`)
each carry private `STRIPE` (and the `as` variant a `ROWS`) constant.
Same irreducibility trick; register them under every solver attribute. -/

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem frodo_mul_add_as_plus_e_ROWS_val :
    frodokem.frodo_mul_add_as_plus_e.ROWS.val = 4 := by
  unfold frodokem.frodo_mul_add_as_plus_e.ROWS; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem frodo_mul_add_as_plus_e_STRIPE_val :
    frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 8 := by
  unfold frodokem.frodo_mul_add_as_plus_e.STRIPE; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem frodo_mul_add_sa_plus_e_STRIPE_val :
    frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 8 := by
  unfold frodokem.frodo_mul_add_sa_plus_e.STRIPE; rfl

/-! ## Rust impl tag and spec mapping

The Rust trait `frodokem::Params` has three concrete impls.  We refer
to them via a 3-way `FrodoImpl` tag rather than the underlying empty
struct types (`frodokem.Frodo640`, …) because the Lean-side enum
is more convenient in `cases` analyses. -/

inductive FrodoImpl
  | Frodo640
  | Frodo976
  | Frodo1344
  deriving DecidableEq, Repr

namespace FrodoImpl

/-- Map a Rust impl tag to the spec-side `Params` triple. All three
fix `variant := .Standard` and `prg := .AES`; matrix `A` is sampled
with `aes128`. -/
@[reducible]
def toSpec : FrodoImpl → Spec.FrodoKEM.Params
  | .Frodo640  => ⟨.SL640,  .Standard, .AES⟩
  | .Frodo976  => ⟨.SL976,  .Standard, .AES⟩
  | .Frodo1344 => ⟨.SL1344, .Standard, .AES⟩

@[simp] theorem toSpec_640  : (Frodo640).toSpec  = ⟨.SL640,  .Standard, .AES⟩ := rfl
@[simp] theorem toSpec_976  : (Frodo976).toSpec  = ⟨.SL976,  .Standard, .AES⟩ := rfl
@[simp] theorem toSpec_1344 : (Frodo1344).toSpec = ⟨.SL1344, .Standard, .AES⟩ := rfl

/-- The Rust `Self` type for each parameter set. -/
@[reducible]
def Self : FrodoImpl → Type
  | .Frodo640  => frodokem.Frodo640
  | .Frodo976  => frodokem.Frodo976
  | .Frodo1344 => frodokem.Frodo1344

/-- The canonical Aeneas-extracted `frodokem.Params` instance for each
parameter set. -/
@[reducible]
noncomputable def Inst : (impl : FrodoImpl) → frodokem.Params impl.Self
  | .Frodo640  => frodokem.Frodo640.Insts.FrodokemFrodokemParams
  | .Frodo976  => frodokem.Frodo976.Insts.FrodokemFrodokemParams
  | .Frodo1344 => frodokem.Frodo1344.Insts.FrodokemFrodokemParams

end FrodoImpl

end Properties.FrodoKEM

/-! ## `Params` → Rust instance bridge

Map `Spec.FrodoKEM.Params` directly to the Aeneas-extracted Rust
type and typeclass instance via the security level.  This lets theorem
statements take `(p : Spec.FrodoKEM.Params)` and write `p.Inst` for
the Rust callee, eliminating `FrodoImpl` and `ParamsRefines` from
signatures. This mapping uses the Standard + AES parameter sets. -/

namespace Spec.FrodoKEM.SecurityLevel

/-- The Rust `Self` type for each security level. -/
@[reducible]
def RustSelf : Spec.FrodoKEM.SecurityLevel → Type
  | .SL640  => frodokem.frodokem.Frodo640
  | .SL976  => frodokem.frodokem.Frodo976
  | .SL1344 => frodokem.frodokem.Frodo1344

/-- The canonical Aeneas-extracted `frodokem.Params` instance for each
security level. -/
@[reducible]
noncomputable def Inst : (sl : Spec.FrodoKEM.SecurityLevel) → frodokem.frodokem.Params (RustSelf sl)
  | .SL640  => frodokem.frodokem.Frodo640.Insts.FrodokemFrodokemParams
  | .SL976  => frodokem.frodokem.Frodo976.Insts.FrodokemFrodokemParams
  | .SL1344 => frodokem.frodokem.Frodo1344.Insts.FrodokemFrodokemParams

end Spec.FrodoKEM.SecurityLevel

namespace Spec.FrodoKEM.Params

/-- Shorthand: `p.RustSelf = p.sl.RustSelf`. -/
@[reducible] def RustSelf (p : Spec.FrodoKEM.Params) : Type := p.sl.RustSelf

/-- Shorthand: `p.Inst = p.sl.Inst`. -/
@[reducible] noncomputable def Inst (p : Spec.FrodoKEM.Params) :
    frodokem.frodokem.Params p.RustSelf := p.sl.Inst

end Spec.FrodoKEM.Params

namespace Properties.FrodoKEM

open Spec
open Spec.FrodoKEM
open frodokem

/-! ## Per-impl direct-constant `_val` lemmas

Each `frodokem.FrodoNNN.Insts.FrodokemFrodokemParams.X` constant is
declared `@[global_simps, irreducible]` in `Code/Funs.lean` (so that
constant references in the extracted code stay opaque under whnf —
see `aeneas-lean-core` "Extracted Rust constants are irreducible").
We register the `_val` lemma per impl so every solver — `agrind`,
`grind`, `bvify`, `scalar_tac` — can reduce it on demand. -/

/-! ### Frodo640 -/

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo640_N_val :
    frodokem.Frodo640.Insts.FrodokemFrodokemParams.N.val = 640 := by
  unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.N; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo640_LOGQ_val :
    frodokem.Frodo640.Insts.FrodokemFrodokemParams.LOGQ.val = 15 := by
  unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.LOGQ; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo640_BYTES_LENSEC_val :
    frodokem.Frodo640.Insts.FrodokemFrodokemParams.BYTES_LENSEC.val = 16 := by
  unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.BYTES_LENSEC; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo640_BYTES_SALT_val :
    frodokem.Frodo640.Insts.FrodokemFrodokemParams.BYTES_SALT.val = 32 := by
  unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.BYTES_SALT; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo640_BYTES_SEED_SE_val :
    frodokem.Frodo640.Insts.FrodokemFrodokemParams.BYTES_SEED_SE.val = 32 := by
  unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.BYTES_SEED_SE; rfl

/-! ### Frodo976 -/

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo976_N_val :
    frodokem.Frodo976.Insts.FrodokemFrodokemParams.N.val = 976 := by
  unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.N; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo976_LOGQ_val :
    frodokem.Frodo976.Insts.FrodokemFrodokemParams.LOGQ.val = 16 := by
  unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.LOGQ; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo976_BYTES_LENSEC_val :
    frodokem.Frodo976.Insts.FrodokemFrodokemParams.BYTES_LENSEC.val = 24 := by
  unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.BYTES_LENSEC; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo976_BYTES_SALT_val :
    frodokem.Frodo976.Insts.FrodokemFrodokemParams.BYTES_SALT.val = 48 := by
  unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.BYTES_SALT; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo976_BYTES_SEED_SE_val :
    frodokem.Frodo976.Insts.FrodokemFrodokemParams.BYTES_SEED_SE.val = 48 := by
  unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.BYTES_SEED_SE; rfl

/-! ### Frodo1344 -/

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo1344_N_val :
    frodokem.Frodo1344.Insts.FrodokemFrodokemParams.N.val = 1344 := by
  unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.N; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo1344_LOGQ_val :
    frodokem.Frodo1344.Insts.FrodokemFrodokemParams.LOGQ.val = 16 := by
  unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.LOGQ; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo1344_BYTES_LENSEC_val :
    frodokem.Frodo1344.Insts.FrodokemFrodokemParams.BYTES_LENSEC.val = 32 := by
  unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.BYTES_LENSEC; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo1344_BYTES_SALT_val :
    frodokem.Frodo1344.Insts.FrodokemFrodokemParams.BYTES_SALT.val = 64 := by
  unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.BYTES_SALT; rfl

@[simp, scalar_tac_simps, agrind =, grind =, bvify]
theorem Frodo1344_BYTES_SEED_SE_val :
    frodokem.Frodo1344.Insts.FrodokemFrodokemParams.BYTES_SEED_SE.val = 64 := by
  unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.BYTES_SEED_SE; rfl

/-! ## Bound facts on spec lengths

Closed-form bounds used as side conditions in the matrix and encoding
files indexing into the fixed-size buffers.  Registered as `@[grind .]`
so that `get_elem_tactic := grind` can discharge them automatically. -/

@[grind .]
theorem n_pos (p : Spec.FrodoKEM.Params) : 0 < Spec.FrodoKEM.n p.sl := by
  cases p.sl <;> decide

@[grind .]
theorem n_le_1344 (p : Spec.FrodoKEM.Params) : Spec.FrodoKEM.n p.sl ≤ 1344 := by
  cases p.sl <;> decide

@[grind .]
theorem D_pos (p : Spec.FrodoKEM.Params) : 0 < Spec.FrodoKEM.D p.sl := by
  cases p.sl <;> decide

@[grind .]
theorem D_le_16 (p : Spec.FrodoKEM.Params) : Spec.FrodoKEM.D p.sl ≤ 16 := by
  cases p.sl <;> decide

theorem nbar_eq_8 : Spec.FrodoKEM.nbar = 8 := rfl

/- ## Trait-default `_default.spec` step axioms

The trait defaults `frodokem.Params.{PACKED_LEN, PK_LEN, SK_LEN,
CT1_LEN, CT2_LEN, CT_LEN, SS_LEN, QMASK}.default` are monadic over
`Result Std.Usize`/`Result Std.U16` and compose inner trait-method
calls.  When the call site has resolved `Inst` to one of the three
concrete `Insts.FrodokemFrodokemParams`, the result is a fixed number;
we state the `.spec` for the resolved call so that callers' `step*`
fires automatically without unfolding through the default body.

Each theorem unfolds `_default` and chains the per-impl `_val` lemmas
above.

An enum-dispatched implementation could share one theorem across parameter
sets. FrodoKEM uses compile-time trait dispatch, so the per-implementation
boilerplate is unavoidable. -/

/-- **Resolved `PK_LEN` for `Frodo640`** = `16 + 640·8·15/8 = 9616`.
Computed via the trait default `Params.PK_LEN.default = BYTES_SEED_A +
PACKED_LEN`, where `PACKED_LEN = N·NBAR·LOGQ/8 = 9600`.

Informal proof.  `unfold frodokem.Params.PK_LEN.default
frodokem.Params.PACKED_LEN.default`; `step*` consumes each inner
`Inst.N` / `Inst.LOGQ` / `frodokem.NBAR` / arithmetic; `simp` closes
on `Frodo640_N_val`, `Frodo640_LOGQ_val`, `NBAR_val`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.PK_LEN.spec :
    frodokem.Params.PK_LEN.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = pkLen .SL640 ⦄ := by
  simp only [frodokem.Params.PK_LEN.default]; step*

/-- **Resolved `SK_LEN` for `Frodo640`** = `16 + 9616 + 10240 + 16 = 19888`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.SK_LEN.spec :
    frodokem.Params.SK_LEN.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = skLen (FrodoImpl.toSpec .Frodo640) ⦄ := by
  simp only [frodokem.Params.SK_LEN.default]; step*

/-- **Resolved `CT_LEN` for `Frodo640`** = `CT1_LEN + CT2_LEN + BYTES_SALT
                                          = 9600 + 120 + 32 = 9752`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.CT_LEN.spec :
    frodokem.Params.CT_LEN.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = ctLen (FrodoImpl.toSpec .Frodo640) ⦄ := by
  simp only [frodokem.Params.CT_LEN.default]; step*

/-- **Resolved `SS_LEN` for `Frodo640`** = `BYTES_LENSEC = 16`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.SS_LEN.spec :
    frodokem.Params.SS_LEN.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = ssLen .SL640 ⦄ := by
  simp only [frodokem.Params.SS_LEN.default]; step*

/-- **Resolved `PACKED_LEN` for `Frodo640`** = `N·NBAR·LOGQ/8 = 9600` =
`bLen .SL640`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.PACKED_LEN.spec :
    frodokem.Params.PACKED_LEN.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = bLen .SL640 ⦄ := by
  simp only [frodokem.Params.PACKED_LEN.default]; step*

/-- **Resolved `CT1_LEN` for `Frodo640`** = `PACKED_LEN = 9600` =
`c1Len .SL640`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.CT1_LEN.spec :
    frodokem.Params.CT1_LEN.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = c1Len .SL640 ⦄ := by
  simp only [frodokem.Params.CT1_LEN.default]; step*

/-- **Resolved `CT2_LEN` for `Frodo640`** = `NBAR·NBAR·LOGQ/8 = 120` =
`c2Len .SL640`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.CT2_LEN.spec :
    frodokem.Params.CT2_LEN.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = c2Len .SL640 ⦄ := by
  simp only [frodokem.Params.CT2_LEN.default]; step*

/-- **Resolved `QMASK` for `Frodo640`** = `2^15 - 1 = 0x7FFF`. -/
@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.QMASK.spec :
    frodokem.Params.QMASK.default frodokem.Frodo640.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.U16) => r.val = 2 ^ Spec.FrodoKEM.D .SL640 - 1 ⦄ := by
  simp only [frodokem.Params.QMASK.default]; step*

/-! ### Frodo976 trait-default specs -/

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.PK_LEN.spec :
    frodokem.Params.PK_LEN.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = pkLen .SL976 ⦄ := by
  simp only [frodokem.Params.PK_LEN.default]; step*

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.SK_LEN.spec :
    frodokem.Params.SK_LEN.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = skLen (FrodoImpl.toSpec .Frodo976) ⦄ := by
  simp only [frodokem.Params.SK_LEN.default]; step*

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.CT_LEN.spec :
    frodokem.Params.CT_LEN.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = ctLen (FrodoImpl.toSpec .Frodo976) ⦄ := by
  simp only [frodokem.Params.CT_LEN.default]; step*

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.SS_LEN.spec :
    frodokem.Params.SS_LEN.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = ssLen .SL976 ⦄ := by
  simp only [frodokem.Params.SS_LEN.default]; step*

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.PACKED_LEN.spec :
    frodokem.Params.PACKED_LEN.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = bLen .SL976 ⦄ := by
  simp only [frodokem.Params.PACKED_LEN.default]; step*

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.CT1_LEN.spec :
    frodokem.Params.CT1_LEN.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = c1Len .SL976 ⦄ := by
  simp only [frodokem.Params.CT1_LEN.default]; step*

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.CT2_LEN.spec :
    frodokem.Params.CT2_LEN.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = c2Len .SL976 ⦄ := by
  simp only [frodokem.Params.CT2_LEN.default]; step*

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.QMASK.spec :
    frodokem.Params.QMASK.default frodokem.Frodo976.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.U16) => r.val = 2 ^ Spec.FrodoKEM.D .SL976 - 1 ⦄ := by
  simp only [frodokem.Params.QMASK.default]; step*

/-! ### Frodo1344 trait-default specs -/

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.PK_LEN.spec :
    frodokem.Params.PK_LEN.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = pkLen .SL1344 ⦄ := by
  simp only [frodokem.Params.PK_LEN.default]; step*

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.SK_LEN.spec :
    frodokem.Params.SK_LEN.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = skLen (FrodoImpl.toSpec .Frodo1344) ⦄ := by
  simp only [frodokem.Params.SK_LEN.default]; step*

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.CT_LEN.spec :
    frodokem.Params.CT_LEN.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = ctLen (FrodoImpl.toSpec .Frodo1344) ⦄ := by
  simp only [frodokem.Params.CT_LEN.default]; step*

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.SS_LEN.spec :
    frodokem.Params.SS_LEN.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = ssLen .SL1344 ⦄ := by
  simp only [frodokem.Params.SS_LEN.default]; step*

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.PACKED_LEN.spec :
    frodokem.Params.PACKED_LEN.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = bLen .SL1344 ⦄ := by
  simp only [frodokem.Params.PACKED_LEN.default]; step*

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.CT1_LEN.spec :
    frodokem.Params.CT1_LEN.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = c1Len .SL1344 ⦄ := by
  simp only [frodokem.Params.CT1_LEN.default]; step*

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.CT2_LEN.spec :
    frodokem.Params.CT2_LEN.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.Usize) => r.val = c2Len .SL1344 ⦄ := by
  simp only [frodokem.Params.CT2_LEN.default]; step*

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.QMASK.spec :
    frodokem.Params.QMASK.default frodokem.Frodo1344.Insts.FrodokemFrodokemParams
      ⦃ (r : Std.U16) => r.val = 2 ^ Spec.FrodoKEM.D .SL1344 - 1 ⦄ := by
  simp only [frodokem.Params.QMASK.default]; step*

/-! ## `ParamsRefines` — runtime/spec parameter bridge

Bridge predicate consumed by every top-level FC spec.  Pins the
runtime instance `Inst` AND the spec parameter record `p` to one
of the three canonical Aeneas-shipped implementations
(`Frodo640/976/1344.Insts.FrodokemFrodokemParams`) in a single
3-way disjunction — so that `Inst.PK_LEN` (etc.) cannot be reduced
against an inconsistent `(Inst, p)` pair.

**Soundness rationale.**  The disjunctive `refines` field forces
`Inst` and `p` to be picked together.  This was previously split
into two independent conjuncts (`toSpec_eq` + `inst_canonical`),
which admitted an unsound combination like
`(Inst = Frodo640, p = Frodo976.toSpec)`, blocking every
parametric `Inst.X.spec` wrapper.

`HEq` (not `Eq`) is mandatory because each canonical instance
has a different `Self` head (`frodokem.Frodo640` /
`Frodo976` / `Frodo1344` — all definitionally `Unit`, but
typeclass resolution treats them as distinct).

Backward-compat field projections `.toSpec_eq` and
`.inst_canonical` are derived from `refines` for existing
documentation references. -/
/-- Bridge predicate linking an Aeneas-extracted `frodokem.Params` typeclass
    instance to its spec-side `Spec.FrodoKEM.Params` value.

    Inductive 3-way constructor: each constructor pins both `Self` (the Rust
    instance type) and `p` (the spec parameter record) to one of the three
    canonical FIPS-203 parameter sets simultaneously, so that downstream
    parametric `@[step]` wrappers can dispatch by `cases h_inst`. -/
inductive ParamsRefines : ∀ {Self : Type}, frodokem.Params Self → Spec.FrodoKEM.Params → Prop where
  | r640  : ParamsRefines frodokem.Frodo640.Insts.FrodokemFrodokemParams  (FrodoImpl.toSpec .Frodo640)
  | r976  : ParamsRefines frodokem.Frodo976.Insts.FrodokemFrodokemParams  (FrodoImpl.toSpec .Frodo976)
  | r1344 : ParamsRefines frodokem.Frodo1344.Insts.FrodokemFrodokemParams (FrodoImpl.toSpec .Frodo1344)

namespace ParamsRefines

/-- Backward-compat: there exists a `FrodoImpl` value matching `p`. -/
theorem toSpec_eq {Self : Type} {Inst : frodokem.Params Self}
    {p : Spec.FrodoKEM.Params} (h : ParamsRefines Inst p) :
    ∃ impl : FrodoImpl, impl.toSpec = p := by
  cases h
  · exact ⟨.Frodo640,  rfl⟩
  · exact ⟨.Frodo976,  rfl⟩
  · exact ⟨.Frodo1344, rfl⟩

end ParamsRefines

/-- Every `FrodoImpl` tag yields a valid `ParamsRefines` witness between
its `Inst` and `toSpec` projections. -/
theorem FrodoImpl.paramsRefines (impl : FrodoImpl) :
    ParamsRefines impl.Inst impl.toSpec := by
  cases impl
  · exact .r640
  · exact .r976
  · exact .r1344

end Properties.FrodoKEM

namespace Spec.FrodoKEM.SecurityLevel
open Properties.FrodoKEM

/-- Bridge: the canonical `(Standard, AES)` `Spec.FrodoKEM.Params` for a
security level — matches `FrodoImpl.toSpec` and is the only shape on
which `ParamsRefines _ _` holds. -/
@[reducible]
def canonical (sl : Spec.FrodoKEM.SecurityLevel) : Spec.FrodoKEM.Params :=
  ⟨sl, .Standard, .AES⟩

/-- Bridge: every security level has a canonical `ParamsRefines` witness
against its `canonical` `Params`. Used to discharge legacy `ParamsRefines`
arguments to private `spec_gen` helpers from Track A wrappers. -/
theorem canonicalRefines (sl : Spec.FrodoKEM.SecurityLevel) :
    ParamsRefines sl.Inst sl.canonical := by
  cases sl
  · exact .r640
  · exact .r976
  · exact .r1344

end Spec.FrodoKEM.SecurityLevel
