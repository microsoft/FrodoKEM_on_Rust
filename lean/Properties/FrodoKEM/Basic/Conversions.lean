/-
  FrodoKEM coefficient/matrix bridges — sub-file of
  `Properties/FrodoKEM/Basic`.

  Carries:
  * `u16ToZq` — narrow a runtime `U16` to a spec coefficient in
    `ZMod (q sl)` (the spec keeps the canonical representative in
    `{0, …, 2^D - 1}`; the Rust code retains the upper bits which are
    ignored except in `frodo_pack` where `QMASK` truncates them).
  * `MatrixU16 r c` — the implementation-side matrix type (a flattened
    `r × c` row-major `Vector U16 (r*c)`), with `toMatrixQ` and
    `wfMatrixShape` lemmas needed by every spec referencing
    `Spec.FrodoKEM.MatrixQ`.
  * `RandomTape` — a deterministic model of the OS random byte stream
    (`ℕ → Byte` with chunked `readBytes`), reused by the §6.6
    convenience-wrapper FCs (`frodokem_keygen.spec`,
    `frodokem_encaps.spec`).  Lives here (not in `Spec/`) because
    `Spec/FrodoKEM/Spec.lean` is immutable per AGENT.md §6.4 and the
    spec exposes the deterministic `KeyGen`/`Encapsulate` instead.

  Imports `Mathlib.Data.ZMod.Basic` for the `ZMod`-valued bridges.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Properties.FrodoKEM.Basic.Params
import Properties.FrodoKEM.Basic.FoldlHelpers
import Properties.FrodoKEM.Basic.Bytes
import Spec.AES.ArrayBridge
import Spec.AES.Spec

open Aeneas Aeneas.Std Result

namespace Properties.FrodoKEM

open Spec
open Spec.FrodoKEM
open frodokem

/- Layer constants (`pkLen`, `skLen`, `n`, `nbar`, …) — register with all
solver attributes so `agrind` / `grind` / `scalar_tac` can unfold + case-split
on `sl` automatically, eliminating manual `cases h : p.sl <;> simp only [...] <;>
scalar_tac` cdot blocks in top-level `KeyGen` / `Encaps` / `Decaps` proofs.

`lenSE`/`lensalt` are excluded — they take a parametric `PRG` instance, so
equation theorems can't be generated for `grind =`/`agrind =`. -/
attribute [scalar_tac_simps, agrind =, grind =]
  Spec.FrodoKEM.n Spec.FrodoKEM.nbar Spec.FrodoKEM.B Spec.FrodoKEM.D Spec.FrodoKEM.q
  Spec.FrodoKEM.lensec Spec.FrodoKEM.lenA
  Spec.FrodoKEM.bLen Spec.FrodoKEM.pkLen Spec.FrodoKEM.stLen Spec.FrodoKEM.skLen
  Spec.FrodoKEM.c1Len Spec.FrodoKEM.c2Len Spec.FrodoKEM.ctLen Spec.FrodoKEM.ssLen

open Spec
open Spec.FrodoKEM
open frodokem

/- ## Coefficient bridges

The Rust code carries `U16` values throughout.  The spec works with
`ZMod (q sl) = ZMod (2 ^ D sl)`.  Since `D sl ≤ 16`, every `U16` maps
to a valid coefficient by reduction modulo `2 ^ D sl` (equivalently,
masking with `QMASK`).
-/

/-- Bridge a runtime `U16` to a `ZMod (q sl)` coefficient.  Used as
the per-cell case of `toMatrixQ`. -/
def u16ToZq (sl : SecurityLevel) (x : U16) : ZMod (q sl) :=
  ZMod.cast (n := UInt16.size) x.val

@[simp] theorem u16ToZq_zero (sl : SecurityLevel) :
    u16ToZq sl 0#u16 = 0 := by
  cases sl <;> (unfold u16ToZq; decide)

/-- Bit-level bridge: bit `i` of `(u16ToZq sl x).val` agrees with bit `i` of `x.bv`
for `i < D sl`. Used by Pack/Unpack/Decode2 to relate the spec's bit-string
representation to the runtime `U16` representation. -/
theorem u16ToZq_testBit (sl : SecurityLevel) (x : Std.U16) (i : ℕ) (hi : i < D sl) :
    Nat.testBit (u16ToZq sl x).val i = x.bv.getLsbD i := by
  unfold u16ToZq
  cases sl <;> ·
    simp [D, q, ZMod.cast, ZMod.val_natCast]
    show Nat.testBit _ i = _
    first
    | (rw [show (32768 : ℕ) = 2^15 from rfl, Nat.testBit_mod_two_pow]; simp [hi]; rfl)
    | (simp [BitVec.getLsbD])

/-! ## `u16ToZq` as a sum of low bits

For Pack/Unpack proofs we need to relate `u16ToZq sl x` to a `Finset.sum`
of the low `D sl` bits of `x.bv`.  Two helpers, then the bridge. -/

/-- Binary expansion: `Nat.ofBits` equals a `Finset.range` sum of bit × 2^k.
    Proved by induction on `n` using `Nat.ofBits_succ` and `Finset.sum_range_succ'`.
    Lifted from Son's `PackUnpack.lean` L1995-2007. -/
private theorem ofBits_eq_sum_range : ∀ (n : Nat) (f : Nat → Bool),
    Nat.ofBits (n := n) (fun (i : Fin n) => f i) = ∑ k ∈ Finset.range n, (f k).toNat * 2 ^ k := by
  intro n; induction n with
  | zero => intro f; simp [Nat.ofBits_zero]
  | succ n ih =>
    intro f
    rw [Nat.ofBits_succ, Finset.sum_range_succ']
    have hob : Nat.ofBits ((fun (i : Fin (n + 1)) => f ↑i) ∘ Fin.succ) =
               Nat.ofBits (n := n) (fun (i : Fin n) => f (↑i + 1)) := by congr 1
    rw [hob, ih (fun i => f (i + 1))]
    congr 1
    · rw [Finset.mul_sum]; congr 1; ext k; ring
    · simp

/-- `u16ToZq sl x = ∑_{k < D sl} (x.bv.getLsbD k).toNat * 2^k` in `ZMod (q sl)`.
    Bridge between the `ZMod`-level cast view of `u16ToZq` and the bit-level
    decomposition needed by Pack/Unpack/Decode2. -/
theorem u16ToZq_as_low_bits (sl : SecurityLevel) (x : U16) :
    u16ToZq sl x = ∑ k : Fin (D sl),
      ((x.bv.getLsbD k.val).toNat : ZMod (q sl)) *
      ((2 ^ k.val : ℕ) : ZMod (q sl)) := by
  /- Strategy: u16ToZq sl x = (x.val : ZMod (q sl)) (this is the cast), and
     q sl = 2^D sl ≤ UInt16.size, so the cast does mod 2^D sl.  Then apply
     Nat.ofBits_testBit + ofBits_eq_sum_range. -/
  have h_nat_cast : u16ToZq sl x = ((x.val : ℕ) : ZMod (q sl)) := by
    unfold u16ToZq
    cases sl <;> (simp [q, ZMod.cast, ZMod.val_natCast])
  rw [h_nat_cast]
  /- Replace x.val with x.val % 2^(D sl) (true since x.val < 2^16 and D sl ≤ 16). -/
  have h_modeq : (x.val : ZMod (q sl)) = ((x.val % 2 ^ D sl : ℕ) : ZMod (q sl)) := by
    cases sl <;> simp [q, D]
  rw [h_modeq]
  /- Apply ofBits_testBit to express x.val % 2^D as Nat.ofBits, then unfold to sum. -/
  rw [← Nat.ofBits_testBit x.val (D sl), ofBits_eq_sum_range]
  simp only [show ∀ k, x.val.testBit k = x.bv.getLsbD k from fun k => by simp [BitVec.getLsbD]]
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  symm; rw [Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]

/-! ## Matrix bridges

`MatrixU16 r c` is the row-major flattened representation of an
`r × c` `U16` matrix, as it appears in the Rust code as `&[u16]` of
length `r * c`.  We index via `M[i * c + j]`.

`toMatrixQ` lifts to `Spec.FrodoKEM.MatrixQ r c (q sl)` via
`u16ToZq` per cell. -/

abbrev MatrixU16 (r c : ℕ) := Vector U16 (r * c)

/-- Convert a flattened `MatrixU16 r c` to the spec's
`MatrixQ r c (q sl)`.  Row-major. -/
def toMatrixQ {r c : ℕ} (sl : SecurityLevel) (M : MatrixU16 r c) :
    Spec.FrodoKEM.MatrixQ r c (q sl) :=
  Vector.ofFn (n := r) fun i =>
    Vector.ofFn (n := c) fun j =>
      u16ToZq sl (M[i.val * c + j.val]'(by
        have hi : i.val < r := i.isLt
        have hj : j.val < c := j.isLt
        exact Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ hi hj))

/-- A `Slice U16` is a well-formed matrix of shape `r × c` iff its
length is exactly `r * c`.  Used in every matrix-function spec
(precondition: slice has the right size). -/
abbrev wfMatrixShape (s : Slice U16) (r c : ℕ) : Prop := s.length = r * c

/-- Reinterpret a length-checked slice as a `MatrixU16`. -/
def sliceToMatrixU16 {r c : ℕ} (s : Slice U16)
    (h : wfMatrixShape s r c) : MatrixU16 r c :=
  Vector.cast h ⟨s.val.toArray, by simp⟩

/-! ## Per-cell access lemmas (will be needed by every matrix proof) -/

theorem toMatrixQ_getElem {r c : ℕ} (sl : SecurityLevel)
    (M : MatrixU16 r c) (i : ℕ) (j : ℕ) (hi : i < r) (hj : j < c) :
    ((toMatrixQ sl M)[i]'hi)[j]'hj =
      u16ToZq sl (M[i * c + j]'(by
        exact Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ hi hj)) := by
  unfold toMatrixQ
  simp [Vector.getElem_ofFn]

/-- `sliceToMatrixU16` indexed by `k < r*c` is `s.val[k]`. -/
theorem sliceToMatrixU16_getElem {r c : ℕ} (s : Slice U16)
    (h : wfMatrixShape s r c) (k : ℕ) (hk : k < r * c) :
    (sliceToMatrixU16 s h)[k]'hk = s.val[k]'(by show k < s.length; rw [h]; exact hk) := by
  simp [sliceToMatrixU16]

/-- One-step `Slice U16 → MatrixQ r c (q sl)` conversion (Son-style):
combines the `sliceToMatrixU16` reshape with the per-cell `u16ToZq`. -/
def Slice.toMatrix
    (sl : SecurityLevel) {r c : ℕ} (s : Aeneas.Std.Slice U16)
    (h : wfMatrixShape s r c) : Spec.FrodoKEM.MatrixQ r c (q sl) :=
  toMatrixQ sl (sliceToMatrixU16 s h)

@[simp] theorem Slice.toMatrix_eq
    (sl : SecurityLevel) {r c : ℕ} (s : Aeneas.Std.Slice U16)
    (h : wfMatrixShape s r c) :
    Slice.toMatrix sl s h = toMatrixQ sl (sliceToMatrixU16 s h) := rfl

/-- Pointwise unfolding of `MatrixQ` addition. -/
theorem MatrixQ_add_getElem {r c q : ℕ} (A B : Spec.FrodoKEM.MatrixQ r c q)
    (i : ℕ) (j : ℕ) (hi : i < r) (hj : j < c) :
    ((A + B)[i]'hi)[j]'hj = (A[i]'hi)[j]'hj + (B[i]'hi)[j]'hj := by
  show (Vector.ofFn (fun i => Vector.ofFn fun j => A[i][j] + B[i][j]))[i][j] = _
  simp [Vector.getElem_ofFn]

/-- Pointwise unfolding of `MatrixQ` subtraction. -/
theorem MatrixQ_sub_getElem {r c q : ℕ} (A B : Spec.FrodoKEM.MatrixQ r c q)
    (i : ℕ) (j : ℕ) (hi : i < r) (hj : j < c) :
    ((A - B)[i]'hi)[j]'hj = (A[i]'hi)[j]'hj - (B[i]'hi)[j]'hj := by
  show (Vector.ofFn (fun i => Vector.ofFn fun j => A[i][j] - B[i][j]))[i][j] = _
  simp [Vector.getElem_ofFn]

/-- Pointwise unfolding of `MatrixQ` multiplication. The sum is over `Fin c`,
which matches the spec's `MatrixQ.mul` definition. -/
theorem MatrixQ_mul_getElem {r c c2 q : ℕ}
    (A : Spec.FrodoKEM.MatrixQ r c q) (B : Spec.FrodoKEM.MatrixQ c c2 q)
    (i : ℕ) (j : ℕ) (hi : i < r) (hj : j < c2) :
    ((A * B)[i]'hi)[j]'hj =
      ∑ k : Fin c, (A[i]'hi)[k] * (B[k.val]'k.isLt)[j]'hj := by
  show ((Spec.FrodoKEM.MatrixQ.mul A B)[i]'hi)[j]'hj = _
  unfold Spec.FrodoKEM.MatrixQ.mul
  simp [Vector.getElem_ofFn]

/-- Pointwise unfolding of `MatrixQ` transpose. -/
theorem MatrixQ_transpose_getElem {r c q : ℕ}
    (A : Spec.FrodoKEM.MatrixQ r c q)
    (j : ℕ) (i : ℕ) (hj : j < c) (hi : i < r) :
    ((Aᵀ)[j]'hj)[i]'hi = (A[i]'hi)[j]'hj := by
  show ((Spec.FrodoKEM.MatrixQ.transpose A)[j]'hj)[i]'hi = _
  unfold Spec.FrodoKEM.MatrixQ.transpose
  simp [Vector.getElem_ofFn]

/-! ## Matrix-level FC bridges for in-place pointwise operations

`frodo_add` / `frodo_sub` both fit the pattern: after the inner loop,
each cell `k = i*c+j` of the output is the per-cell U16 image of an
op on the inputs. These two lemmas package the per-cell → matrix-level
FC reduction so the wrapper proofs are 3-line `step` glue. -/

/-- Matrix-level bridge for `frodo_add`-style loops. -/
theorem toMatrixQ_add_of_visit (sl : SecurityLevel)
    {r c : ℕ} (out a out' : Slice U16)
    (h_a : a.length = r * c) (h_out : out.length = r * c)
    (h_out' : out'.length = r * c)
    (h_visit : ∀ k, k < r * c →
      u16ToZq sl out'.val[k]! =
        u16ToZq sl a.val[k]! + u16ToZq sl out.val[k]!) :
    toMatrixQ sl (sliceToMatrixU16 out' h_out') =
      toMatrixQ sl (sliceToMatrixU16 a h_a) +
      toMatrixQ sl (sliceToMatrixU16 out h_out) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  rw [toMatrixQ_getElem, MatrixQ_add_getElem, toMatrixQ_getElem, toMatrixQ_getElem,
      sliceToMatrixU16_getElem, sliceToMatrixU16_getElem, sliceToMatrixU16_getElem]
  have hk : i * c + j < r * c :=
    Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ hi hj
  have hv := h_visit (i * c + j) hk
  simp_lists at hv
  exact hv

/-- Matrix-level bridge for `frodo_sub`-style loops. -/
theorem toMatrixQ_sub_of_visit (sl : SecurityLevel)
    {r c : ℕ} (out a out' : Slice U16)
    (h_a : a.length = r * c) (h_out : out.length = r * c)
    (h_out' : out'.length = r * c)
    (h_visit : ∀ k, k < r * c →
      u16ToZq sl out'.val[k]! =
        u16ToZq sl a.val[k]! - u16ToZq sl out.val[k]!) :
    toMatrixQ sl (sliceToMatrixU16 out' h_out') =
      toMatrixQ sl (sliceToMatrixU16 a h_a) -
      toMatrixQ sl (sliceToMatrixU16 out h_out) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  rw [toMatrixQ_getElem, MatrixQ_sub_getElem, toMatrixQ_getElem, toMatrixQ_getElem,
      sliceToMatrixU16_getElem, sliceToMatrixU16_getElem, sliceToMatrixU16_getElem]
  have hk : i * c + j < r * c :=
    Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ hi hj
  have hv := h_visit (i * c + j) hk
  simp_lists at hv
  exact hv

/-! ## Wrapping-arithmetic distributivity bridges

The matrix-multiplication helpers (`frodo_mul_bs`, `frodo_mul_add_as_plus_e`,
`frodo_mul_add_sa_plus_e`, `frodo_mul_add_sb_plus_e`) all share the same
arithmetic story: the implementation accumulates in wrapping `U16` /
wrapping `I32`, and we project to `ZMod (q sl) = ZMod (2 ^ D sl)` via
`u16ToZq`.  These bridge lemmas — ported in shape from the prior
`FrodoKEM_on_Rust/lean` development (`Refines.lean`, `toZq_wrapping_*`,
and `Mats.lean::toZq_hcast_step`) — discharge the projection.

All four are stated and proved here so that matrix-side `@[step]`
proofs can call them by name.  Each proof is a short `bv_tac 16`. -/

/-- `u16ToZq` distributes over `core.num.U16.wrapping_add`. -/
theorem u16ToZq_wrapping_add (sl : SecurityLevel) (x y : U16) :
    u16ToZq sl (core.num.U16.wrapping_add x y) =
      u16ToZq sl x + u16ToZq sl y := by
  unfold u16ToZq
  have hdvd : (2 ^ D sl : ℕ) ∣ UInt16.size := by cases sl <;> decide
  have hval : (core.num.U16.wrapping_add x y).val = (x.val + y.val) % UInt16.size := by
    show (core.num.U16.wrapping_add x y).bv.toNat = _
    rw [core.num.U16.wrapping_add_bv_eq, BitVec.toNat_add]; rfl
  rw [show ((core.num.U16.wrapping_add x y).val : ZMod UInt16.size) =
        (x.val : ZMod UInt16.size) + (y.val : ZMod UInt16.size) from by
        rw [hval]; push_cast [ZMod.natCast_mod]; ring]
  rw [ZMod.cast_add hdvd]

/-- `u16ToZq` distributes over `core.num.U16.wrapping_mul`. -/
theorem u16ToZq_wrapping_mul (sl : SecurityLevel) (x y : U16) :
    u16ToZq sl (core.num.U16.wrapping_mul x y) =
      u16ToZq sl x * u16ToZq sl y := by
  unfold u16ToZq
  have hdvd : (2 ^ D sl : ℕ) ∣ UInt16.size := by cases sl <;> decide
  have hval : (core.num.U16.wrapping_mul x y).val = (x.val * y.val) % UInt16.size := by
    show (core.num.U16.wrapping_mul x y).bv.toNat = _
    rw [core.num.U16.wrapping_mul_bv_eq, BitVec.toNat_mul]; rfl
  rw [show ((core.num.U16.wrapping_mul x y).val : ZMod UInt16.size) =
        (x.val : ZMod UInt16.size) * (y.val : ZMod UInt16.size) from by
        rw [hval]; push_cast [ZMod.natCast_mod]; ring]
  rw [ZMod.cast_mul hdvd]

/-- `u16ToZq` distributes over `core.num.U16.wrapping_sub`. -/
theorem u16ToZq_wrapping_sub (sl : SecurityLevel) (x y : U16) :
    u16ToZq sl (core.num.U16.wrapping_sub x y) =
      u16ToZq sl x - u16ToZq sl y := by
  unfold u16ToZq
  have hdvd : (2 ^ D sl : ℕ) ∣ UInt16.size := by cases sl <;> decide
  have hy : y.bv.toNat ≤ 65536 := by have := y.bv.isLt; omega
  have hZMod : ((core.num.U16.wrapping_sub x y).val : ZMod UInt16.size) =
               (x.val : ZMod UInt16.size) - (y.val : ZMod UInt16.size) := by
    show ((core.num.U16.wrapping_sub x y).bv.toNat : ZMod UInt16.size) = _
    rw [core.num.U16.wrapping_sub_bv_eq, BitVec.toNat_sub]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hy]
    show ((65536 : ℕ) : ZMod UInt16.size) - (y.val : ZMod UInt16.size) + (x.val : ZMod UInt16.size) = _
    rw [show ((65536 : ℕ) : ZMod UInt16.size) = 0 from by decide]
    ring
  rw [hZMod, ZMod.cast_sub hdvd]

/-! ## I32-accumulator bridge

`frodo_mul_bs` accumulates one inner-product step in `I32` to avoid
overflow on signed sub-products (the secret matrix `S` is sampled from
a signed distribution, centred around 0; reading `s[..]` as `i16` then
casting to `i32` gives the signed interpretation):

    acc' = acc +ᵢ₃₂ ((b as I32) ·ᵢ₃₂ (b as I16 as I32))

then projects back to `U16` via `IScalar.hcast .U16` and masks with
`QMASK`.  This bridge says that the U16-projection of one such
accumulator step matches the corresponding `u16ToZq` of a wrapping-U16
product step — equivalently, the I32 path is just "wider arithmetic
that agrees mod 2^16, hence mod `q ≤ 2^16` after `u16ToZq`".

`frodo_mul_add_{as,sa,sb}_plus_e` use U16-wrapping directly (no I32
detour), so this bridge is only needed by `MulBs.lean`.

Ported from `FrodoKEM_on_Rust/lean::Mats.lean::toZq_hcast_step` —
shape adjusted to the current `UScalar.hcast (tgt_ty : IScalarTy)` /
`IScalar.hcast (tgt_ty : UScalarTy)` API.  In the prior dev the proof
was a `bv_tac 16` after unfolding all wrapping operations to `BitVec`
constructors. -/
theorem u16ToZq_hcast_step (sl : SecurityLevel)
    (acc : I32) (a b : U16) :
    u16ToZq sl (IScalar.hcast .U16
      (core.num.I32.wrapping_add acc
        (core.num.I32.wrapping_mul
          (UScalar.hcast .I32 a)
          (IScalar.cast .I32 (UScalar.hcast .I16 b))))) =
    u16ToZq sl (IScalar.hcast .U16 acc)
      + u16ToZq sl a * u16ToZq sl b := by
  suffices h : IScalar.hcast .U16
      (core.num.I32.wrapping_add acc
        (core.num.I32.wrapping_mul
          (UScalar.hcast .I32 a)
          (IScalar.cast .I32 (UScalar.hcast .I16 b)))) =
    core.num.U16.wrapping_add (IScalar.hcast .U16 acc)
      (core.num.U16.wrapping_mul a b) by
    rw [h, u16ToZq_wrapping_add, u16ToZq_wrapping_mul]
  simp only [IScalar.hcast, UScalar.hcast, IScalar.cast,
    core.num.I32.wrapping_add, core.num.I32.wrapping_mul,
    core.num.U16.wrapping_add, core.num.U16.wrapping_mul,
    IScalar.wrapping_add, IScalar.wrapping_mul,
    UScalar.wrapping_add, UScalar.wrapping_mul]
  bv_tac 16

/-- The `& QMASK` truncation after the I32→U16 projection is a no-op on
the `u16ToZq sl _` projection (since the per-`SecurityLevel` `QMASK`
equals `2^D sl - 1` and `u16ToZq` already reduces mod `2^D sl`).  Used
at the leaf write of `mul_bs` to close the masked I32→U16→ZMod chain.

`mask` is left abstract because each `frodokem::Frodo*::QMASK` is
exposed via the parameter trait and only resolves to its concrete
`U16` value inside the per-`SecurityLevel` Insts namespace; consumers
will supply the resolved constant via the corresponding `_val` lemma. -/
theorem u16ToZq_and_qmask (sl : SecurityLevel) (x : U16) (mask : U16)
    (h_mask : mask.val = 2 ^ D sl - 1) :
    u16ToZq sl (x &&& mask) = u16ToZq sl x := by
  unfold u16ToZq
  have hdvd : (2 ^ D sl : ℕ) ∣ UInt16.size := by cases sl <;> decide
  have hmaskbv : (x &&& mask).bv = HAnd.hAnd x.bv mask.bv := rfl
  have hxm : (x &&& mask).val = x.val % 2 ^ D sl := by
    show (x &&& mask).bv.toNat = _
    rw [hmaskbv, BitVec.toNat_and]
    rw [show mask.bv.toNat = 2 ^ D sl - 1 from h_mask]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    rfl
  rw [show ZMod.cast (n := UInt16.size) (x.val : ZMod UInt16.size) = (x.val : ZMod (q sl)) from
        ZMod.cast_natCast hdvd x.val]
  rw [show ((x &&& mask).val : ZMod UInt16.size) =
        ((x.val % 2 ^ D sl : ℕ) : ZMod UInt16.size) from by rw [hxm]]
  rw [show (ZMod.cast ((x.val % 2 ^ D sl : ℕ) : ZMod UInt16.size) : ZMod (q sl)) =
        ((x.val % 2 ^ D sl : ℕ) : ZMod (q sl)) from
        ZMod.cast_natCast hdvd (x.val % 2 ^ D sl)]
  show ((x.val % 2 ^ D sl : ℕ) : ZMod (q sl)) = _
  rw [show q sl = 2 ^ D sl from rfl]
  exact_mod_cast ZMod.natCast_mod x.val (2 ^ D sl)

/-! ## Per-cell U16 operations (Son's style: hide bitwise machinery)

Following the `FrodoKEM_on_Rust` design, we expose a per-cell U16
function for each matrix operation (`addZ` / `subZ` / `mulZ`).  The
function is parameterised over the U16 `mask` itself (which is
`Inst.QMASK` at every call site, equal to `2^D sl - 1` via
`Inst_QMASK.spec`), so:

* the inner-loop spec asserts `out'[k] = addZ Inst.QMASK a[k] out[k]`
  (a U16 equality, no ZMod machinery), and
* the bundled `addZ.spec` derives BOTH the ZMod identity AND the
  value bound `< 2^D sl` from a single `h_mask` precondition.

This matches Son's `addZ p` / `subZ p` / `mulZ p` API and keeps
matrix-level wrappers down to a one-line composition. -/

/-- Masked U16 addition: the body of `frodo_add`'s inner loop. -/
def addZ (mask a b : U16) : U16 :=
  core.num.U16.wrapping_add a b &&& mask

/-- Masked U16 subtraction: the body of `frodo_sub`'s inner loop. -/
def subZ (mask a b : U16) : U16 :=
  core.num.U16.wrapping_sub a b &&& mask

/-- Masked U16 multiplication: the body of `frodo_mul_*`'s inner loops. -/
def mulZ (mask a b : U16) : U16 :=
  core.num.U16.wrapping_mul a b &&& mask

/-- Bound lemma: if `mask = 2^D sl - 1`, then `x &&& mask < 2^D sl`. -/
theorem U16.and_qmask_val_lt (sl : SecurityLevel) (x mask : U16)
    (h_mask : mask.val = 2 ^ D sl - 1) :
    (x &&& mask).val < 2 ^ D sl := by
  show (x &&& mask).bv.toNat < _
  have h_and_bv : (x &&& mask).bv = HAnd.hAnd x.bv mask.bv := rfl
  rw [h_and_bv, BitVec.toNat_and]
  rw [show mask.bv.toNat = 2 ^ D sl - 1 from h_mask]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by cases sl <;> decide)

/-- Two-fact spec for `addZ`: ZMod identity + value bound. -/
theorem addZ.spec (sl : SecurityLevel) (mask : U16)
    (h_mask : mask.val = 2 ^ D sl - 1) (a b : U16) :
    u16ToZq sl (addZ mask a b) = u16ToZq sl a + u16ToZq sl b ∧
    (addZ mask a b).val < 2 ^ D sl := by
  refine ⟨?_, U16.and_qmask_val_lt sl _ mask h_mask⟩
  unfold addZ
  rw [u16ToZq_and_qmask sl _ mask h_mask, u16ToZq_wrapping_add]

/-- Two-fact spec for `subZ`: ZMod identity + value bound. -/
theorem subZ.spec (sl : SecurityLevel) (mask : U16)
    (h_mask : mask.val = 2 ^ D sl - 1) (a b : U16) :
    u16ToZq sl (subZ mask a b) = u16ToZq sl a - u16ToZq sl b ∧
    (subZ mask a b).val < 2 ^ D sl := by
  refine ⟨?_, U16.and_qmask_val_lt sl _ mask h_mask⟩
  unfold subZ
  rw [u16ToZq_and_qmask sl _ mask h_mask, u16ToZq_wrapping_sub]

/-- Two-fact spec for `mulZ`: ZMod identity + value bound. -/
theorem mulZ.spec (sl : SecurityLevel) (mask : U16)
    (h_mask : mask.val = 2 ^ D sl - 1) (a b : U16) :
    u16ToZq sl (mulZ mask a b) = u16ToZq sl a * u16ToZq sl b ∧
    (mulZ mask a b).val < 2 ^ D sl := by
  refine ⟨?_, U16.and_qmask_val_lt sl _ mask h_mask⟩
  unfold mulZ
  rw [u16ToZq_and_qmask sl _ mask h_mask, u16ToZq_wrapping_mul]

/-! ## Pure-value form of `Inst.QMASK` (Son's style)

`Inst.QMASK` is monadic.  For matrix-lifted bridges that need to invoke
`addZ.spec` / `subZ.spec` / `mulZ.spec` outside the monadic context we
expose a closed-form `qmaskU16 sl : U16`, plus a lemma equating it with
`Inst.QMASK` for every refines-witness. -/

/-- The pure `U16` value of `QMASK` at security level `sl`. -/
def qmaskU16 (sl : SecurityLevel) : Std.U16 :=
  ⟨⟨2 ^ D sl - 1, by cases sl <;> decide⟩⟩

@[simp] theorem qmaskU16_val (sl : SecurityLevel) :
    (qmaskU16 sl).val = 2 ^ D sl - 1 := rfl

/-- Per-refines pure-value equation: `Inst.QMASK` is `ok (qmaskU16 p.sl)`. -/
theorem Inst_QMASK_eq {Self : Type} (Inst : frodokem.Params Self)
    (p : Spec.FrodoKEM.Params) (h_inst : ParamsRefines Inst p) :
    @frodokem.Params.QMASK Self Inst = ok (qmaskU16 p.sl) := by
  cases h_inst <;>
    (simp [frodokem.Frodo640.Insts.FrodokemFrodokemParams.LOGQ,
           frodokem.Frodo976.Insts.FrodokemFrodokemParams.LOGQ,
           frodokem.Frodo1344.Insts.FrodokemFrodokemParams.LOGQ, qmaskU16, D]; rfl)

/-- Pure-value step spec: `Inst.QMASK` returns `qmaskU16 p.sl`. -/
theorem Inst_QMASK.spec_val {Self : Type} (Inst : frodokem.Params Self)
    (p : Spec.FrodoKEM.Params) (h_inst : ParamsRefines Inst p) :
    @frodokem.Params.QMASK Self Inst
      ⦃ (r : Std.U16) => r = qmaskU16 p.sl ⦄ := by
  rw [Inst_QMASK_eq Inst p h_inst]
  simp [WP.spec_ok]

/-! ### NEW-style wrappers (Track A — no `ParamsRefines`, use `p.Inst`)

These are the target API after the Track A refactor — they take only
`p : Spec.FrodoKEM.Params` and produce results about `p.Inst`. Use them in
new code (e.g. `Matrix/Add.lean`). The OLD-style wrappers above are
preserved for backward compatibility with the un-refactored leaf files
(`Matrix/{Sub,MulBs,MulAddSbPlusE}.lean`, `Shake/*`). -/

theorem Inst_QMASK_eq_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.QMASK p.RustSelf p.Inst = ok (qmaskU16 p.sl) := by
  obtain ⟨sl, _, _⟩ := p
  cases sl <;>
    (simp [
           frodokem.Frodo640.Insts.FrodokemFrodokemParams.LOGQ,
           frodokem.Frodo976.Insts.FrodokemFrodokemParams.LOGQ,
           frodokem.Frodo1344.Insts.FrodokemFrodokemParams.LOGQ, qmaskU16, D]; rfl)

theorem Inst_QMASK.spec_val_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.QMASK p.RustSelf p.Inst
      ⦃ (r : Std.U16) => r = qmaskU16 p.sl ⦄ := by
  rw [Inst_QMASK_eq_p p]
  simp [WP.spec_ok]

/-- Per-cell `mapIdx` on a `Slice`: rebuilds the slice from a position-aware
function over its current contents.  Imported in shape from
`FrodoKEM_on_Rust/lean::Defs.lean`. -/
abbrev Slice.mapIdx {α : Type _} (s0 : Slice α)
    (f : (i : ℕ) → α → (hi : i < s0.length) → α) : Slice α :=
  ⟨s0.val.mapFinIdx f, by simp []; exact s0.property⟩

@[simp]
theorem Slice.length_mapIdx {α} (s0 : Slice α)
    (f : (i : ℕ) → α → (hi : i < s0.length) → α) :
    (Slice.mapIdx s0 f).length = s0.length := by
  simp [Slice.length]

/-! ## Partial-sum spec functions for inner accumulators

The inner-most loop of every matrix-multiply helper accumulates a dot
product of one row of `B` against one column of `S`.  Two convenience
spec functions name the partial sums so that loop invariants don't have
to inline `∑ k : Fin _, ...`.

Ported in shape from `FrodoKEM_on_Rust/lean::Mats.lean::dotZq` and
`::dotZq_partial`, but stated against our flattened `MatrixU16`
representation (instead of `Slice U16`) — that's the closer match to
both the Aeneas-extracted code (which carries `Slice U16` typed as a
`r × c` matrix) and to `toMatrixQ`. -/

/-- Dot product over the full range `[0, n sl)` — used by the leaf-loop
exit condition.  `B` and `S` are both shaped `nbar × n sl`; the result
is `(B · Sᵀ)[i][j]`. -/
noncomputable def dotZqFull (sl : SecurityLevel)
    (B S : MatrixU16 nbar (n sl)) (i j : Fin nbar) : ZMod (q sl) :=
  ∑ k : Fin (n sl),
    ((toMatrixQ sl B)[i.val]'i.isLt)[k.val]'k.isLt
    * ((toMatrixQ sl S)[j.val]'j.isLt)[k.val]'k.isLt

/-- Dot product over the partial range `[0, bound)` — invariant of the
inner accumulator loop.  When `bound = n sl`, equals `dotZqFull`. -/
noncomputable def dotZqPartial (sl : SecurityLevel)
    (B S : MatrixU16 nbar (n sl)) (i j : Fin nbar) (bound : ℕ)
    (hbound : bound ≤ n sl) : ZMod (q sl) :=
  ∑ k : Fin bound,
    ((toMatrixQ sl B)[i.val]'i.isLt)[k.val]'(by have := k.isLt; agrind)
    * ((toMatrixQ sl S)[j.val]'j.isLt)[k.val]'(by have := k.isLt; agrind)

/-- Stepping lemma: extend the partial dot product by one term.  Used to
discharge the inductive step in inner-accumulator loop proofs. -/
theorem dotZqPartial_succ (sl : SecurityLevel)
    (B S : MatrixU16 nbar (n sl)) (i j : Fin nbar) (k : ℕ)
    (hk : k + 1 ≤ n sl) :
    dotZqPartial sl B S i j (k + 1) hk =
      dotZqPartial sl B S i j k (by agrind) +
        ((toMatrixQ sl B)[i.val]'i.isLt)[k]'(by agrind)
        * ((toMatrixQ sl S)[j.val]'j.isLt)[k]'(by agrind) := by
  unfold dotZqPartial
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Bound-closing lemma: at the loop exit, the partial dot product
covering the full range equals `dotZqFull`. -/
theorem dotZqPartial_full (sl : SecurityLevel)
    (B S : MatrixU16 nbar (n sl)) (i j : Fin nbar) :
    dotZqPartial sl B S i j (n sl) (by agrind) = dotZqFull sl B S i j := by
  unfold dotZqPartial dotZqFull
  rfl

/-! ## Dot product for `S × B` shape — used by `frodo_mul_add_sb_plus_e`

Unlike `dotZqPartial`/`dotZqFull` (which compute `(B · Sᵀ)[i][j]` with
both matrices viewed as `nbar × n`), here `S : NBAR × N` is row-major
and `B : N × NBAR` is row-major.  The sum at cell `(k, i)` is
`Σ_j S[k][j] * B[j][i]`, which is `(S · B)[k][i]`.

These helpers operate directly on the flat slice indexes to avoid
needing a column-major reinterpretation of `b`. -/

noncomputable def dotZqSBPartial (sl : SecurityLevel) (s b : Slice U16)
    (k i : ℕ) (hk : k < nbar) (hi : i < nbar) (bound : ℕ)
    (h_s_len : s.length = nbar * n sl := by agrind)
    (h_b_len : b.length = n sl * nbar := by agrind)
    (hbound : bound ≤ n sl := by agrind) : ZMod (q sl) :=
  ∑ j : Fin bound,
      u16ToZq sl (s[k * n sl + j.val]'(by
        have hk1 : k + 1 ≤ nbar := hk
        have hj : j.val < n sl := lt_of_lt_of_le j.isLt hbound
        have hmul := Nat.mul_le_mul_right (n sl) hk1
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have : k * n sl + j.val < nbar * n sl := by agrind
        show k * n sl + j.val < s.length; agrind))
    * u16ToZq sl (b[j.val * nbar + i]'(by
        have hi1 : i + 1 ≤ nbar := hi
        have hj : j.val < n sl := lt_of_lt_of_le j.isLt hbound
        have hjn : j.val + 1 ≤ n sl := hj
        have hmul := Nat.mul_le_mul_right nbar hjn
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have : j.val * nbar + i < n sl * nbar := by agrind
        show j.val * nbar + i < b.length; agrind))

noncomputable def dotZqSB (sl : SecurityLevel) (s b : Slice U16)
    (k i : ℕ) (hk : k < nbar) (hi : i < nbar)
    (h_s_len : s.length = nbar * n sl := by agrind)
    (h_b_len : b.length = n sl * nbar := by agrind) : ZMod (q sl) :=
  dotZqSBPartial sl s b k i hk hi (n sl)

theorem dotZqSBPartial_congr (sl : SecurityLevel) (s b : Slice U16)
    (k i : ℕ) (hk : k < nbar) (hi : i < nbar)
    (h_s_len : s.length = nbar * n sl)
    (h_b_len : b.length = n sl * nbar)
    {j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (h₁ : j₁ ≤ n sl) (h₂ : j₂ ≤ n sl) :
    dotZqSBPartial sl s b k i hk hi j₁ h_s_len h_b_len h₁ =
    dotZqSBPartial sl s b k i hk hi j₂ h_s_len h_b_len h₂ := by
  subst hj; rfl

theorem dotZqSB_congr (sl : SecurityLevel) (s b : Slice U16)
    {k₁ k₂ i₁ i₂ : ℕ} (hk : k₁ = k₂) (hi : i₁ = i₂)
    (hk_lt₁ : k₁ < nbar) (hi_lt₁ : i₁ < nbar)
    (hk_lt₂ : k₂ < nbar) (hi_lt₂ : i₂ < nbar)
    (h_s_len : s.length = nbar * n sl)
    (h_b_len : b.length = n sl * nbar) :
    dotZqSB sl s b k₁ i₁ hk_lt₁ hi_lt₁ h_s_len h_b_len =
    dotZqSB sl s b k₂ i₂ hk_lt₂ hi_lt₂ h_s_len h_b_len := by
  subst hk; subst hi; rfl

theorem dotZqSBPartial_zero (sl : SecurityLevel) (s b : Slice U16)
    (k i : ℕ) (hk : k < nbar) (hi : i < nbar)
    (h_s_len : s.length = nbar * n sl)
    (h_b_len : b.length = n sl * nbar) :
    dotZqSBPartial sl s b k i hk hi 0 h_s_len h_b_len (by agrind) = 0 := by
  simp [dotZqSBPartial]

theorem dotZqSBPartial_succ (sl : SecurityLevel) (s b : Slice U16)
    (k i : ℕ) (hk : k < nbar) (hi : i < nbar) (j : ℕ)
    (h_s_len : s.length = nbar * n sl)
    (h_b_len : b.length = n sl * nbar)
    (hj : j + 1 ≤ n sl) :
    dotZqSBPartial sl s b k i hk hi (j + 1) h_s_len h_b_len hj =
      dotZqSBPartial sl s b k i hk hi j h_s_len h_b_len (by agrind)
      + u16ToZq sl (s[k * n sl + j]'(by
          have hk1 : k + 1 ≤ nbar := hk
          have hmul := Nat.mul_le_mul_right (n sl) hk1
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have : k * n sl + j < nbar * n sl := by agrind
          show k * n sl + j < s.length; agrind))
      * u16ToZq sl (b[j * nbar + i]'(by
          have : i + 1 ≤ nbar := hi
          have hmul := Nat.mul_le_mul_right nbar hj
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have : j * nbar + i < n sl * nbar := by agrind
          show j * nbar + i < b.length; agrind)) := by
  unfold dotZqSBPartial
  rw [Fin.sum_univ_castSucc]
  rfl

theorem dotZqSBPartial_full (sl : SecurityLevel) (s b : Slice U16)
    (k i : ℕ) (hk : k < nbar) (hi : i < nbar)
    (h_s_len : s.length = nbar * n sl)
    (h_b_len : b.length = n sl * nbar) :
    dotZqSBPartial sl s b k i hk hi (n sl) h_s_len h_b_len (by agrind) =
      dotZqSB sl s b k i hk hi := rfl

/-- Bridge `dotZqSB` to the matrix product `S · B` at cell `(k, i)`. -/
theorem dotZqSB_eq_mul_getElem (sl : SecurityLevel) (s b : Slice U16)
    (k i : ℕ) (hk : k < nbar) (hi : i < nbar)
    (h_s_len : s.length = nbar * n sl)
    (h_b_len : b.length = n sl * nbar) :
    (((toMatrixQ sl (sliceToMatrixU16 s h_s_len)) *
        (toMatrixQ sl (sliceToMatrixU16 b h_b_len)))[k]'hk)[i]'hi =
      dotZqSB sl s b k i hk hi := by
  show (Vector.ofFn (fun k => Vector.ofFn fun i =>
          Finset.univ.sum fun (j : Fin (n sl)) =>
            (toMatrixQ sl (sliceToMatrixU16 s h_s_len))[k][j] *
            (toMatrixQ sl (sliceToMatrixU16 b h_b_len))[j][i]))[k][i] = _
  simp only [Vector.getElem_ofFn]
  unfold dotZqSB dotZqSBPartial
  apply Finset.sum_congr rfl
  intro j _
  have hSj : ((toMatrixQ sl (sliceToMatrixU16 s h_s_len))[k]'hk)[j.val]'j.isLt =
        u16ToZq sl (s.val[k * n sl + j.val]'(by
          have hk1 : k + 1 ≤ nbar := hk
          have hmul := Nat.mul_le_mul_right (n sl) hk1
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have hjn : j.val < n sl := j.isLt
          have : k * n sl + j.val < nbar * n sl := by agrind
          show k * n sl + j.val < s.length; agrind)) := by
    rw [toMatrixQ_getElem, sliceToMatrixU16_getElem]
  have hBj : ((toMatrixQ sl (sliceToMatrixU16 b h_b_len))[j.val]'j.isLt)[i]'hi =
        u16ToZq sl (b.val[j.val * nbar + i]'(by
          have hi1 : i + 1 ≤ nbar := hi
          have hjn : j.val + 1 ≤ n sl := j.isLt
          have hmul := Nat.mul_le_mul_right nbar hjn
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have : j.val * nbar + i < n sl * nbar := by agrind
          show j.val * nbar + i < b.length; agrind)) := by
    rw [toMatrixQ_getElem, sliceToMatrixU16_getElem]
  exact congrArg₂ (· * ·) hSj hBj


/-! ## Row-tile of `GenAES` for `frodo_mul_add_{as,sa}_plus_e` helpers

Both `frodo_mul_add_as_plus_e` and `frodo_mul_add_sa_plus_e` materialise
a `tile_height × n` strip of `Gen p seedA` per outer-iter tile, where
`tile_height` is `ROWS = 4` for the row-tiled `as` variant and `STRIPE
= 8` for the column-tiled `sa` variant.  In both cases the spec-side
representation is `tile_height` consecutive rows of `GenAES sl seedA`,
starting at index `i1`.

`aesRowTile` packages that representation as a `MatrixQ tile_height
(n sl) (q sl)` so the per-tile helper specs (`*_loop0_loop0.spec`)
can phrase the full FC as
`toMatrixQ sl a_row' = aesRowTile sl seedA i1 tile_height (...)`,
lifting the Aeneas-side `a_row` slab into the same matrix view.

Parametric over `tile_height` to cover both call sites; the bound
`h_tile` ensures the tile lies within `GenAES`'s `n × n` shape. -/

/-- `tile_height` consecutive rows of `GenAES sl seedA`, starting at
row `i1`, as a `MatrixQ tile_height (n sl) (q sl)`.  Used by the
gen-phase helper specs of both `frodo_mul_add_as_plus_e`
(`tile_height = ROWS = 4`, rows `[i1, i1+ROWS)` of `A`) and
`frodo_mul_add_sa_plus_e` (`tile_height = STRIPE = 8`, rows
`[i1, i1+STRIPE)` of `A`). -/
noncomputable def aesRowTile (sl : SecurityLevel) (seedA : 𝔹 16)
    (i1 : ℕ) (tile_height : ℕ) (h_tile : i1 + tile_height ≤ n sl) :
    MatrixQ tile_height (n sl) (q sl) :=
  Vector.ofFn fun r =>
    have hr : i1 + r.val < n sl := by
      have := r.isLt; grind
    (GenAES sl seedA)[i1 + r.val]'hr

/- ## §6.6 RandomTape model

The random tape is a function from byte offsets to bytes, with the
`readBytes` interface.  Lives in `Properties` (not `Spec`) because
`Spec/FrodoKEM/Spec.lean` is fixed at draft-longa-cfrg-frodokem-03
(AGENT.md §6.4) and exposes only the deterministic `KeyGen`,
`Encapsulate`, `Decapsulate` taking explicit randomness inputs.

The convenience-wrapper FC pattern is:

```
∃ (tape : RandomTape),
  let (s,      tape₁) := tape.readBytes  (ssLen p)
  let (seedSE, tape₂) := tape₁.readBytes (lenSE p / 8)
  let (z,      _)     := tape₂.readBytes (lenA / 8)
  let (pk, sk) := Spec.FrodoKEM.KeyGen p s seedSE z
  …
```

matching deterministic tape existential in the public wrapper specs.

The FrodoKEM specification does not expose tape-wrapped
`KeyGen`/`Encapsulate` functions, so the wrapper model lives here. -/

/-- A random tape is an infinite stream of bytes. -/
def RandomTape := ℕ → Byte

/-- Read `n` bytes from the tape, returning the prefix and the
remainder shifted by `n`. -/
def RandomTape.readBytes (tape : RandomTape) (n : ℕ) : 𝔹 n × RandomTape :=
  (Vector.ofFn (fun i => tape i.val), fun i => tape (n + i))

/- ## Byte-length abbrevs (parametric over `Params`)

Convenience wrappers exposing FrodoKEM's randomness chunks in bytes.
These appear in every top-level FC postcondition (KeyGen, Encaps).
All three take `Params`: `lenSE` and `lensalt` depend on the
`Standard`/`Ephemeral` `Variant`, not just the `SecurityLevel`, so
the abbrevs must too.  `bytesLensec` parameterises only on the
underlying `SecurityLevel` (via the `Params → SecurityLevel`
coercion at line 165 of `Spec/FrodoKEM/Spec.lean`). -/

/-- `lensec p / 8` — bytes of the per-key seed `s` (KeyGen) and of the
shared secret `ss`. -/
abbrev bytesLensec (sl : SecurityLevel) : ℕ := lensec sl / 8

/-- `lenSE p / 8` — bytes of the `seed_SE` randomness chunk feeding the
matrix sampler (both KeyGen and Encaps). -/
abbrev bytesSeedSE (p : Params) : ℕ := lenSE p / 8

/-- `lensalt p / 8` — bytes of the per-encaps salt. -/
abbrev bytesSalt (p : Params) : ℕ := lensalt p / 8

/-! ## Parametric `@[step]` wrappers (Track A — `(p : Params)`)

These wrappers let `step` / `step*` discharge `Inst.X` calls in
parametric top-level proofs (KeyGen, Encaps, Decaps) using only
`p : Spec.FrodoKEM.Params` (plus `h_std : p.variant = .Standard`
when the constant depends on the variant — SK/CT/SEED_SE/SALT).

Each wrapper:
* `rcases p with ⟨sl, var, _⟩` to expose the security level,
* `cases h_std` when needed to pin the variant to `.Standard`,
* `match sl with` to dispatch on the three concrete security levels,
* `step*` then resolves the per-impl `.spec` proved in
  `Basic/Params.lean`. -/

@[step]
theorem Inst_PK_LEN.spec_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.PK_LEN p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = pkLen p.sl ⦄ := by
  rcases p with ⟨sl, _, _⟩
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_SK_LEN.spec_p (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard) :
    @frodokem.Params.SK_LEN p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = skLen p ⦄ := by
  rcases p with ⟨sl, var, _⟩
  cases h_std
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_N.spec_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.N p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = Spec.FrodoKEM.n p.sl ⦄ := by
  rcases p with ⟨sl, _, _⟩
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_BYTES_LENSEC.spec_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.BYTES_LENSEC p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = bytesLensec p.sl ⦄ := by
  rcases p with ⟨sl, _, _⟩
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_LOGQ.spec_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.LOGQ p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = Spec.FrodoKEM.D p.sl ⦄ := by
  rcases p with ⟨sl, _, _⟩
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_BYTES_SEED_SE.spec_p (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard) :
    @frodokem.Params.BYTES_SEED_SE p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = bytesSeedSE p ⦄ := by
  rcases p with ⟨sl, var, _⟩
  cases h_std
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_BYTES_SALT.spec_p (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard) :
    @frodokem.Params.BYTES_SALT p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = bytesSalt p ⦄ := by
  rcases p with ⟨sl, var, _⟩
  cases h_std
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_CT_LEN.spec_p (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard) :
    @frodokem.Params.CT_LEN p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = ctLen p ⦄ := by
  rcases p with ⟨sl, var, _⟩
  cases h_std
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_CT1_LEN.spec_p (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard) :
    @frodokem.Params.CT1_LEN p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = c1Len p ⦄ := by
  rcases p with ⟨sl, var, _⟩
  cases h_std
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_CT2_LEN.spec_p (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard) :
    @frodokem.Params.CT2_LEN p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = c2Len p ⦄ := by
  rcases p with ⟨sl, var, _⟩
  cases h_std
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_SS_LEN.spec_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.SS_LEN p.RustSelf p.Inst
      ⦃ (r : Std.Usize) => r.val = ssLen p.sl ⦄ := by
  rcases p with ⟨sl, _, _⟩
  match sl with | .SL640 => step* | .SL976 => step* | .SL1344 => step*

@[step]
theorem Inst_QMASK.spec_p (p : Spec.FrodoKEM.Params) :
    @frodokem.Params.QMASK p.RustSelf p.Inst
      ⦃ (r : Std.U16) => r.val = 2 ^ Spec.FrodoKEM.D p.sl - 1 ⦄ := by
  rcases p with ⟨sl, _, _⟩
  match sl with
  | .SL640 => step*
  | .SL976 => step*
  | .SL1344 => step*

/-! ## `MatrixQ` update access helper -/

/-- Access a cell of a matrix after `MatrixQ.update`: returns the new
value at `(i, j)` and the original value elsewhere. -/
theorem MatrixQ.update_getElem_getElem {r c q : ℕ} (M : MatrixQ r c q)
    (i j : ℕ) (v : ZMod q) (hi : i < r) (hj : j < c)
    (i' j' : ℕ) (hi' : i' < r) (hj' : j' < c) :
    ((M.update i j v hi hj)[i'])[j'] =
      if i' = i ∧ j' = j then v else (M[i'])[j'] := by
  unfold MatrixQ.update
  by_cases h_iEq : i' = i
  · subst h_iEq
    rw [Vector.getElem_set_self hi']
    by_cases h_jEq : j' = j
    · subst h_jEq; simp
    · rw [Vector.getElem_set_ne hj hj' (fun h => h_jEq h.symm)]
      simp [h_jEq]
  · rw [Vector.getElem_set_ne hi hi' (fun h => h_iEq h.symm)]
    simp [h_iEq]

/-- `MatrixQ.update` re-expressed as a nested `Vector.set` (strict / safe
form: every cell access carries its bound proof, no `set!` / `[]!`).
This is the strict-mode upgrade of the original `set!`-of-`set!` helper
(Son's `PackUnpack.lean` L1926-L1934 used Fin-indices for the same purpose).
Used by `Unpack_getElem` and similar nested-fold proofs to expose the
two-level row/column write that a `for hi:i for hj:j` loop produces. -/
theorem MatrixQ_update_eq_set_set {n m q : Nat}
    (M : Spec.FrodoKEM.MatrixQ n m q) (i j : ℕ) (hi : i < n) (hj : j < m)
    (v : ZMod q) :
    M.update i j v hi hj =
      M.set i ((M[i]'hi).set j v hj) hi := by
  unfold Spec.FrodoKEM.MatrixQ.update
  rfl


/-! ## AES-block byte → U16 cell helper

The Phase-1 (gen) loops of `frodo_mul_add_as_plus_e` parse each
16-byte AES output block into 8 little-endian `U16` cells.  This
helper names the parsing so that loop FCs can be stated without
inlining the `BitVec.fromLEBytes` formula. -/

/-- The `k`-th `U16` cell of an AES output block (little-endian:
    `block[2k]` low byte, `block[2k+1]` high byte). -/
def aesU16Cell (block : Std.Array Std.U8 16#usize) (k : ℕ) : Std.U16 :=
  ⟨ (BitVec.fromLEBytes
      [(block.val[2*k]!).bv, (block.val[2*k+1]!).bv]).cast (by simp) ⟩

/-! ## AES counter block and per-cell GenAES bridges

For the row-by-row gen flow in `frodo_mul_add_as_plus_e` (and the
column-stripe gen in `frodo_mul_add_sa_plus_e`), each call to AES is
indexed by a `(row, col)` pair encoded as the 16-byte input
`LE16(row) ‖ LE16(col) ‖ 0^96`.  These helpers name that input, the
corresponding AES output, and the per-cell `U16` extracted from the
output, so loop FCs can be stated in terms of these definitions
instead of inlining the AES expression. -/

/-- The 16-byte AES counter input for `(row, col)`: little-endian
encodes `row` and `col` as 2 bytes each, then 12 zero bytes.  Mirrors
the AES block built per j-tile by `frodo_mul_add_as_plus_e` Phase-1 gen
(Rust source: `frodo_mul_add_as_plus_e_loop0_loop0_loop0`). -/
def aesCounterBlock (row col : ℕ) : Std.Array Std.U8 16#usize :=
  ⟨[⟨BitVec.ofNat 8 (row % 256)⟩, ⟨BitVec.ofNat 8 (row / 256)⟩,
    ⟨BitVec.ofNat 8 (col % 256)⟩, ⟨BitVec.ofNat 8 (col / 256)⟩,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8],
   by simp⟩

/-- The 16-byte AES ciphertext output for `(row, col)` under the spec key
`k_spec`.  Equals `aesBlockToArray (AES.cipher input (AES.keyExpansion k_spec))`
where `input` is the spec-side rendering of `aesCounterBlock row col`. -/
noncomputable def aesEncryptedBlock
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (row col : ℕ) : Std.Array Std.U8 16#usize :=
  frodokem.aesgcm.aesBlockToArray
    (Spec.AES.cipher
      (frodokem.aesgcm.arrayToAesBlock (aesCounterBlock row col))
      (Spec.AES.keyExpansion k_spec))

/-- Per-cell runtime `U16` at column `col` (0..n) of row `row` in the
`GenAES` matrix.  Locates the AES output block for the 8-cell tile
containing `col`, then parses cell `col % 8` from it. -/
noncomputable def aesRowU16
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (row col : ℕ) : Std.U16 :=
  aesU16Cell (aesEncryptedBlock k_spec row (8 * (col / 8))) (col % 8)

/-! ### Fold-of-row-updates collapse and locality helpers

These power the `aesRowU16_genAES` bridge below.  The triple
`for hi:i for hj:j for hk:k` in `Spec.FrodoKEM.GenAES` desugars to a
triple `List.foldl`; each iteration writes a single cell `(↑x, ↑x_1 + ↑x_2)`
back to the matrix via `Vector.set!`.  Locality reduces the cell read at
`(row, col)` to the unique matching iteration. -/

namespace GenAESHelpers

variable {α : Type*}

/-- `v.set i v[i] = v` when `i < n`.  Removes a no-op cell update. -/
private theorem set_self {n : Nat} (v : Vector α n) (i : Nat) (h_i : i < n) :
    v.set i (v[i]'h_i) h_i = v := by
  apply Vector.ext; intro j hj
  rw [Vector.getElem_set h_i hj]
  split <;> rename_i hij
  · subst hij; rfl
  · rfl

/-- `set` collapses through a fold: when each iteration overwrites the
same row `i` based only on its own previous value, the fold equals one
final `set` to `i` applied to the inner fold of the row-projection.
Wraps `FoldlHelpers.foldl_set_row_collapse`. -/
private theorem foldl_set_row_collapse {n : Nat} {β : Type*}
    (l : List β) (M : Vector α n) (i : Nat) (h_i : i < n)
    (F : α → β → α) :
    l.foldl (fun b x => Vector.set b i (F (b[i]'h_i) x) h_i) M
    = Vector.set M i (l.foldl F (M[i]'h_i)) h_i :=
  FoldlHelpers.foldl_set_row_collapse l M i h_i F

/-- A fold of bound-carrying `set`-updates over an attached list of indices
not containing `t` leaves the value at `t` unchanged.  The body's bound
`x.val < n` is read off `x.property` via the supplied `h_bd`. -/
private theorem foldl_attach_set_no_touch {n : Nat} {t : Nat}
    (V : Vector α n) (l : List Nat)
    (g : α → Nat → α)
    (h_bd : ∀ x ∈ l, x < n)
    (h_t : t < n)
    (h_notin : t ∉ l) :
    ((l.attach.foldl
        (fun (b : Vector α n) (x : {a // a ∈ l}) =>
          Vector.set b x.val
            (g (b[x.val]'(h_bd _ x.property)) x.val) (h_bd _ x.property))
        V)[t]'h_t)
      = V[t]'h_t :=
  FoldlHelpers.foldl_set_local_stable l h_bd (fun i v => g v i) V t h_t h_notin

/-- After folding bound-carrying `Vector.set b x.val (g (b[x.val]'h) x.val) h`
over a no-dup attached list, the value at target `t ∈ l` is `g (V[t]'h_t) t`. -/
private theorem foldl_attach_bdepi_get_of_mem
    {n : Nat} {t : Nat}
    (V : Vector α n) (l : List Nat)
    (g : α → Nat → α)
    (h_bd : ∀ x ∈ l, x < n)
    (h_t : t < n)
    (ht : t ∈ l)
    (hnodup : l.Nodup) :
    ((l.attach.foldl
        (fun (b : Vector α n) (x : {a // a ∈ l}) =>
          Vector.set b x.val
            (g (b[x.val]'(h_bd _ x.property)) x.val) (h_bd _ x.property))
        V)[t]'h_t)
      = g (V[t]'h_t) t :=
  FoldlHelpers.foldl_set_local_distinct l h_bd hnodup (fun i v => g v i) V t h_t ht

/-- Generic "no-touch" locality with a dependent-attach body.  The body
takes the SUBTYPE element (carrying its membership proof) so that bounds
can be derived inside the call site. -/
private theorem foldl_attach_local_no_touch
    {n : Nat} {t : Nat} {β : Type*}
    (h_t : t < n)
    (V : Vector α n) (l : List β)
    (body : Vector α n → {a // a ∈ l} → Vector α n)
    (h_no_touch : ∀ V' (x : {a // a ∈ l}), (body V' x)[t]'h_t = V'[t]'h_t) :
    (l.attach.foldl body V)[t]'h_t = V[t]'h_t := by
  suffices h : ∀ (xs : List {a // a ∈ l}) (V' : Vector α n),
      V'[t]'h_t = V[t]'h_t → (xs.foldl body V')[t]'h_t = V[t]'h_t from
    h l.attach V rfl
  intro xs
  induction xs with
  | nil => intro V' hV; simpa using hV
  | cons a tail ih =>
    intro V' hV'
    apply ih
    rw [h_no_touch V' a, hV']

/-- Generic "hit" locality with a dependent-attach body: when the body
writes cell `t` to `newval` at a unique `target ∈ l` and leaves it
unchanged elsewhere, the fold's value at `t` is `newval`.

This version takes the dependent body `Vector α n → {a // a ∈ l} → ...`
so that callers may use `x.property` to discharge per-step bounds.  The
inductive proof reduces to the non-dependent case by selecting only the
prefix/suffix split at the unique occurrence of `target` and invoking
`foldl_attach_local_no_touch`.

Concretely, induct on the attach-list: the cons case splits on whether
the head subtype value equals `target`; the matching call delivers
`newval`, and the remaining tail leaves `t` unchanged via
`foldl_attach_local_no_touch`. -/
private theorem foldl_attach_local_hit
    {n : Nat} {t : Nat} {β : Type*}
    (h_t : t < n)
    (V : Vector α n) (l : List β)
    (body : Vector α n → {a // a ∈ l} → Vector α n)
    (target : β) (h_target_in : target ∈ l)
    (newval : α)
    (h_hit : ∀ V', (body V' ⟨target, h_target_in⟩)[t]'h_t = newval)
    (h_no_touch : ∀ V' (x : {a // a ∈ l}), x.val ≠ target →
                    (body V' x)[t]'h_t = V'[t]'h_t)
    (h_nodup : l.Nodup) :
    (l.attach.foldl body V)[t]'h_t = newval := by
  -- Strategy: induct on attach.  In the cons branch, distinguish whether
  -- the head subtype value equals target.  Use `Nodup` to ensure target
  -- appears at most once in the tail.
  suffices h : ∀ (xs : List {a // a ∈ l}) (V' : Vector α n),
      xs.Nodup → ⟨target, h_target_in⟩ ∈ xs →
      (xs.foldl body V')[t]'h_t = newval by
    exact h l.attach V (List.nodup_attach.mpr h_nodup) (List.mem_attach _ _)
  intro xs
  induction xs with
  | nil => intro _ _ hmem; simp at hmem
  | cons a tail ih =>
    intro V' hnd hmem
    rcases List.mem_cons.mp hmem with hat | hat
    · -- ⟨target, _⟩ = a; subsequent calls don't touch t.
      have h_a_notin_tail : a ∉ tail := (List.nodup_cons.mp hnd).1
      have h_a_val : a.val = target := by rw [← hat]
      simp only [List.foldl_cons]
      have h_no_touch' : ∀ V'' (x : {a // a ∈ l}), x ∈ tail →
                          (body V'' x)[t]'h_t = V''[t]'h_t := by
        intro V'' x hx
        apply h_no_touch
        intro heq
        apply h_a_notin_tail
        have h_x_eq_a : x = a := Subtype.ext (heq.trans h_a_val.symm)
        exact h_x_eq_a ▸ hx
      have hbody : (body V' a)[t]'h_t = newval := by
        rw [← hat]; exact h_hit V'
      have h_stable : ∀ (ys : List {a // a ∈ l}) (W : Vector α n),
          (∀ V'' (x : {a // a ∈ l}), x ∈ ys →
              (body V'' x)[t]'h_t = V''[t]'h_t) →
          (ys.foldl body W)[t]'h_t = W[t]'h_t := by
        intro ys
        induction ys with
        | nil => intros; rfl
        | cons b bs ih2 =>
          intro W hh
          simp only [List.foldl_cons]
          rw [ih2 (body W b) (fun V'' x hx => hh V'' x (List.mem_cons_of_mem _ hx))]
          exact hh _ b List.mem_cons_self
      rw [h_stable tail (body V' a) h_no_touch', hbody]
    · -- ⟨target, _⟩ ∈ tail; recurse via ih.
      simp only [List.foldl_cons]
      exact ih (body V' a) (List.nodup_cons.mp hnd).2 hat

/-- Inner-loop hit: the unit-stride fold over `range' 0 8` writes cell `col`
at the unique `k = col - j` when `j ≤ col < j + 8`. -/
private theorem inner_foldl_hit {n : Nat} {j col : Nat}
    (h_col : col < n) (h_lo : j ≤ col) (h_hi : col < j + 8)
    (h_room : j + 8 ≤ n)
    (R : Vector α n) (val : Nat → α) :
    ((List.range' 0 8).attach.foldl
      (fun (r' : Vector α n) (x_2 : {a // a ∈ List.range' 0 8}) =>
        Vector.set r' (j + x_2.val) (val x_2.val)
          (by have := x_2.property; rw [List.mem_range'_1] at this; omega))
      R)[col]'h_col = val (col - j) := by
  refine foldl_attach_local_hit (n := n) (t := col) h_col
    R (List.range' 0 8)
    (fun (V' : Vector α n) (x : {a // a ∈ List.range' 0 8}) =>
      Vector.set V' (j + x.val) (val x.val)
        (by have := x.property; rw [List.mem_range'_1] at this; omega))
    (col - j) ?_ (val (col - j)) ?_ ?_ List.nodup_range'
  · rw [List.mem_range'_1]; omega
  · intro V'
    have heq : j + (col - j) = col := by omega
    show (Vector.set V' (j + (col - j)) _ _)[col]'h_col = _
    rw [Vector.getElem_set _ h_col, if_pos heq]
  · intro V' x hne
    have hxne : j + x.val ≠ col := by intro hh; apply hne; omega
    show (Vector.set V' (j + x.val) _ _)[col]'h_col = V'[col]'h_col
    rw [Vector.getElem_set _ h_col, if_neg hxne]

/-- Inner-loop no-touch: when `col ∉ [j, j+8)`, the inner fold leaves `col`
unchanged. -/
private theorem inner_foldl_no_touch {n : Nat} {j col : Nat}
    (h_col : col < n)
    (h_lo_or_hi : col < j ∨ j + 8 ≤ col)
    (h_room : j + 8 ≤ n)
    (R : Vector α n) (val : Nat → α) :
    ((List.range' 0 8).attach.foldl
      (fun (r' : Vector α n) (x_2 : {a // a ∈ List.range' 0 8}) =>
        Vector.set r' (j + x_2.val) (val x_2.val)
          (by have := x_2.property; rw [List.mem_range'_1] at this; omega))
      R)[col]'h_col = R[col]'h_col := by
  refine foldl_attach_local_no_touch (n := n) (t := col) h_col
    R (List.range' 0 8)
    (fun (V' : Vector α n) (x : {a // a ∈ List.range' 0 8}) =>
      Vector.set V' (j + x.val) (val x.val)
        (by have := x.property; rw [List.mem_range'_1] at this; omega)) ?_
  intro V' x
  have hxmem := x.property
  rw [List.mem_range'_1] at hxmem
  have hxne : j + x.val ≠ col := by rcases h_lo_or_hi with h | h <;> omega
  show (Vector.set V' (j + x.val) _ _)[col]'h_col = V'[col]'h_col
  rw [Vector.getElem_set _ h_col, if_neg hxne]

/-- Outer-body row-collapse: a middle+inner fold whose body always writes
back to the SAME row `i` of the matrix collapses to a single
`Vector.set V i (...) h_i` where the inner fold runs on the row vector.
Two applications of `foldl_set_row_collapse`. -/
private theorem outer_body_collapse {n : Nat} {β1 β2 : Type*}
    (i : Nat) (h_i : i < n) (V : Vector α n)
    (middle : List β1) (inner : List β2)
    (row_body : α → β1 → β2 → α) :
    middle.foldl (fun (b' : Vector α n) (x_1 : β1) =>
      inner.foldl (fun (b'' : Vector α n) (x_2 : β2) =>
        Vector.set b'' i (row_body (b''[i]'h_i) x_1 x_2) h_i) b') V
    = Vector.set V i (middle.foldl (fun (r : α) (x_1 : β1) =>
        inner.foldl (fun (r' : α) (x_2 : β2) => row_body r' x_1 x_2) r)
          (V[i]'h_i)) h_i := by
  have h_inner : ∀ (b' : Vector α n) (x_1 : β1),
      inner.foldl (fun (b'' : Vector α n) (x_2 : β2) =>
        Vector.set b'' i (row_body (b''[i]'h_i) x_1 x_2) h_i) b'
      = Vector.set b' i (inner.foldl
          (fun (r' : α) (x_2 : β2) => row_body r' x_1 x_2) (b'[i]'h_i)) h_i := by
    intro b' x_1
    exact foldl_set_row_collapse inner b' i h_i (fun r' x_2 => row_body r' x_1 x_2)
  rw [show (fun (b' : Vector α n) (x_1 : β1) =>
        inner.foldl (fun (b'' : Vector α n) (x_2 : β2) =>
          Vector.set b'' i (row_body (b''[i]'h_i) x_1 x_2) h_i) b')
      = (fun (b' : Vector α n) (x_1 : β1) =>
        Vector.set b' i (inner.foldl
          (fun (r' : α) (x_2 : β2) => row_body r' x_1 x_2) (b'[i]'h_i)) h_i) from by
    funext b' x_1; exact h_inner b' x_1]
  exact foldl_set_row_collapse middle V i h_i
    (fun r x_1 => inner.foldl (fun r' x_2 => row_body r' x_1 x_2) r)

/-- Bound helper used by the `middle_foldl_at_col` body: combines a
stride-8 outer index `j ∈ range' 0 (n/8) 8` and a unit-stride inner
index `k ∈ range' 0 8` to prove `j + k < n` under `8 ∣ n`. -/
private theorem middle_inner_bd {n j k : Nat} (h_div : 8 ∣ n)
    (hj_mem : j ∈ List.range' 0 (n/8) 8)
    (hk_mem : k ∈ List.range' 0 8) :
    j + k < n := by
  rw [List.mem_range'] at hj_mem
  rw [List.mem_range'_1] at hk_mem
  obtain ⟨q, hq, hje⟩ := hj_mem
  have hje' : j = 8 * q := by omega
  have h_n_eq : n / 8 * 8 = n := Nat.div_mul_cancel h_div
  have h_mul : (q + 1) * 8 ≤ n / 8 * 8 := Nat.mul_le_mul_right 8 hq
  rw [h_n_eq] at h_mul
  have : j + 8 ≤ n := by rw [hje']; omega
  omega

/-- Middle-loop locality at column `col` (assuming `8 ∣ n`).  The middle
fold (stride 8) composed with the inner fold reduces to a single cell value
at `(8 * (col / 8), col % 8)`. -/
private theorem middle_foldl_at_col {n : Nat} {col : Nat}
    (h_col : col < n) (h_div : 8 ∣ n)
    (R : Vector α n) (val_at : Nat → Nat → α) :
    ((List.range' 0 (n/8) 8).attach.foldl
      (fun (r : Vector α n) (j : {a // a ∈ List.range' 0 (n/8) 8}) =>
        (List.range' 0 8).attach.foldl
          (fun (r' : Vector α n) (k : {a // a ∈ List.range' 0 8}) =>
            Vector.set r' (j.val + k.val) (val_at j.val k.val)
              (middle_inner_bd (n := n) (h_div := h_div) j.property k.property))
          r)
      R)[col]'h_col = val_at (8 * (col / 8)) (col % 8) := by
  have h_col_div : col / 8 < n / 8 := Nat.div_lt_div_of_lt_of_dvd h_div h_col
  refine foldl_attach_local_hit (n := n) (t := col) h_col
    R (List.range' 0 (n/8) 8)
    (fun (V' : Vector α n) (x : {a // a ∈ List.range' 0 (n/8) 8}) =>
      (List.range' 0 8).attach.foldl
        (fun (r' : Vector α n) (k : {a // a ∈ List.range' 0 8}) =>
          Vector.set r' (x.val + k.val) (val_at x.val k.val)
            (middle_inner_bd (n := n) (h_div := h_div) x.property k.property)) V')
    (8 * (col / 8)) ?_ (val_at (8 * (col / 8)) (col % 8)) ?_ ?_
    (List.nodup_range' (s := 0) (n := n / 8) (step := 8) (by decide))
  · rw [List.mem_range']
    refine ⟨col / 8, h_col_div, ?_⟩; ring
  · intro V'
    have h_lo : 8 * (col / 8) ≤ col := by have := Nat.div_add_mod col 8; omega
    have h_hi : col < 8 * (col / 8) + 8 := by
      have := Nat.div_add_mod col 8
      have : col % 8 < 8 := Nat.mod_lt _ (by decide)
      omega
    have h_room : 8 * (col / 8) + 8 ≤ n := by
      have hpair : 8 * (col / 8) + 8 = (col / 8 + 1) * 8 := by ring
      rw [hpair]
      have : col / 8 + 1 ≤ n / 8 := h_col_div
      have h_mul : (col / 8 + 1) * 8 ≤ n / 8 * 8 := Nat.mul_le_mul_right 8 this
      rw [Nat.div_mul_cancel h_div] at h_mul
      exact h_mul
    have hres := inner_foldl_hit (n := n) (j := 8 * (col / 8)) (col := col)
                  h_col h_lo h_hi h_room V' (val_at (8 * (col / 8)))
    have heq_mod : col - 8 * (col / 8) = col % 8 := by
      have := Nat.div_add_mod col 8; omega
    rw [hres, heq_mod]
  · intro V' x hne
    have hx_mem := x.property
    rw [List.mem_range'] at hx_mem
    obtain ⟨i, hi, hxe⟩ := hx_mem
    have hxe' : x.val = 8 * i := by omega
    have hi_ne : i ≠ col / 8 := fun heq => hne (by subst heq; omega)
    have h_no : col < x.val ∨ x.val + 8 ≤ col := by
      have h_lo_self : 8 * (col / 8) ≤ col := by have := Nat.div_add_mod col 8; omega
      have h_hi_self : col < 8 * (col / 8) + 8 := by
        have := Nat.div_add_mod col 8
        have : col % 8 < 8 := Nat.mod_lt _ (by decide)
        omega
      rcases Nat.lt_or_ge i (col / 8) with hlt | hge
      · right; omega
      · left
        have : i ≥ col / 8 + 1 := by omega
        omega
    have h_room : x.val + 8 ≤ n := by
      have hpair : x.val + 8 = (i + 1) * 8 := by rw [hxe']; ring
      rw [hpair]
      have : i + 1 ≤ n / 8 := hi
      have h_mul : (i + 1) * 8 ≤ n / 8 * 8 := Nat.mul_le_mul_right 8 this
      rw [Nat.div_mul_cancel h_div] at h_mul
      exact h_mul
    exact inner_foldl_no_touch (n := n) (j := x.val) (col := col) h_col h_no h_room
            V' (val_at x.val)

/-- Parameterized middle-loop locality: same as `middle_foldl_at_col`, but
the middle-list size is a parameter `m` equal to `n / 8` via the hypothesis
`h_m`.  Lets callers handle the unreduced Aeneas-SRRange size
`(n + 8 - 1) / 8` without rewriting under a dependent `.attach`.

The body's bound discharger is also a parameter `h_bd`, so callers do not
need to match `middle_inner_bd` syntactically; proof irrelevance discharges
the difference at the final `rfl`. -/
private theorem middle_foldl_at_col_param {n : Nat} {col m : Nat}
    (h_col : col < n) (h_div : 8 ∣ n) (h_m : m = n / 8)
    (R : Vector α n) (val_at : Nat → Nat → α)
    (h_bd : ∀ j ∈ List.range' 0 m 8, ∀ k ∈ List.range' 0 8, j + k < n) :
    ((List.range' 0 m 8).attach.foldl
      (fun (r : Vector α n) (j : {a // a ∈ List.range' 0 m 8}) =>
        (List.range' 0 8).attach.foldl
          (fun (r' : Vector α n) (k : {a // a ∈ List.range' 0 8}) =>
            Vector.set r' (j.val + k.val) (val_at j.val k.val)
              (h_bd j.val j.property k.val k.property))
          r)
      R)[col]'h_col = val_at (8 * (col / 8)) (col % 8) := by
  subst h_m
  exact middle_foldl_at_col h_col h_div R val_at

/-- Subtype-indexed variant of `middle_foldl_at_col_param`: the value
function `val_at` receives both `j` and `k` as Subtypes (carrying their
membership proofs), so callers can construct values that depend on the
membership proof — without needing to be defined for arbitrary `ℕ`.

Uses the same `f_total` recipe as `FoldlHelpers.foldl_set_distinct_sub`:
the "else" branch of the `dite` falls back to a known in-list element
(`⟨8 * (col / 8), h_8col_mem⟩, ⟨col % 8, h_mod_mem⟩`) — no fresh "default"
needed, so no `?.getD default` style dodge. -/
private theorem middle_foldl_at_col_param_sub {n : Nat} {col m : Nat}
    (h_col : col < n) (h_div : 8 ∣ n) (h_m : m = n / 8)
    (R : Vector α n)
    (val_at : {a // a ∈ List.range' 0 m 8} → {a // a ∈ List.range' 0 8} → α)
    (h_bd : ∀ j ∈ List.range' 0 m 8, ∀ k ∈ List.range' 0 8, j + k < n)
    (h_8col_mem : 8 * (col / 8) ∈ List.range' 0 m 8)
    (h_mod_mem : col % 8 ∈ List.range' 0 8) :
    ((List.range' 0 m 8).attach.foldl
      (fun (r : Vector α n) (j : {a // a ∈ List.range' 0 m 8}) =>
        (List.range' 0 8).attach.foldl
          (fun (r' : Vector α n) (k : {a // a ∈ List.range' 0 8}) =>
            Vector.set r' (j.val + k.val) (val_at j k)
              (h_bd j.val j.property k.val k.property))
          r)
      R)[col]'h_col = val_at ⟨8 * (col / 8), h_8col_mem⟩ ⟨col % 8, h_mod_mem⟩ := by
  classical
  let val_at_nat : ℕ → ℕ → α := fun j k =>
    if h_j : j ∈ List.range' 0 m 8 then
      if h_k : k ∈ List.range' 0 8 then val_at ⟨j, h_j⟩ ⟨k, h_k⟩
      else val_at ⟨8 * (col / 8), h_8col_mem⟩ ⟨col % 8, h_mod_mem⟩
    else val_at ⟨8 * (col / 8), h_8col_mem⟩ ⟨col % 8, h_mod_mem⟩
  have h_body_eq :
      (fun (r : Vector α n) (j : {a // a ∈ List.range' 0 m 8}) =>
        (List.range' 0 8).attach.foldl
          (fun (r' : Vector α n) (k : {a // a ∈ List.range' 0 8}) =>
            Vector.set r' (j.val + k.val) (val_at j k)
              (h_bd j.val j.property k.val k.property))
          r)
      = (fun (r : Vector α n) (j : {a // a ∈ List.range' 0 m 8}) =>
        (List.range' 0 8).attach.foldl
          (fun (r' : Vector α n) (k : {a // a ∈ List.range' 0 8}) =>
            Vector.set r' (j.val + k.val) (val_at_nat j.val k.val)
              (h_bd j.val j.property k.val k.property))
          r) := by
    funext r j
    congr 1
    funext r' k
    congr 1
    have hj : (↑j : ℕ) ∈ List.range' 0 m 8 := j.property
    have hk : (↑k : ℕ) ∈ List.range' 0 8 := k.property
    show val_at j k = val_at_nat ↑j ↑k
    simp only [val_at_nat, dif_pos hj, dif_pos hk]
  rw [h_body_eq, middle_foldl_at_col_param h_col h_div h_m R val_at_nat h_bd]
  simp [val_at_nat, h_8col_mem]
end GenAESHelpers

/-! ### First-order matrix-row collapse for Encode

`Encode_set_row_collapse_pure_col` is a *first-order* variant of
`GenAESHelpers.foldl_set_row_collapse`, specialised so that the per-iteration
value at column `x.val` depends only on the column index — not on the running
row.  Two benefits over the generic helper:

* The value function `V : ℕ → α` is **applied directly to the bound variable**
  `x.val`, so Lean only has to do *first-order* unification (no HO matching
  of an `α → β → α` accumulator-and-key body).
* The bound proof `h_lst_bd _ x.property` is shared between the LHS and RHS
  bodies, so proof-irrelevance discharges all `Vector.set`-bound obligations
  in a single `isDefEq` per `Prop`.

Used by `Encode_getElem` to collapse the middle foldl of `Encode sl b`
without exhausting the `whnf` heartbeat budget that the generic helper hits
when its `F` body contains the inner-sum lambda. -/
private theorem Encode_set_row_collapse_pure_col {n ncol : ℕ} {α : Type*}
    (l : List ℕ) (M : Vector (Vector α ncol) n) (i : ℕ) (h_i : i < n)
    (V : ℕ → α) (h_lst_bd : ∀ y ∈ l, y < ncol) :
    l.attach.foldl
      (fun (b : Vector (Vector α ncol) n) (x : {a // a ∈ l}) =>
        Vector.set b i ((b[i]'h_i).set x.val (V x.val) (h_lst_bd _ x.property)) h_i)
      M
    = Vector.set M i
        (l.attach.foldl
          (fun (r : Vector α ncol) (x : {a // a ∈ l}) =>
            r.set x.val (V x.val) (h_lst_bd _ x.property))
          (M[i]'h_i))
        h_i :=
  FoldlHelpers.foldl_set_row_collapse l.attach M i h_i
    (fun r (x : {a // a ∈ l}) => r.set x.val (V x.val) (h_lst_bd _ x.property))

/-- `encode_triple_foldl_get` hoists the heavy elaboration cost of extracting
cell `(i, j)` from the triple-foldl produced by `Spec.FrodoKEM.Encode`.

The statement parameterises by an arbitrary cell-value function `g : ℕ → ℕ → α`
so the helper's type elaborates once at top-level; downstream callers like
`Encode_getElem` invoke it with `g := fun i' j' => ec sl (inner_sum i' j')`
and only pay the cheap unification cost.

Proof outline (three composable steps):
1. Collapse the middle foldl via `FoldlHelpers.foldl_set_row_collapse` inside
   `foldl_body_congr`.  After this, the outer foldl body has the
   `Vector.set b x.val (g_outer x.val b[x.val]) _` shape.
2. Extract row `i` via `FoldlHelpers.matrix_row_attach_foldl_get`.
3. Extract column `j` via `FoldlHelpers.foldl_set_distinct`. -/
theorem encode_triple_foldl_get
    {n m : ℕ} {α : Type*}
    (i j : ℕ) (hi : i < n) (hj : j < m)
    (h_outer_bound : ∀ x ∈ List.range' 0 n, x < n)
    (h_inner_bound : ∀ x ∈ List.range' 0 m, x < m)
    (h_i_mem : i ∈ List.range' 0 n)
    (h_j_mem : j ∈ List.range' 0 m)
    (g : {a // a ∈ List.range' 0 n} → {a // a ∈ List.range' 0 m} → α)
    (M_init : Vector (Vector α m) n) :
    (((List.range' 0 n).attach.foldl
        (fun (b_1 : Vector (Vector α m) n) (x : {a // a ∈ List.range' 0 n}) =>
          (List.range' 0 m).attach.foldl
            (fun (b_2 : Vector (Vector α m) n) (x_1 : {a // a ∈ List.range' 0 m}) =>
              b_2.set x.val
                ((b_2[x.val]'(h_outer_bound _ x.property)).set x_1.val
                  (g x x_1) (h_inner_bound _ x_1.property))
                (h_outer_bound _ x.property))
            b_1)
        M_init)[i]'hi)[j]'hj
    = g ⟨i, h_i_mem⟩ ⟨j, h_j_mem⟩ := by
  rw [FoldlHelpers.foldl_body_congr
    (g := fun b_1 x =>
      b_1.set x.val
        ((List.range' 0 m).attach.foldl
          (fun r x_1 => r.set x_1.val (g x x_1) (h_inner_bound _ x_1.property))
          (b_1[x.val]'(h_outer_bound _ x.property)))
        (h_outer_bound _ x.property))]
  · rw [FoldlHelpers.matrix_row_attach_foldl_get_sub
        (lst := List.range' 0 n) (h_lst := h_outer_bound)
        (h_dist := List.nodup_range' ..)
        (g := fun x row =>
          (List.range' 0 m).attach.foldl
            (fun r x_1 => r.set x_1.val (g x x_1) (h_inner_bound _ x_1.property))
            row)
        (h_in := h_i_mem)]
    rw [FoldlHelpers.foldl_set_distinct_sub (List.range' 0 m) h_inner_bound
        (List.nodup_range' ..)
        (fun x_1 => g ⟨i, h_i_mem⟩ x_1) _ j hj h_j_mem]
  · intro x _ b
    exact FoldlHelpers.foldl_set_row_collapse (List.range' 0 m).attach b x.val
      (h_outer_bound _ x.property)
      (fun r x_1 => r.set x_1.val (g x x_1) (h_inner_bound _ x_1.property))

private theorem aesCounterBlock_eq_lit (row col : ℕ) :
    frodokem.aesgcm.arrayToAesBlock (aesCounterBlock row col) =
    (⟨#[BitVec.ofNat 8 (row % 256), BitVec.ofNat 8 (row / 256),
       BitVec.ofNat 8 (col % 256), BitVec.ofNat 8 (col / 256),
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩ : Vector (BitVec 8) 16) := by
  apply Vector.ext
  intro i hi
  simp only [frodokem.aesgcm.arrayToAesBlock, aesCounterBlock, Vector.getElem_ofFn]
  interval_cases i <;> rfl

private theorem toLE16_append_replicate_eq_lit
    (row col : ℕ) (hr : row < 2^16) (hc : col < 2^16) :
    Vector.append (Vector.append (toLE16 row) (toLE16 col)) (Vector.replicate 12 0) =
    (⟨#[BitVec.ofNat 8 (row % 256), BitVec.ofNat 8 (row / 256),
       BitVec.ofNat 8 (col % 256), BitVec.ofNat 8 (col / 256),
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩ : Vector (BitVec 8) 16) := by
  have h_row : toLE16 row = ⟨#[BitVec.ofNat 8 (row % 256), BitVec.ofNat 8 (row / 256)], rfl⟩ := by
    simp [toLE16]; intro h; omega
  have h_col : toLE16 col = ⟨#[BitVec.ofNat 8 (col % 256), BitVec.ofNat 8 (col / 256)], rfl⟩ := by
    simp [toLE16]; intro h; omega
  rw [h_row, h_col]
  rfl

/-- AES bridge 1: `arrayToAesBlock` of `aesCounterBlock` is the spec-side
`toLE16 row ‖ toLE16 col ‖ 0^96` block. -/
private theorem arrayToAesBlock_aesCounterBlock
    (row col : ℕ) (hr : row < 2^16) (hc : col < 2^16) :
    frodokem.aesgcm.arrayToAesBlock (aesCounterBlock row col) =
      Vector.append (Vector.append (toLE16 row) (toLE16 col)) (Vector.replicate 12 0) := by
  rw [aesCounterBlock_eq_lit, toLE16_append_replicate_eq_lit row col hr hc]

/-- AES bridge 2: indexing into `aesBlockToArray b` via `!`-fallback returns
the underlying byte. -/
private theorem aesBlockToArray_val_getElem!_bv
    (b : Spec.AES.Block) (i : ℕ) (hi : i < 16) :
    (↑(frodokem.aesgcm.aesBlockToArray b) : List Std.U8)[i]!.bv = b[i] := by
  simp only [frodokem.aesgcm.aesBlockToArray]
  show ((Array.ofFn fun (j : Fin 16) => (⟨b[j.val]⟩ : Std.U8)).toList[i]!).bv = b[i]
  rw [Array.toList_ofFn]
  interval_cases i <;> rfl

/-- AES bridge 2 (val form): same as above but indexing via `.val`. -/
private theorem aesBlockToArray_val_getElem!_val
    (b : Spec.AES.Block) (i : ℕ) (hi : i < 16) :
    (frodokem.aesgcm.aesBlockToArray b).val[i]!.val = b[i].toNat := by
  have := aesBlockToArray_val_getElem!_bv b i hi
  show (↑(frodokem.aesgcm.aesBlockToArray b) : List Std.U8)[i]!.val = b[i].toNat
  rw [show ((↑(frodokem.aesgcm.aesBlockToArray b) : List Std.U8)[i]!).val =
          ((↑(frodokem.aesgcm.aesBlockToArray b) : List Std.U8)[i]!).bv.toNat from rfl]
  rw [this]

/-- AES bridge 3: the `u16ToZq` projection of `aesU16Cell` on an
`aesBlockToArray`-wrapped AES output reduces to the `(b[2k].val + b[2k+1].val * 256) % q`
formula in `Spec.FrodoKEM.GenAES`. Self-contained so that elaboration of the
main `aesRowU16_genAES` proof does not have to redo the byte-bridge work in
the heavyweight outer context. -/
private theorem aesU16Cell_bridge (sl : SecurityLevel) (blk : Spec.AES.Block)
    (k : ℕ) (hk : k < 8) :
    u16ToZq sl (aesU16Cell (frodokem.aesgcm.aesBlockToArray blk) k) =
    ↑((blk[2*k]!.val + blk[2*k+1]!.val * 256) % q sl) := by
  have h_2k : 2 * k < 16 := by omega
  have h_2k1 : 2 * k + 1 < 16 := by omega
  have hb1 : (frodokem.aesgcm.aesBlockToArray blk).val[2*k]!.bv = blk[2*k] := by
    show (↑(frodokem.aesgcm.aesBlockToArray blk) : List Std.U8)[2*k]!.bv = blk[2*k]
    exact aesBlockToArray_val_getElem!_bv blk (2 * k) h_2k
  have hb2 : (frodokem.aesgcm.aesBlockToArray blk).val[2*k+1]!.bv = blk[2*k+1] := by
    show (↑(frodokem.aesgcm.aesBlockToArray blk) : List Std.U8)[2*k+1]!.bv = blk[2*k+1]
    exact aesBlockToArray_val_getElem!_bv blk (2 * k + 1) h_2k1
  -- Local little-endian byte-to-bitvector identity, kept here so this
  -- foundation file has no dependency on unrelated proof modules.
  have h_cons : ∀ (b : _root_.BitVec 8) (rest : List Byte),
      (_root_.BitVec.fromLEBytes (b :: rest)).toNat =
        b.toNat + 256 * (_root_.BitVec.fromLEBytes rest).toNat := by
    intro b rest
    simp only [_root_.BitVec.fromLEBytes, List.length_cons]
    simp only [_root_.BitVec.toNat_or, _root_.BitVec.toNat_shiftLeft,
               _root_.BitVec.toNat_setWidth]
    have hb : b.toNat < 2 ^ (8 * (rest.length + 1)) := by
      have hb' := b.isLt
      have h2 : (2 : Nat)^8 ≤ 2^(8 * (rest.length + 1)) :=
        Nat.pow_le_pow_right (by decide) (by scalar_tac)
      scalar_tac
    have hr_lt : (_root_.BitVec.fromLEBytes rest).toNat < 2 ^ (8 * rest.length) :=
      (_root_.BitVec.fromLEBytes rest).isLt
    have hr : (_root_.BitVec.fromLEBytes rest).toNat < 2 ^ (8 * (rest.length + 1)) := by
      have h2 : (2 : Nat)^(8 * rest.length) ≤ 2^(8 * (rest.length + 1)) :=
        Nat.pow_le_pow_right (by decide) (by scalar_tac)
      scalar_tac
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hr]
    have hsl : (_root_.BitVec.fromLEBytes rest).toNat <<< 8 <
               2 ^ (8 * (rest.length + 1)) := by
      rw [Nat.shiftLeft_eq]
      have hpow : (2 : Nat)^(8 * rest.length) * 2^8 = 2^(8 * (rest.length + 1)) := by
        rw [show 8 * (rest.length + 1) = 8 * rest.length + 8 from by scalar_tac,
            Nat.pow_add]
      have h3 : (_root_.BitVec.fromLEBytes rest).toNat * 2^8 < 2^(8*rest.length) * 2^8 :=
        (Nat.mul_lt_mul_right (by decide : (0:Nat) < 2^8)).mpr hr_lt
      scalar_tac
    rw [Nat.mod_eq_of_lt hsl]
    rw [Nat.lor_comm]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 8)
          (a := (_root_.BitVec.fromLEBytes rest).toNat) b.isLt]
    rw [Nat.shiftLeft_eq]
    ring
  have h_2byte_toNat : ∀ (a b : _root_.BitVec 8),
      (_root_.BitVec.fromLEBytes [a, b]).toNat = a.toNat + 256 * b.toNat := by
    intro a b
    rw [h_cons, h_cons]
    simp [_root_.BitVec.fromLEBytes]
  have h_cell : aesU16Cell (frodokem.aesgcm.aesBlockToArray blk) k =
                (⟨((BitVec.fromLEBytes [blk[2*k], blk[2*k+1]]).cast (by simp) :
                  BitVec UScalarTy.U16.numBits)⟩ : Std.U16) := by
    unfold aesU16Cell
    rw [← hb1, ← hb2]
  rw [h_cell]
  unfold u16ToZq
  -- (.val) of the explicit constructor reduces to .toNat of the cast.
  show ZMod.cast (n := UInt16.size)
        ((BitVec.fromLEBytes [blk[2*k], blk[2*k+1]]).cast (by simp) :
          BitVec UScalarTy.U16.numBits).toNat = _
  rw [BitVec.toNat_cast, h_2byte_toNat]
  have hh1 : blk[2*k]!.val = blk[2*k].toNat := by
    rw [show blk[2*k]! = blk[2*k] from getElem!_pos blk (2*k) h_2k]
  have hh2 : blk[2*k+1]!.val = blk[2*k+1].toNat := by
    rw [show blk[2*k+1]! = blk[2*k+1] from getElem!_pos blk (2*k+1) h_2k1]
  have hdvd : (q sl : ℕ) ∣ UInt16.size := by cases sl <;> decide
  rw [ZMod.cast_natCast hdvd, hh1, hh2, ← ZMod.natCast_mod]
  ring_nf

/-! ### `aesRowU16_genAES` — main bridge: runtime per-cell U16 ↔ spec GenAES cell

**Bridge:** the `u16ToZq` projection of `aesRowU16` at `(row, col)`
equals the `(row, col)`-cell of `GenAES sl seedA` when the spec key
equals the seed.  This is the single non-trivial link between the
runtime gen-loop FCs (which state per-cell results in `U16`) and the
spec-level `GenAES sl seedA` matrix used by the leaf wrappers of
`frodo_mul_add_as_plus_e` and `frodo_mul_add_sa_plus_e`.

**Equivalence to Son's axioms**: this single theorem replaces Son's
`encrypt_block_genA + genA_eq_gen` axiom pair
(`~/crypto/FrodoKEM_on_Rust/lean/Axioms/GenA.lean`).  He axiomatises
the AES↔matrix-entry correspondence against an opaque `genA` matrix;
we prove it against the concrete computable `Spec.FrodoKEM.GenAES`
definition.

**Proof structure** (strict-form rewrite — no `[]!`, no `set!`):

1. Closed cell-form helper `GenAES_getElem_eq` encapsulates the
   triple-`List.foldl` locality work (outer→row, middle×inner→cell)
   using the strict GenAESHelpers stack (`outer_body_collapse`,
   `foldl_attach_bdepi_get_of_mem`, `middle_foldl_at_col_param`).

2. Leaf `aesRowU16_genAES` is a thin bridge: rewrite via the helper,
   then `arrayToAesBlock_aesCounterBlock` + `aesU16Cell_bridge` to
   match the runtime side. -/
set_option maxHeartbeats 1000000 in
/-- `genAES_triple_foldl_get`: abstract triple-foldl extraction for the
`Spec.FrodoKEM.GenAES` shape (outer + stride-8 middle + unit-stride inner,
body writes cell `(x, x_1 + x_2)`).  Parameterised by an arbitrary
`g : {row} → {j} → {k} → α` so the helper elaborates without ever touching
the concrete AES expression downstream.  Mirrors `encode_triple_foldl_get`. -/
private theorem genAES_triple_foldl_get
    {n m : ℕ} {α : Type*}
    (row col : ℕ) (h_row : row < n) (h_col : col < n)
    (h_div : 8 ∣ n) (h_m : m = n / 8)
    (h_outer_bd : ∀ x ∈ List.range' 0 n, x < n)
    (h_bd : ∀ j ∈ List.range' 0 m 8, ∀ k ∈ List.range' 0 8, j + k < n)
    (h_row_mem : row ∈ List.range' 0 n)
    (h_8col_mem : 8 * (col / 8) ∈ List.range' 0 m 8)
    (h_mod_mem : col % 8 ∈ List.range' 0 8)
    (g : {a // a ∈ List.range' 0 n} →
         {a // a ∈ List.range' 0 m 8} →
         {a // a ∈ List.range' 0 8} → α)
    (M_init : Vector (Vector α n) n) :
    (((List.range' 0 n).attach.foldl
        (fun (b : Vector (Vector α n) n) (x : {a // a ∈ List.range' 0 n}) =>
          (List.range' 0 m 8).attach.foldl
            (fun (b_1 : Vector (Vector α n) n)
                 (x_1 : {a // a ∈ List.range' 0 m 8}) =>
              (List.range' 0 8).attach.foldl
                (fun (b_2 : Vector (Vector α n) n)
                     (x_2 : {a // a ∈ List.range' 0 8}) =>
                  Vector.set b_2 x.val
                    ((b_2[x.val]'(h_outer_bd _ x.property)).set
                      (x_1.val + x_2.val) (g x x_1 x_2)
                      (h_bd _ x_1.property _ x_2.property))
                    (h_outer_bd _ x.property))
                b_1)
            b)
        M_init)[row]'h_row)[col]'h_col
    = g ⟨row, h_row_mem⟩ ⟨8 * (col / 8), h_8col_mem⟩ ⟨col % 8, h_mod_mem⟩ := by
  -- Step A: collapse middle×inner body via outer_body_collapse under foldl_body_congr.
  rw [FoldlHelpers.foldl_body_congr
      (g := fun b (x : {a // a ∈ List.range' 0 n}) =>
        Vector.set b x.val
          ((List.range' 0 m 8).attach.foldl
            (fun r (x_1 : {a // a ∈ List.range' 0 m 8}) =>
              (List.range' 0 8).attach.foldl
                (fun r' (x_2 : {a // a ∈ List.range' 0 8}) =>
                  Vector.set r' (x_1.val + x_2.val) (g x x_1 x_2)
                    (h_bd _ x_1.property _ x_2.property))
                r)
            (b[x.val]'(h_outer_bd _ x.property)))
          (h_outer_bd _ x.property))]
  · -- Step B: extract row `row` via matrix_row_attach_foldl_get_sub.
    rw [FoldlHelpers.matrix_row_attach_foldl_get_sub
          (lst := List.range' 0 n) (h_lst := h_outer_bd)
          (h_dist := List.nodup_range' ..)
          (g := fun (x : {a // a ∈ List.range' 0 n}) rv =>
            (List.range' 0 m 8).attach.foldl
              (fun r (x_1 : {a // a ∈ List.range' 0 m 8}) =>
                (List.range' 0 8).attach.foldl
                  (fun r' (x_2 : {a // a ∈ List.range' 0 8}) =>
                    Vector.set r' (x_1.val + x_2.val) (g x x_1 x_2)
                      (h_bd _ x_1.property _ x_2.property))
                  r)
              rv)
          (h_in := h_row_mem)]
    -- Step C: apply middle_foldl_at_col_param_sub at column `col`.
    rw [GenAESHelpers.middle_foldl_at_col_param_sub h_col h_div h_m
          (M_init[row]'h_row)
          (fun x_1 x_2 => g ⟨row, h_row_mem⟩ x_1 x_2)
          h_bd h_8col_mem h_mod_mem]
  · -- Discharge foldl_body_congr: bodies match via outer_body_collapse.
    intro x _ b
    exact GenAESHelpers.outer_body_collapse x.val (h_outer_bd _ x.property) b
      (List.range' 0 m 8).attach (List.range' 0 8).attach
      (fun (r : Vector α n) x_1 x_2 =>
        Vector.set r (x_1.val + x_2.val) (g x x_1 x_2)
          (h_bd _ x_1.property _ x_2.property))

/-- **Closed cell-form for `Spec.FrodoKEM.GenAES`.**  Mirrors the
`Encode_getElem` pattern but for the triple-loop `GenAES` with stride-8
middle.  Encapsulates the locality work (outer fold → row extract,
middle×inner fold → cell extract) so call sites can just `rw` it.

The RHS uses strict `[2 * (col % 8)]` indexing on the AES output `𝔹 16`
(bound proof bundled inline) so the helper has no `[]!`. -/
private theorem GenAES_getElem_eq (sl : SecurityLevel) (seedA : 𝔹 16)
    (row col : ℕ) (h_row : row < n sl) (h_col : col < n sl)
    (h_mod : n sl % 8 = 0) :
    ((Spec.FrodoKEM.GenAES sl seedA)[row]'h_row)[col]'h_col =
    (let k : ℕ := col % 8
     let j : ℕ := 8 * (col / 8)
     let blk := AES128 seedA
       (Vector.append (Vector.append (toLE16 row) (toLE16 j)) (Vector.replicate 12 0))
     ((((blk[2 * k]'(by have : k < 8 := Nat.mod_lt _ (by decide); omega)).val
        + (blk[2 * k + 1]'(by have : k < 8 := Nat.mod_lt _ (by decide); omega)).val * 256)
        % q sl : ℕ) : ZMod (q sl))) := by
  have h_div : 8 ∣ n sl := Nat.dvd_of_mod_eq_zero h_mod
  have hsz_mid : (n sl + 8 - 1) / 8 = n sl / 8 := by have := h_mod; omega
  have h_outer_bd : ∀ x ∈ List.range' 0 (n sl), x < n sl := by
    intro x hx; have := (List.mem_range'_1.mp hx).2; grind
  have h_bd : ∀ j ∈ List.range' 0 ((n sl + 8 - 1) / 8) 8,
              ∀ k ∈ List.range' 0 8, j + k < n sl := by
    intro j hj k hk
    rw [hsz_mid] at hj
    exact GenAESHelpers.middle_inner_bd h_div hj hk
  have h_row_mem : row ∈ List.range' 0 (n sl) := by
    apply List.mem_range'_1.mpr; grind
  have h_8col_mem : 8 * (col / 8) ∈ List.range' 0 ((n sl + 8 - 1) / 8) 8 := by
    rw [hsz_mid, List.mem_range']
    refine ⟨col / 8, ?_, by ring⟩
    exact Nat.div_lt_div_of_lt_of_dvd h_div h_col
  have h_mod_mem : col % 8 ∈ List.range' 0 8 := by
    apply List.mem_range'_1.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    exact Nat.mod_lt _ (by decide)
  unfold Spec.FrodoKEM.GenAES
  simp only [_root_.Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range',
             Aeneas.SRRange.size, bind_pure, pure_bind,
             List.forIn'_pure_yield_eq_foldl,
             Spec.FrodoKEM.MatrixQ.update,
             Nat.div_one, tsub_zero, add_tsub_cancel_right]
  simp only [pure]
  -- Apply the abstract triple-foldl extraction helper with the AES cell value.
  rw [genAES_triple_foldl_get row col h_row h_col h_div hsz_mid
        h_outer_bd h_bd h_row_mem h_8col_mem h_mod_mem
        (g := fun x x_1 x_2 =>
          let blk : 𝔹 16 := AES128 seedA
            ((Vector.append (toLE16 (↑x : ℕ)) (toLE16 (↑x_1 : ℕ))).append
              (Vector.replicate 12 0))
          let h_k2 : 2 * (↑x_2 : ℕ) < 16 := by
            have := (List.mem_range'_1.mp x_2.property).2; omega
          let h_k2' : 2 * (↑x_2 : ℕ) + 1 < 16 := by
            have := (List.mem_range'_1.mp x_2.property).2; omega
          (((blk[2 * (↑x_2 : ℕ)]'h_k2).val
            + (blk[2 * (↑x_2 : ℕ) + 1]'h_k2').val * 256) % q sl : ZMod (q sl)))
        (Spec.FrodoKEM.MatrixQ.zero (n sl) (n sl) (q sl))]

set_option maxHeartbeats 1000000 in
theorem aesRowU16_genAES (sl : SecurityLevel) (seedA : 𝔹 16)
    (row col : ℕ) (h_row : row < n sl) (h_col : col < n sl)
    (_h_mod : n sl % 8 = 0) :
    u16ToZq sl (aesRowU16 seedA row col) =
      ((GenAES sl seedA)[row]'h_row)[col]'h_col := by
  -- Strict-form rewrite.  All locality work is encapsulated in
  -- `GenAES_getElem_eq` (closed cell-form for the spec) so this leaf is
  -- just a bridge from `aesRowU16 / aesEncryptedBlock / aesU16Cell`
  -- to the spec's AES-output cell.
  rw [GenAES_getElem_eq sl seedA row col h_row h_col _h_mod]
  unfold aesRowU16 aesEncryptedBlock
  have h_n_le : n sl ≤ 1344 := by cases sl <;> decide
  have h_row' : row < 2^16 := by scalar_tac
  have h_col_div_le : 8 * (col / 8) ≤ col := Nat.mul_div_le col 8
  have h_col' : 8 * (col / 8) < 2^16 := by scalar_tac
  have h_col8 : col % 8 < 8 := Nat.mod_lt _ (by decide)
  have h_2k : 2 * (col % 8) < 16 := by scalar_tac
  have h_2k1 : 2 * (col % 8) + 1 < 16 := by scalar_tac
  rw [arrayToAesBlock_aesCounterBlock row (8 * (col / 8)) h_row' h_col']
  rw [aesU16Cell_bridge sl _ (col % 8) h_col8]
  simp only [AES128, AES.encrypt]
  rw [getElem!_pos _ (2 * (col % 8)) h_2k, getElem!_pos _ (2 * (col % 8) + 1) h_2k1]

/-! ## Cast-then-toLEBytes helper

Used by Phase-1 gen loops to relate the `to_le_bytes`-of-cast-to-`U16` bytes to
the explicit `(row % 256, row / 256)` form in `aesCounterBlock`. -/

theorem usize_cast_U16_toLEBytes (x : Std.Usize) (h : x.val ≤ Std.U16.max) :
    ((UScalar.cast UScalarTy.U16 x : Std.U16)).bv.toLEBytes
      = [BitVec.ofNat 8 (x.val % 256), BitVec.ofNat 8 (x.val / 256)] := by
  have h1 : x.val < 65536 := by scalar_tac
  have hxv : x.val = x.bv.toNat := rfl
  rw [UScalar.cast_bv_eq]
  unfold BitVec.toLEBytes; simp
  unfold BitVec.toLEBytes; simp
  unfold BitVec.toLEBytes; simp
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    rw [← hxv]
    have : x.val % 65536 = x.val := Nat.mod_eq_of_lt h1
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow]
    rw [← hxv]
    have h2 : x.val % 65536 = x.val := Nat.mod_eq_of_lt h1
    rw [h2]
    have h3 : x.val / 256 < 256 := by omega
    omega

/-- The encrypted block from a Phase-1 gen step is the spec-side
`aesEncryptedBlock` when the AES post (`arrayToAesBlock block5 = AES.cipher ...`)
is paired with the counter-block equality `block4 = aesCounterBlock row col`. -/
theorem aesEncryptedBlock_of_post
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (block4 block5 : Std.Array Std.U8 16#usize)
    (row col : ℕ)
    (h_post :
      frodokem.aesgcm.arrayToAesBlock block5 =
        Spec.AES.cipher (frodokem.aesgcm.arrayToAesBlock block4)
          (Spec.AES.keyExpansion k_spec))
    (h_block4 : block4 = aesCounterBlock row col) :
    block5 = aesEncryptedBlock k_spec row col := by
  have h_cipher := congrArg frodokem.aesgcm.aesBlockToArray h_post
  simp at h_cipher
  unfold aesEncryptedBlock
  rw [← h_block4]
  exact h_cipher

/-- For `iter_start` divisible by 8 and `kk < 8`, the per-cell `aesRowU16`
collapses to the simple `aesU16Cell` on the encrypted block. -/
theorem aesRowU16_aligned
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (row iter_start kk : ℕ) (h_mod : iter_start % 8 = 0) (h_kk : kk < 8) :
    aesRowU16 k_spec row (iter_start + kk) =
      aesU16Cell (aesEncryptedBlock k_spec row iter_start) kk := by
  unfold aesRowU16
  have h_idx : 8 * ((iter_start + kk) / 8) = iter_start := by
    have h1 : (iter_start + kk) / 8 = iter_start / 8 := by omega
    rw [h1]; omega
  have h_mod_kk : (iter_start + kk) % 8 = kk := by omega
  rw [h_idx, h_mod_kk]

/-! ## MAC accumulation across j (cascade-5 invariant)

`macSum out a_row s i NBAR i1 k r j_start j_end` represents the U16
wrapping-add chain `out[(i1+r)*NBAR+k] +_wrap Σ_{j=j_start}^{j_end-1}
(a_row[r*i+j] *_wrap s[k*i+j])`, computed as a left-fold.  Used to
state cascade-5's per-r FC. -/

def macSum (out a_row s : List Std.U16) (i NBAR i1 k r j_start j_end : ℕ) :
    Std.U16 :=
  (List.range' j_start (j_end - j_start)).foldl
    (fun acc j =>
      core.num.U16.wrapping_add acc
        (core.num.U16.wrapping_mul a_row[r * i + j]! s[k * i + j]!))
    out[(i1 + r) * NBAR + k]!

theorem macSum_self (out a_row s : List Std.U16) (i NBAR i1 k r j_start : ℕ) :
    macSum out a_row s i NBAR i1 k r j_start j_start = out[(i1 + r) * NBAR + k]! := by
  unfold macSum; simp

theorem macSum_succ_start (out a_row s : List Std.U16)
    (i NBAR i1 k r j_start j_end : ℕ) (h : j_start < j_end)
    (h_idx_lt : (i1 + r) * NBAR + k < out.length) :
    macSum out a_row s i NBAR i1 k r j_start j_end =
      macSum
        (out.set ((i1 + r) * NBAR + k)
          (core.num.U16.wrapping_add out[(i1 + r) * NBAR + k]!
            (core.num.U16.wrapping_mul a_row[r * i + j_start]! s[k * i + j_start]!)))
        a_row s i NBAR i1 k r (j_start + 1) j_end := by
  unfold macSum
  have h_pos : 0 < j_end - j_start := by omega
  have h_cons : List.range' j_start (j_end - j_start) =
      j_start :: List.range' (j_start + 1) (j_end - (j_start + 1)) := by
    rcases h_len : (j_end - j_start) with _ | n
    · omega
    · simp [List.range']; omega
  rw [h_cons]
  simp only [List.foldl_cons]
  congr 1
  symm
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h_idx_lt]
  simp

/-- Initial-value congruence: `macSum` depends on `out` only at index
`(i1+r)*NBAR+k`. -/
theorem macSum_congr_init (out1 out2 a_row s : List Std.U16)
    (i NBAR i1 k r j_start j_end : ℕ)
    (h : out1[(i1 + r) * NBAR + k]! = out2[(i1 + r) * NBAR + k]!) :
    macSum out1 a_row s i NBAR i1 k r j_start j_end =
      macSum out2 a_row s i NBAR i1 k r j_start j_end := by
  unfold macSum; rw [h]

/-- One-step composition: if `out_step1` agrees with the one-step update at
the cell, then `macSum` advances by one `j`. -/
theorem macSum_step (out out_step1 a_row s : List Std.U16)
    (i NBAR i1 k r j_start j_end : ℕ) (h : j_start < j_end)
    (h_idx_lt : (i1 + r) * NBAR + k < out.length)
    (h_step : out_step1[(i1 + r) * NBAR + k]! =
      core.num.U16.wrapping_add out[(i1 + r) * NBAR + k]!
        (core.num.U16.wrapping_mul a_row[r * i + j_start]! s[k * i + j_start]!)) :
    macSum out a_row s i NBAR i1 k r j_start j_end =
      macSum out_step1 a_row s i NBAR i1 k r (j_start + 1) j_end := by
  rw [macSum_succ_start out a_row s i NBAR i1 k r j_start j_end h h_idx_lt]
  apply macSum_congr_init
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h_idx_lt]
  simp [h_step]

/-! ## ZMod-level dot product over an AES-generated row

`dotZqAesPartial sl k_spec s i k R j_end` is the partial dot product
`∑_{j ∈ [0, j_end)} u16ToZq sl (aesRowU16 k_spec R j) * u16ToZq sl s[k*i + j]`,
i.e. the `(R, k)` entry of the matrix product `A · sᵀ` where row `R` of
`A` is generated via AES and `s` is the in-memory `nbar × i` slice. -/
noncomputable def dotZqAesPartial (sl : SecurityLevel)
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (s : List Std.U16) (i k R j_end : ℕ) : ZMod (q sl) :=
  ∑ j ∈ Finset.range j_end,
    u16ToZq sl (aesRowU16 k_spec R j) * u16ToZq sl s[k * i + j]!

theorem dotZqAesPartial_zero (sl : SecurityLevel)
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (s : List Std.U16) (i k R : ℕ) :
    dotZqAesPartial sl k_spec s i k R 0 = 0 := by
  simp [dotZqAesPartial]

theorem dotZqAesPartial_succ (sl : SecurityLevel)
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (s : List Std.U16) (i k R n : ℕ) :
    dotZqAesPartial sl k_spec s i k R (n + 1) =
      dotZqAesPartial sl k_spec s i k R n +
        u16ToZq sl (aesRowU16 k_spec R n) * u16ToZq sl s[k * i + n]! := by
  unfold dotZqAesPartial
  rw [Finset.sum_range_succ]

/-- One-step `macSum`-to-`dotZqAesPartial` bridge for the ZMod lift.

Given that the cells of `a_row` along row `r` match
`aesRowU16 k_spec (i1+r)` per column, the `u16ToZq` projection of
`macSum out a_row s i NBAR i1 k r 0 j_end` equals the U16 projection
of the initial `out` cell plus `dotZqAesPartial` over `[0, j_end)`.

Stated by induction on `j_end`. -/
theorem u16ToZq_macSum_eq_dotZqAesPartial (sl : SecurityLevel)
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (out a_row s : List Std.U16) (i NBAR i1 k r : ℕ)
    (j_end : ℕ)
    (h_a_row : ∀ j, j < j_end →
      a_row[r * i + j]! = aesRowU16 k_spec (i1 + r) j) :
    u16ToZq sl (macSum out a_row s i NBAR i1 k r 0 j_end) =
      u16ToZq sl out[(i1 + r) * NBAR + k]! +
        dotZqAesPartial sl k_spec s i k (i1 + r) j_end := by
  induction j_end with
  | zero =>
    simp [macSum, dotZqAesPartial]
  | succ n ih =>
    have h_a_n : a_row[r * i + n]! = aesRowU16 k_spec (i1 + r) n :=
      h_a_row n (Nat.lt_succ_self n)
    have h_a_prev : ∀ j, j < n → a_row[r * i + j]! = aesRowU16 k_spec (i1 + r) j :=
      fun j hj => h_a_row j (Nat.lt_succ_of_lt hj)
    have h_macsum_succ :
        macSum out a_row s i NBAR i1 k r 0 (n + 1) =
          core.num.U16.wrapping_add
            (macSum out a_row s i NBAR i1 k r 0 n)
            (core.num.U16.wrapping_mul a_row[r * i + n]! s[k * i + n]!) := by
      unfold macSum
      have h_range : List.range' 0 (n + 1 - 0) = List.range' 0 n ++ [n] := by
        simp [List.range'_concat]
      rw [h_range]
      simp [List.foldl_append]
    rw [h_macsum_succ, u16ToZq_wrapping_add, ih h_a_prev]
    rw [u16ToZq_wrapping_mul, h_a_n]
    rw [dotZqAesPartial_succ]
    ring

/-! ## SA-orientation ZMod-level dot product

`dotZqSaPartial sl k_spec s n k j q_end` is the partial dot product
`∑_{q ∈ [0, q_end)} u16ToZq sl s[k*n + q] * u16ToZq sl (aesRowU16 k_spec q j)`,
i.e. the `(k, j)` entry of the matrix product `S * A` where row `q` of `A`
is generated via AES and `s` is the in-memory `nbar × n` slice (so `S` in
the spec sense is the natural read-out of `s` here, not its transpose).

This mirrors `dotZqAesPartial` but sums over the *first* axis of `aesRowU16`
(the row of `A` = the column of `S`), corresponding to the SA loop layout
which fills `A` STRIPE-by-STRIPE along its rows. -/
noncomputable def dotZqSaPartial (sl : SecurityLevel)
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (s : List Std.U16) (n k j q_end : ℕ) : ZMod (q sl) :=
  ∑ q ∈ Finset.range q_end,
    u16ToZq sl s[k * n + q]! * u16ToZq sl (aesRowU16 k_spec q j)

theorem dotZqSaPartial_zero (sl : SecurityLevel)
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (s : List Std.U16) (n k j : ℕ) :
    dotZqSaPartial sl k_spec s n k j 0 = 0 := by
  simp [dotZqSaPartial]

theorem dotZqSaPartial_succ (sl : SecurityLevel)
    (k_spec : Spec.AES.Key Spec.AES.Params.aes128)
    (s : List Std.U16) (n k j m : ℕ) :
    dotZqSaPartial sl k_spec s n k j (m + 1) =
      dotZqSaPartial sl k_spec s n k j m +
        u16ToZq sl s[k * n + m]! * u16ToZq sl (aesRowU16 k_spec m j) := by
  unfold dotZqSaPartial
  rw [Finset.sum_range_succ]

/-! ## Per-cell access to `Spec.FrodoKEM.Encode`

Our `Spec.FrodoKEM.Encode` is defined via mutable `Id` loops over
`Std.Legacy.Range`; the analogue in Son's spec (FrodoKEM_on_Rust) uses
`Matrix.of (fun i j => ...)`, which has a one-line `Encode_getElem_eq`.
We need the per-cell formula here to discharge the leaf-wrapper FC of
`frodo_encode.spec`.

Pattern mirrors `aesRowU16_genAES` above:
1. Unfold + simp the `Id`-loop foldls.
2. Collapse the middle foldl via `foldl_set_row_collapse`.
3. Pull `[i]!` through the outer foldl via
   `foldl_attach_bdepi_get!_of_mem` (each outer iteration writes to a
   distinct row).
4. Pull `[j]!` through the row-building foldl via
   `foldl_attach_bdepi_get!_of_mem` (each iteration writes a distinct
   column of the row).

Note the result-side sum is left as a `List.foldl` over an attached
range; convert to `Finset.sum` at the use site via
`Encode_getElem_finset` below. -/
/-- Bound used by the strict-form `Encode_getElem`: cell `(i, j, k)` of the
encode triple foldl indexes `b` at position `(i * nbar + j) * B sl + k`, which
is bounded by `B sl * nbar * nbar`. -/
private lemma encode_idx_lt {sl : SecurityLevel} {i j k : ℕ}
    (hi : i < nbar) (hj : j < nbar) (hk : k < B sl) :
    (i * nbar + j) * B sl + k < B sl * nbar * nbar := by
  have h_iplus : i + 1 ≤ nbar := hi
  have h_mul : (i + 1) * nbar ≤ nbar * nbar := Nat.mul_le_mul_right _ h_iplus
  have h_step : (i * nbar + j + 1) * B sl = (i * nbar + j) * B sl + B sl := by ring
  have h_ij1 : i * nbar + j + 1 ≤ nbar * nbar := by
    have h1 : (i + 1) * nbar = i * nbar + nbar := by ring
    grind
  have h_le : (i * nbar + j + 1) * B sl ≤ nbar * nbar * B sl :=
    Nat.mul_le_mul_right _ h_ij1
  have h_comm : nbar * nbar * B sl = B sl * nbar * nbar := by ring
  grind

/-! ### `Encode_getElem` — strict form -/

/-- Per-cell formula for the `Encode` spec.

`((Encode sl b)[i])[j]` equals `ec sl (Σ_{k < B sl} b[(i*nbar+j)*B sl+k].toNat
* 2^k)`, expressed here as a `List.foldl` over an attached range to mirror the
shape produced by the `Id.run do` unfold.

Statement is strict: no `[]!` — the indexed reads use `[]'(encode_idx_lt …)`
with a real bound proof from `i, j < nbar` and `k < B sl`. -/
theorem Encode_getElem (sl : SecurityLevel)
    (b : BitString (B sl * nbar * nbar))
    (i j : ℕ) (hi : i < nbar) (hj : j < nbar) :
    ((Encode sl b)[i]'hi)[j]'hj =
      ec sl ((List.range' 0 (B sl)).attach.foldl
        (fun acc x_2 =>
          acc + (b[(i * nbar + j) * B sl + x_2.val]'(encode_idx_lt hi hj (by
            have := (List.mem_range'_1.mp x_2.property).2; grind))).toNat * 2 ^ x_2.val)
        0) := by
  unfold Encode
  simp only [_root_.Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range',
             Std.Legacy.Range.size,
             bind_pure, pure_bind,
             List.forIn'_pure_yield_eq_foldl, MatrixQ.update,
             Nat.div_one, tsub_zero, add_tsub_cancel_right]
  simp only [pure]
  have h_outer_bound : ∀ x ∈ List.range' 0 nbar, x < nbar := by
    intro x hx; have := List.mem_range'_1.mp hx; grind
  have h_i_mem : i ∈ List.range' 0 nbar := by
    apply List.mem_range'_1.mpr; grind
  have h_j_mem : j ∈ List.range' 0 nbar := by
    apply List.mem_range'_1.mpr; grind
  rw [encode_triple_foldl_get (n := nbar) (m := nbar)
        i j hi hj h_outer_bound h_outer_bound h_i_mem h_j_mem
        (g := fun (x : {a // a ∈ List.range' 0 nbar})
                  (x_1 : {a // a ∈ List.range' 0 nbar}) =>
          ec sl ((List.range' 0 (B sl)).attach.foldl
            (fun b_3 x_2 => b_3 +
              (b[(x.val * nbar + x_1.val) * B sl + x_2.val]'(by
                have hx_lt := h_outer_bound _ x.property
                have hx_1_lt := h_outer_bound _ x_1.property
                have := List.mem_range'_1.mp x_2.property
                apply encode_idx_lt hx_lt hx_1_lt; grind)).toNat * 2 ^ x_2.val) 0))]



/-- Bridge: when `p.prg = .AES`, `Spec.FrodoKEM.Gen p seedA` reduces to
`GenAES p.sl seedA`.  Trivial unfold, but extracted as a named lemma so
the KeyGen / Encaps FC compositions can rewrite uniformly.  Mirrors
Son's `genA_eq_gen` (`FrodoKEM_on_Rust/lean/Properties/KeyGen.lean`). -/
theorem Gen_AES_eq (p : Spec.FrodoKEM.Params) (h_aes : p.prg = .AES)
    (seedA : 𝔹 16) :
    Spec.FrodoKEM.Gen p seedA = Spec.FrodoKEM.GenAES p.sl seedA := by
  unfold Spec.FrodoKEM.Gen
  rw [h_aes]

/-- Substitution lemma: SHAKE applied to two inputs of (possibly) different
lengths and producing two outputs of (possibly) different lengths yields
equal byte arrays whenever the length annotations agree (`hn`, `hm`) and
the inputs agree as byte arrays (`hin`).

Used in `KeyGen.lean`'s FC composition where the `seed_a1_post2` SHAKE
invocation carries the length annotation `(8 * seed_a.length)` and
`randomness_a.length`, while the spec-side SHAKE expects `lenA` and
`(lenA / 8)` — equal as naturals but not syntactically. -/
theorem SHAKE_toArray_subst {n1 n2 m1 m2 : ℕ} {sl : Spec.FrodoKEM.SecurityLevel}
    {input1 : 𝔹 n1} {input2 : 𝔹 n2}
    (hn : n1 = n2) (hm : m1 = m2) (hin : input1.toArray = input2.toArray) :
    (Spec.FrodoKEM.SHAKE sl input1 m1).toArray =
    (Spec.FrodoKEM.SHAKE sl input2 m2).toArray := by
  subst hn
  subst hm
  have : input1 = input2 := Vector.toArray_inj.mp hin
  subst this
  rfl

set_option maxHeartbeats 4000000 in
/-- Spec-side characterisation of `SampleMatrix`: the `(i, j)` cell equals
`Sample sl (slice r (2 * (i*n2 + j)) 2 _)`.

Mirrors the simp + `encode_triple_foldl_get` pattern used by
`GenAES_getElem_eq` / `Encode_getElem`: unfold the spec, normalise the
nested for-loops into double-attach foldls, then extract cell `(i, j)`. -/
theorem SampleMatrix_getElem
    (sl : Spec.FrodoKEM.SecurityLevel) {n1 n2 : ℕ}
    (r : 𝔹 (2 * n1 * n2))
    (i j : ℕ) (hi : i < n1) (hj : j < n2) :
    ((Spec.FrodoKEM.SampleMatrix sl r)[i]'hi)[j]'hj =
      Spec.FrodoKEM.Sample sl
        (Spec.slice r (2 * (i * n2 + j)) 2
          (Spec.FrodoKEM.Bounds.double_idx_add_two_le i n2 j n1 hi hj)) := by
  unfold Spec.FrodoKEM.SampleMatrix
  simp only [_root_.Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range',
             Aeneas.SRRange.size, bind_pure, pure_bind,
             List.forIn'_pure_yield_eq_foldl,
             Spec.FrodoKEM.MatrixQ.update,
             Nat.div_one, tsub_zero, add_tsub_cancel_right]
  simp only [pure]
  have h_outer_bound : ∀ x ∈ List.range' 0 n1, x < n1 := by
    intro x hx; have := (List.mem_range'_1.mp hx).2; grind
  have h_inner_bound : ∀ x ∈ List.range' 0 n2, x < n2 := by
    intro x hx; have := (List.mem_range'_1.mp hx).2; grind
  have h_i_mem : i ∈ List.range' 0 n1 := by apply List.mem_range'_1.mpr; grind
  have h_j_mem : j ∈ List.range' 0 n2 := by apply List.mem_range'_1.mpr; grind
  rw [encode_triple_foldl_get (n := n1) (m := n2)
        i j hi hj h_outer_bound h_inner_bound h_i_mem h_j_mem
        (g := fun (x : {a // a ∈ List.range' 0 n1})
                  (x_1 : {a // a ∈ List.range' 0 n2}) =>
          Spec.FrodoKEM.Sample sl
            (Spec.slice r (2 * (x.val * n2 + x_1.val)) 2
              (Spec.FrodoKEM.Bounds.double_idx_add_two_le x.val n2 x_1.val n1
                (h_outer_bound _ x.property) (h_inner_bound _ x_1.property))))
        (Spec.FrodoKEM.MatrixQ.zero n1 n2 (q sl))]

/-- Matrix-level bridge from the per-cell `shake_and_sample` post to
`SampleMatrix`.

Given `M : MatrixU16 n1 n2` and `r : 𝔹 (2 * n1 * n2)` such that each
flattened cell satisfies `u16ToZq sl M[k] = Sample sl (slice r (2*k) 2 _)`,
conclude `toMatrixQ sl M = SampleMatrix sl r`.

Used in the FC composition of `keygen_alg.spec` (and the analogous
Encaps/Decaps sites) to lift the cell-level `s1_post2` / `e1_post2`
hypotheses from `shake_and_sample.spec` to the matrix equality the
spec's `KeyGen` / `EncapsRaw` requires. -/
theorem toMatrixQ_eq_SampleMatrix
    (sl : Spec.FrodoKEM.SecurityLevel) {n1 n2 : ℕ}
    (M : MatrixU16 n1 n2) (r : 𝔹 (2 * n1 * n2))
    (h_cell : ∀ k (h_k : k < n1 * n2),
      u16ToZq sl (M[k]'h_k) =
        Spec.FrodoKEM.Sample sl
          (Spec.slice r (2 * k) 2 (by
            -- `2 * k + 2 ≤ 2 * n1 * n2` from `k < n1 * n2`.
            have := h_k; grind))) :
    toMatrixQ sl M = Spec.FrodoKEM.SampleMatrix sl r := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  rw [toMatrixQ_getElem sl M i j hi hj, SampleMatrix_getElem sl r i j hi hj]
  exact h_cell (i * n2 + j)
    (Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ hi hj)

/-- `Spec.slice` is associative: slicing a slice at offset `o2`/length `len2`
inside `Spec.slice v o1 len1` is the same as slicing `v` directly at
offset `o1 + o2`.

Used to align the SHAKE-input slice with the spec's two-stage slice
discipline (`KeyGen` slices the SHAKE output into S then E sub-slices). -/
theorem slice_slice {α : Type*} {n : ℕ} (v : Vector α n)
  (o1 len1 o2 len2 : ℕ)
  (h1 : o1 + len1 ≤ n) (h2 : o2 + len2 ≤ len1) :
  Spec.slice (Spec.slice v o1 len1 h1) o2 len2 h2 =
    Spec.slice v (o1 + o2) len2 (by grind) := by
  apply Vector.ext
  intro i hi
  simp only [Spec.slice, Vector.getElem_ofFn]
  congr 1
  ring

/-! ## `encodeSignedMatrix` bridge

The matrix-level bridge `sliceToSpec_eq_encodeSignedMatrix` lifts a per-byte
LE split of a `Slice U16` into the spec's `encodeSignedMatrix` form. Used in
KeyGen/Encaps/Decaps to relate the runtime `u16_to_bytes_le_into` output to
the spec `encodeSignedMatrix p ST`.

The bridge needs three inputs:
* `h_pair` — per-byte LE split, from `u16_to_bytes_le_into.spec`.
* `h_range` — the canonical sample range `[0,d sl] ∪ [2^16-d sl, 2^16)`.
  Propagated through the SHAKE-and-sample pipeline (see `Shake/AndSample.lean`
  for the post strengthening).

The per-cell lemma `encodeSignedEntry_eq_toLE16_of_range` does the
`encodeSignedEntry ∘ u16ToZq = toLE16` identification under the canonical
range. For sl=976/1344 the identity holds for any U16; for sl=640 we need
the range. -/

/-- Per-cell bridge: under the canonical sample range, encoding the lifted
ZMod value equals the byte-level LE split of the original `U16`. -/
theorem encodeSignedEntry_eq_toLE16_of_range
    (sl : Spec.FrodoKEM.SecurityLevel) (x : Std.U16)
    (h_range : x.val ≤ d sl ∨ 2^16 - d sl ≤ x.val) :
    Spec.FrodoKEM.encodeSignedEntry sl (u16ToZq sl x) = Spec.FrodoKEM.toLE16 x.val := by
  unfold Spec.FrodoKEM.encodeSignedEntry u16ToZq
  have h_x16 : x.val < 2^16 := x.hBounds
  have h_inner : x.val % UInt16.size = x.val := Nat.mod_eq_of_lt h_x16
  cases sl
  all_goals simp only [d] at h_range
  all_goals simp only [Spec.FrodoKEM.D, Spec.FrodoKEM.q,
                       ZMod.cast, ZMod.val_natCast, h_inner]
  case SL976 =>
    rw [show x.val % 2^16 = x.val from Nat.mod_eq_of_lt h_x16]
    have h_if : (if x.val ≤ 2^16 / 2 then x.val else 2^16 - (2^16 - x.val)) = x.val := by
      split <;> omega
    rw [h_if]
  case SL1344 =>
    rw [show x.val % 2^16 = x.val from Nat.mod_eq_of_lt h_x16]
    have h_if : (if x.val ≤ 2^16 / 2 then x.val else 2^16 - (2^16 - x.val)) = x.val := by
      split <;> omega
    rw [h_if]
  case SL640 =>
    have h_combined : x.val ≤ 12 ∨ 65524 ≤ x.val := by
      rcases h_range with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    by_cases h_lt : x.val < 2^15
    · rw [show x.val % 2^15 = x.val from Nat.mod_eq_of_lt h_lt]
      have hlo : x.val ≤ 12 := by rcases h_combined with h | h; exacts [h, by omega]
      have h_if : (if x.val ≤ 2^15 / 2 then x.val else 2^16 - (2^15 - x.val)) = x.val := by
        split <;> omega
      rw [h_if]
    · push Not at h_lt
      rw [show x.val % 2^15 = x.val - 2^15 by omega]
      have hhi : 65524 ≤ x.val := by rcases h_combined with h | h; exacts [by omega, h]
      have h_if : (if (x.val - 2^15) ≤ 2^15 / 2 then x.val - 2^15
                      else 2^16 - (2^15 - (x.val - 2^15))) = x.val := by
        split <;> omega
      rw [h_if]

/-! ### `foldl_pair_set_distinct_extract` — extractor for double-set body

`encodeSignedMatrix`'s inner body does TWO `Vector.set` per iteration
(at positions `2*(i*n2+j)` and `2*(i*n2+j)+1`). This is a generalization of
`foldl_set_distinct_extract` for that pattern, parameterized over arbitrary
`extract0` / `extract1` functions with appropriate injectivity/disjointness. -/

theorem foldl_pair_set_distinct_extract {α} {M : ℕ} (l : List ℕ)
    (extract0 extract1 : ℕ → ℕ)
    (h_bd0 : ∀ i ∈ l, extract0 i < M)
    (h_bd1 : ∀ i ∈ l, extract1 i < M)
    (h_inj0 : ∀ i ∈ l, ∀ j ∈ l, extract0 i = extract0 j → i = j)
    (h_inj1 : ∀ i ∈ l, ∀ j ∈ l, extract1 i = extract1 j → i = j)
    (h_disj : ∀ i ∈ l, ∀ j ∈ l, extract0 i ≠ extract1 j)
    (h_nd : l.Nodup)
    (f0 f1 : ℕ → α) (init : Vector α M) (pos : ℕ) (hpos : pos < M) :
    (List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        (v.set (extract0 i.val) (f0 i.val) (h_bd0 i.val i.property)).set
              (extract1 i.val) (f1 i.val) (h_bd1 i.val i.property))
      init l.attach)[pos]'hpos =
    (if h : ∃ i ∈ l, extract1 i = pos then f1 h.choose
     else if h : ∃ i ∈ l, extract0 i = pos then f0 h.choose
     else init[pos]'hpos) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_x0 : extract0 x < M := h_bd0 x (List.mem_cons.mpr (Or.inl rfl))
    have h_x1 : extract1 x < M := h_bd1 x (List.mem_cons.mpr (Or.inl rfl))
    have h_bd0_xs : ∀ i ∈ xs, extract0 i < M :=
      fun i hi => h_bd0 i (List.mem_cons.mpr (Or.inr hi))
    have h_bd1_xs : ∀ i ∈ xs, extract1 i < M :=
      fun i hi => h_bd1 i (List.mem_cons.mpr (Or.inr hi))
    have h_inj0_xs : ∀ i ∈ xs, ∀ j ∈ xs, extract0 i = extract0 j → i = j :=
      fun i hi j hj => h_inj0 i (List.mem_cons.mpr (Or.inr hi)) j (List.mem_cons.mpr (Or.inr hj))
    have h_inj1_xs : ∀ i ∈ xs, ∀ j ∈ xs, extract1 i = extract1 j → i = j :=
      fun i hi j hj => h_inj1 i (List.mem_cons.mpr (Or.inr hi)) j (List.mem_cons.mpr (Or.inr hj))
    have h_disj_xs : ∀ i ∈ xs, ∀ j ∈ xs, extract0 i ≠ extract1 j :=
      fun i hi j hj => h_disj i (List.mem_cons.mpr (Or.inr hi)) j (List.mem_cons.mpr (Or.inr hj))
    have h_nd_xs : xs.Nodup := h_nd.of_cons
    have hx_not_in : x ∉ xs := (List.nodup_cons.mp h_nd).1
    show (List.foldl
            (fun (v : Vector α M) (y : {y // y ∈ xs}) =>
              (v.set (extract0 y.val) (f0 y.val) (h_bd0_xs y.val y.property)).set
                    (extract1 y.val) (f1 y.val) (h_bd1_xs y.val y.property))
            ((init.set (extract0 x) (f0 x) h_x0).set (extract1 x) (f1 x) h_x1)
            xs.attach)[pos]'hpos
        = _
    rw [ih h_bd0_xs h_bd1_xs h_inj0_xs h_inj1_xs h_disj_xs h_nd_xs
          ((init.set (extract0 x) (f0 x) h_x0).set (extract1 x) (f1 x) h_x1)]
    -- Establish whether `pos` is hit by any RHS exists clause.
    -- For each side and each parity, prove the equivalence between
    -- "x::xs has a hit" and "xs has a hit ∨ x is a hit", then split.
    have h_cons1_iff : (∃ i ∈ x :: xs, extract1 i = pos) ↔
        extract1 x = pos ∨ (∃ i ∈ xs, extract1 i = pos) := by
      constructor
      · rintro ⟨i, hi, heq⟩
        rcases List.mem_cons.mp hi with h | h
        · left; exact h ▸ heq
        · right; exact ⟨i, h, heq⟩
      · rintro (h | ⟨i, hi, heq⟩)
        · exact ⟨x, List.mem_cons_self, h⟩
        · exact ⟨i, List.mem_cons.mpr (Or.inr hi), heq⟩
    have h_cons0_iff : (∃ i ∈ x :: xs, extract0 i = pos) ↔
        extract0 x = pos ∨ (∃ i ∈ xs, extract0 i = pos) := by
      constructor
      · rintro ⟨i, hi, heq⟩
        rcases List.mem_cons.mp hi with h | h
        · left; exact h ▸ heq
        · right; exact ⟨i, h, heq⟩
      · rintro (h | ⟨i, hi, heq⟩)
        · exact ⟨x, List.mem_cons_self, h⟩
        · exact ⟨i, List.mem_cons.mpr (Or.inr hi), heq⟩
    -- Now case-split on h_x1eq / h_x0eq / xs predicates.
    by_cases h_x1eq : extract1 x = pos
    · -- Case A: extract1 x = pos.
      -- RHS hits f1 x. LHS: outer set wins → f1 x.
      have h_R1 : ∃ i ∈ x :: xs, extract1 i = pos := h_cons1_iff.mpr (Or.inl h_x1eq)
      have h_R1_choose : h_R1.choose = x := by
        have hsp := h_R1.choose_spec
        exact h_inj1 _ hsp.1 _ List.mem_cons_self (hsp.2.trans h_x1eq.symm)
      rw [dif_pos h_R1, h_R1_choose]
      -- LHS side: need to know h_xs1_ex is false (else x ∉ xs contradiction).
      have h_xs1_ex_false : ¬ ∃ i ∈ xs, extract1 i = pos := by
        rintro ⟨i, hi, heq⟩
        have h_eq : i = x :=
          h_inj1 _ (List.mem_cons.mpr (Or.inr hi)) _ List.mem_cons_self
            (heq.trans h_x1eq.symm)
        exact hx_not_in (h_eq ▸ hi)
      rw [dif_neg h_xs1_ex_false]
      -- And no xs element has extract0 = pos either (else h_disj contradicts).
      have h_xs0_ex_false : ¬ ∃ i ∈ xs, extract0 i = pos := by
        rintro ⟨i, hi, heq⟩
        exact h_disj _ (List.mem_cons.mpr (Or.inr hi)) _ List.mem_cons_self
          (heq.trans h_x1eq.symm)
      rw [dif_neg h_xs0_ex_false]
      -- Goal: ((init.set (extract0 x) ...).set (extract1 x) ...)[pos] = f1 x
      subst h_x1eq
      exact Vector.getElem_set_self ..
    · -- Case B: extract1 x ≠ pos.
      by_cases h_x0eq : extract0 x = pos
      · -- Case B1: extract0 x = pos.
        -- RHS: outer dif_neg (no x::xs hits extract1); inner dif_pos (witness x).
        have h_xs1_ex_false : ¬ ∃ i ∈ xs, extract1 i = pos := by
          rintro ⟨i, hi, heq⟩
          exact h_disj _ List.mem_cons_self _ (List.mem_cons.mpr (Or.inr hi))
            (h_x0eq.trans heq.symm)
        have h_R1_false : ¬ ∃ i ∈ x :: xs, extract1 i = pos := by
          rw [h_cons1_iff]; rintro (h | h)
          · exact h_x1eq h
          · exact h_xs1_ex_false h
        rw [dif_neg h_xs1_ex_false, dif_neg h_R1_false]
        have h_R0 : ∃ i ∈ x :: xs, extract0 i = pos := h_cons0_iff.mpr (Or.inl h_x0eq)
        have h_R0_choose : h_R0.choose = x := by
          have hsp := h_R0.choose_spec
          exact h_inj0 _ hsp.1 _ List.mem_cons_self (hsp.2.trans h_x0eq.symm)
        rw [dif_pos h_R0, h_R0_choose]
        -- LHS inner: no xs element hits extract0 = pos (else x ∉ xs contradiction).
        have h_xs0_ex_false : ¬ ∃ i ∈ xs, extract0 i = pos := by
          rintro ⟨i, hi, heq⟩
          have h_eq : i = x :=
            h_inj0 _ (List.mem_cons.mpr (Or.inr hi)) _ List.mem_cons_self
              (heq.trans h_x0eq.symm)
          exact hx_not_in (h_eq ▸ hi)
        rw [dif_neg h_xs0_ex_false]
        -- Goal: ((init.set (extract0 x) ...).set (extract1 x) ...)[pos] = f0 x
        rw [Vector.getElem_set_ne h_x1 hpos (fun h => h_x1eq h)]
        subst h_x0eq
        exact Vector.getElem_set_self ..
      · -- Case B2: extract1 x ≠ pos AND extract0 x ≠ pos. Strip both x sets.
        -- The IH's `init'[pos]` becomes `init[pos]` (via getElem_set_ne twice).
        -- LHS and RHS dichotomies for ∃ ∈ xs vs ∃ ∈ x::xs match
        -- (witnesses are equal by injectivity).
        rw [Vector.getElem_set_ne h_x1 hpos (fun h => h_x1eq h)]
        rw [Vector.getElem_set_ne h_x0 hpos (fun h => h_x0eq h)]
        by_cases h_xs1_ex : ∃ i ∈ xs, extract1 i = pos
        · have h_R1 : ∃ i ∈ x :: xs, extract1 i = pos := h_cons1_iff.mpr (Or.inr h_xs1_ex)
          have h_choose_eq : h_R1.choose = h_xs1_ex.choose := by
            have hsp_R := h_R1.choose_spec
            have hsp_xs := h_xs1_ex.choose_spec
            exact h_inj1 _ hsp_R.1 _ (List.mem_cons.mpr (Or.inr hsp_xs.1))
              (hsp_R.2.trans hsp_xs.2.symm)
          rw [dif_pos h_xs1_ex, dif_pos h_R1, h_choose_eq]
        · have h_R1_false : ¬ ∃ i ∈ x :: xs, extract1 i = pos := by
            rw [h_cons1_iff]; rintro (h | h)
            · exact h_x1eq h
            · exact h_xs1_ex h
          rw [dif_neg h_xs1_ex, dif_neg h_R1_false]
          by_cases h_xs0_ex : ∃ i ∈ xs, extract0 i = pos
          · have h_R0 : ∃ i ∈ x :: xs, extract0 i = pos := h_cons0_iff.mpr (Or.inr h_xs0_ex)
            have h_choose_eq : h_R0.choose = h_xs0_ex.choose := by
              have hsp_R := h_R0.choose_spec
              have hsp_xs := h_xs0_ex.choose_spec
              exact h_inj0 _ hsp_R.1 _ (List.mem_cons.mpr (Or.inr hsp_xs.1))
                (hsp_R.2.trans hsp_xs.2.symm)
            rw [dif_pos h_xs0_ex, dif_pos h_R0, h_choose_eq]
          · have h_R0_false : ¬ ∃ i ∈ x :: xs, extract0 i = pos := by
              rw [h_cons0_iff]; rintro (h | h)
              · exact h_x0eq h
              · exact h_xs0_ex h
            rw [dif_neg h_xs0_ex, dif_neg h_R0_false]

/-! ### `encodeSignedMatrix` matrix-level bridge

`sliceToSpec_eq_encodeSignedMatrix` consumes a per-byte LE split of a
`Slice U16` (the output of `u16_to_bytes_le_into.spec`) plus the canonical
sample-range guarantee, and produces the spec's `encodeSignedMatrix` form. -/

/-- Per-cell extractor for the inner foldl of `encodeSignedMatrix`, at a
position `pos` inside the stripe `[2*(i*n2), 2*(i*n2) + 2*n2)` of outer row
`i`. -/
private theorem encodeSignedMatrix_inner_get_in_stripe
    {α : Type*} (n1 n2 : ℕ) (i : ℕ) (hi : i < n1)
    (g0 g1 : ℕ → ℕ → α) (b : Vector α (2 * n1 * n2))
    (pos : ℕ) (hpos : pos < 2 * n1 * n2)
    (h_lo : 2 * (i * n2) ≤ pos) (h_hi : pos < 2 * (i * n2) + 2 * n2) :
    ((List.range' 0 n2).attach.foldl
      (fun (b_2 : Vector α (2 * n1 * n2)) (x_1 : {a // a ∈ List.range' 0 n2}) =>
        (b_2.set (2 * (i * n2 + x_1.val)) (g0 i x_1.val) (by
          have hx1 : (x_1 : ℕ) < n2 := by
            have := (List.mem_range'_1.mp x_1.property).2; omega
          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 x_1.val n1 hi hx1
          have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
          omega)).set (2 * (i * n2 + x_1.val) + 1) (g1 i x_1.val) (by
          have hx1 : (x_1 : ℕ) < n2 := by
            have := (List.mem_range'_1.mp x_1.property).2; omega
          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 x_1.val n1 hi hx1
          have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
          omega))
      b)[pos]'hpos =
    (if pos % 2 = 0 then g0 i ((pos - 2 * (i * n2)) / 2)
                    else g1 i ((pos - 2 * (i * n2)) / 2)) := by
  rw [foldl_pair_set_distinct_extract
        (List.range' 0 n2)
        (fun j => 2 * (i * n2 + j))
        (fun j => 2 * (i * n2 + j) + 1)
        (by intro j hj
            have hj' : j < n2 := by have := (List.mem_range'_1.mp hj).2; omega
            have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 j n1 hi hj'
            have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
            omega)
        (by intro j hj
            have hj' : j < n2 := by have := (List.mem_range'_1.mp hj).2; omega
            have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 j n1 hi hj'
            have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
            omega)
        (by intro a _ b _ h; omega)
        (by intro a _ b _ h; omega)
        (by intro a _ b _; omega)
        (List.nodup_range' ..)
        (fun j => g0 i j) (fun j => g1 i j) b pos hpos]
  set j := (pos - 2 * (i * n2)) / 2 with hj_def
  have hj_lt : j < n2 := by
    rw [hj_def]
    have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
    omega
  have hj_mem : j ∈ List.range' 0 n2 :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hj_lt⟩
  by_cases h_parity : pos % 2 = 0
  · have h_eq : 2 * (i * n2 + j) = pos := by rw [hj_def]; omega
    have h_R1 : ¬ ∃ k ∈ List.range' 0 n2, 2 * (i * n2 + k) + 1 = pos := by
      rintro ⟨k, _, heq⟩; omega
    have h_R0 : ∃ k ∈ List.range' 0 n2, 2 * (i * n2 + k) = pos := ⟨j, hj_mem, h_eq⟩
    rw [dif_neg h_R1, dif_pos h_R0, if_pos h_parity]
    have h_choose : h_R0.choose = j := by
      have hsp := h_R0.choose_spec; omega
    rw [h_choose]
  · have h_parity' : pos % 2 = 1 := by omega
    have h_eq : 2 * (i * n2 + j) + 1 = pos := by rw [hj_def]; omega
    have h_R1 : ∃ k ∈ List.range' 0 n2, 2 * (i * n2 + k) + 1 = pos := ⟨j, hj_mem, h_eq⟩
    rw [dif_pos h_R1, if_neg h_parity]
    have h_choose : h_R1.choose = j := by
      have hsp := h_R1.choose_spec; omega
    rw [h_choose]

/-- Stability: the inner foldl leaves positions outside its stripe
`[2*(i*n2), 2*(i*n2) + 2*n2)` unchanged. -/
private theorem encodeSignedMatrix_inner_get_outside_stripe
    {α : Type*} (n1 n2 : ℕ) (i : ℕ) (hi : i < n1)
    (g0 g1 : ℕ → ℕ → α) (b : Vector α (2 * n1 * n2))
    (pos : ℕ) (hpos : pos < 2 * n1 * n2)
    (h_out : pos < 2 * (i * n2) ∨ 2 * (i * n2) + 2 * n2 ≤ pos) :
    ((List.range' 0 n2).attach.foldl
      (fun (b_2 : Vector α (2 * n1 * n2)) (x_1 : {a // a ∈ List.range' 0 n2}) =>
        (b_2.set (2 * (i * n2 + x_1.val)) (g0 i x_1.val) (by
          have hx1 : (x_1 : ℕ) < n2 := by
            have := (List.mem_range'_1.mp x_1.property).2; omega
          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 x_1.val n1 hi hx1
          have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
          omega)).set (2 * (i * n2 + x_1.val) + 1) (g1 i x_1.val) (by
          have hx1 : (x_1 : ℕ) < n2 := by
            have := (List.mem_range'_1.mp x_1.property).2; omega
          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 x_1.val n1 hi hx1
          have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
          omega))
      b)[pos]'hpos = b[pos]'hpos := by
  rw [foldl_pair_set_distinct_extract
        (List.range' 0 n2)
        (fun j => 2 * (i * n2 + j))
        (fun j => 2 * (i * n2 + j) + 1)
        (by intro j hj
            have hj' : j < n2 := by have := (List.mem_range'_1.mp hj).2; omega
            have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 j n1 hi hj'
            have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
            omega)
        (by intro j hj
            have hj' : j < n2 := by have := (List.mem_range'_1.mp hj).2; omega
            have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 j n1 hi hj'
            have : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
            omega)
        (by intro a _ b _ h; omega)
        (by intro a _ b _ h; omega)
        (by intro a _ b _; omega)
        (List.nodup_range' ..)
        (fun j => g0 i j) (fun j => g1 i j) b pos hpos]
  have h_R1_false : ¬ ∃ k ∈ List.range' 0 n2, 2 * (i * n2 + k) + 1 = pos := by
    rintro ⟨k, hk, heq⟩
    have hk' : k < n2 := by have := (List.mem_range'_1.mp hk).2; omega
    omega
  have h_R0_false : ¬ ∃ k ∈ List.range' 0 n2, 2 * (i * n2 + k) = pos := by
    rintro ⟨k, hk, heq⟩
    have hk' : k < n2 := by have := (List.mem_range'_1.mp hk).2; omega
    omega
  rw [dif_neg h_R1_false, dif_neg h_R0_false]

/-! ### Per-cell extractor for `encodeSignedMatrix`

Composes the inner-stripe extractors `encodeSignedMatrix_inner_get_in_stripe`
and `encodeSignedMatrix_inner_get_outside_stripe` with the generic outer
`FoldlHelpers.foldl_outer_op_stripes_get` to characterise `(encodeSignedMatrix
sl M)[pos]` as a parity-indexed read of `encodeSignedEntry sl M[i][j]` for
`i = pos / (2*n2)`, `j = (pos % (2*n2)) / 2`. -/

set_option maxHeartbeats 8000000 in
/-- Per-cell extractor for `encodeSignedMatrix`. For `pos = 2*(i*n2+j) + r`
with `i = pos / (2*n2) < n1`, `j = (pos % (2*n2)) / 2 < n2`, `r ∈ {0,1}`:
* `pos % 2 = 0` (i.e. `r = 0`) → byte 0 of `encodeSignedEntry sl M[i][j]`
* `pos % 2 = 1` (i.e. `r = 1`) → byte 1 of `encodeSignedEntry sl M[i][j]` -/
theorem encodeSignedMatrix_getElem
    (sl : Spec.FrodoKEM.SecurityLevel) {n1 n2 : ℕ}
    (M : Spec.FrodoKEM.MatrixQ n1 n2 (Spec.FrodoKEM.q sl))
    (pos : ℕ) (hpos : pos < 2 * n1 * n2) (h_n2_pos : 0 < n2) :
    (Spec.FrodoKEM.encodeSignedMatrix sl M)[pos]'hpos =
      let i := pos / (2 * n2)
      let j := (pos % (2 * n2)) / 2
      have hi : i < n1 := by
        apply Nat.div_lt_of_lt_mul
        have h_n_eq : 2 * n2 * n1 = 2 * n1 * n2 := by ring
        rw [h_n_eq]; exact hpos
      have hj : j < n2 := by
        have h_mod : pos % (2 * n2) < 2 * n2 := Nat.mod_lt _ (by omega)
        omega
      if pos % 2 = 0 then
        (Spec.FrodoKEM.encodeSignedEntry sl ((M[i]'hi)[j]'hj))[0]
      else
        (Spec.FrodoKEM.encodeSignedEntry sl ((M[i]'hi)[j]'hj))[1] := by
  unfold Spec.FrodoKEM.encodeSignedMatrix
  simp only [_root_.Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range',
             Aeneas.SRRange.size, bind_pure, pure_bind,
             List.forIn'_pure_yield_eq_foldl,
             Nat.div_one, tsub_zero, add_tsub_cancel_right]
  simp only [pure]
  rw [FoldlHelpers.foldl_outer_op_stripes_get
        (M := 2 * n1 * n2)
        (List.range' 0 n1) 0 (2 * n2) (by omega) (List.nodup_range' ..)
        (f := fun a _ha δ =>
          if h_a : a < n1 then
            if h_δ : δ / 2 < n2 then
              if δ % 2 = 0 then
                (Spec.FrodoKEM.encodeSignedEntry sl ((M[a]'h_a)[δ / 2]'h_δ))[0]
              else
                (Spec.FrodoKEM.encodeSignedEntry sl ((M[a]'h_a)[δ / 2]'h_δ))[1]
            else (0 : Byte)
          else (0 : Byte))
        (op := fun a ha b =>
          (List.range' 0 n2).attach.foldl
            (fun (b_2 : Vector Byte (2 * n1 * n2))
                 (x_1 : {a' // a' ∈ List.range' 0 n2}) =>
              (b_2.set (2 * (a * n2 + x_1.val))
                  (Spec.FrodoKEM.encodeSignedEntry sl ((M[a]'(by have := (List.mem_range'_1.mp ha).2; omega))[x_1.val]'(by have := (List.mem_range'_1.mp x_1.property).2; omega)))[0]
                  (by
                    have h_a : a < n1 := by
                      have := (List.mem_range'_1.mp ha).2; omega
                    have h_x : x_1.val < n2 := by
                      have := (List.mem_range'_1.mp x_1.property).2; omega
                    have := Spec.FrodoKEM.Bounds.idx_mul_add_lt a n2 x_1.val n1 h_a h_x
                    have h_eq : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
                    omega)).set (2 * (a * n2 + x_1.val) + 1)
                  (Spec.FrodoKEM.encodeSignedEntry sl ((M[a]'(by have := (List.mem_range'_1.mp ha).2; omega))[x_1.val]'(by have := (List.mem_range'_1.mp x_1.property).2; omega)))[1]
                  (by
                    have h_a : a < n1 := by
                      have := (List.mem_range'_1.mp ha).2; omega
                    have h_x : x_1.val < n2 := by
                      have := (List.mem_range'_1.mp x_1.property).2; omega
                    have := Spec.FrodoKEM.Bounds.idx_mul_add_lt a n2 x_1.val n1 h_a h_x
                    have h_eq : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
                    omega))
            b)
        (h_inside := by
          intro a ha b' pos' hpos' h_lo h_hi
          have h_a : a < n1 := by have := (List.mem_range'_1.mp ha).2; omega
          have h_off_eq : 0 + a * (2 * n2) = 2 * (a * n2) := by ring
          have h_lo' : 2 * (a * n2) ≤ pos' := by omega
          have h_hi' : pos' < 2 * (a * n2) + 2 * n2 := by omega
          have hδ_half : (pos' - 2 * (a * n2)) / 2 < n2 := by omega
          -- Bridge bare foldl body to defensive foldl body via reverse rewrite.
          rw [show
            ((fun a ha b =>
                (List.range' 0 n2).attach.foldl
                  (fun (b_2 : Vector Byte (2 * n1 * n2))
                       (x_1 : {a' // a' ∈ List.range' 0 n2}) =>
                    (b_2.set (2 * (a * n2 + x_1.val))
                        (Spec.FrodoKEM.encodeSignedEntry sl
                          ((M[a]'(by have := (List.mem_range'_1.mp ha).2; omega))[x_1.val]'(by
                            have := (List.mem_range'_1.mp x_1.property).2; omega)))[0]
                        (by
                          have h_a : a < n1 := by
                            have := (List.mem_range'_1.mp ha).2; omega
                          have h_x : x_1.val < n2 := by
                            have := (List.mem_range'_1.mp x_1.property).2; omega
                          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt a n2 x_1.val n1 h_a h_x
                          have h_eq : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
                          omega)).set (2 * (a * n2 + x_1.val) + 1)
                        (Spec.FrodoKEM.encodeSignedEntry sl
                          ((M[a]'(by have := (List.mem_range'_1.mp ha).2; omega))[x_1.val]'(by
                            have := (List.mem_range'_1.mp x_1.property).2; omega)))[1]
                        (by
                          have h_a : a < n1 := by
                            have := (List.mem_range'_1.mp ha).2; omega
                          have h_x : x_1.val < n2 := by
                            have := (List.mem_range'_1.mp x_1.property).2; omega
                          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt a n2 x_1.val n1 h_a h_x
                          have h_eq : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
                          omega))
                  b)
              a ha b')[pos']'hpos'
            = (if pos' % 2 = 0
                then (Spec.FrodoKEM.encodeSignedEntry sl
                       ((M[a]'h_a)[(pos' - 2 * (a * n2)) / 2]'hδ_half))[0]
                else (Spec.FrodoKEM.encodeSignedEntry sl
                       ((M[a]'h_a)[(pos' - 2 * (a * n2)) / 2]'hδ_half))[1]) from by
            simp only
            rw [show
              (if pos' % 2 = 0
                then (Spec.FrodoKEM.encodeSignedEntry sl
                       ((M[a]'h_a)[(pos' - 2 * (a * n2)) / 2]'hδ_half))[0]
                else (Spec.FrodoKEM.encodeSignedEntry sl
                       ((M[a]'h_a)[(pos' - 2 * (a * n2)) / 2]'hδ_half))[1])
              = (if pos' % 2 = 0
                  then ((fun A j => if h_a : A < n1 then if h : j < n2 then
                                      (Spec.FrodoKEM.encodeSignedEntry sl ((M[A]'h_a)[j]'h))[0]
                                    else 0 else 0) a ((pos' - 2 * (a * n2)) / 2))
                  else ((fun A j => if h_a : A < n1 then if h : j < n2 then
                                      (Spec.FrodoKEM.encodeSignedEntry sl ((M[A]'h_a)[j]'h))[1]
                                    else 0 else 0) a ((pos' - 2 * (a * n2)) / 2))) from by
              simp only [dif_pos h_a, dif_pos hδ_half]]
            rw [← encodeSignedMatrix_inner_get_in_stripe (α := Byte) n1 n2 a h_a
                  (g0 := fun A j =>
                    if h_a : A < n1 then
                      if h : j < n2 then
                        (Spec.FrodoKEM.encodeSignedEntry sl ((M[A]'h_a)[j]'h))[0]
                      else 0
                    else 0)
                  (g1 := fun A j =>
                    if h_a : A < n1 then
                      if h : j < n2 then
                        (Spec.FrodoKEM.encodeSignedEntry sl ((M[A]'h_a)[j]'h))[1]
                      else 0
                    else 0)
                  b' pos' hpos' h_lo' h_hi']
            apply congrArg (fun v : Vector Byte (2 * n1 * n2) => v[pos']'hpos')
            refine FoldlHelpers.foldl_body_congr _ _ _ _ ?_
            intro x _ b_2
            have h_x : x.val < n2 := by
              have := (List.mem_range'_1.mp x.property).2; omega
            simp only [dif_pos h_a, dif_pos h_x]]
          -- Now goal: bare-byte form = f a ha (pos' - (0 + a*(2*n2)))
          have h_δ_eq : pos' - (0 + a * (2 * n2)) = pos' - 2 * (a * n2) := by
            have h_eq : 0 + a * (2 * n2) = 2 * (a * n2) := by ring
            rw [h_eq]
          rw [h_δ_eq]
          simp only [dif_pos h_a, dif_pos hδ_half]
          rw [show (pos' - 2 * (a * n2)) % 2 = pos' % 2 from by omega])
        (h_outside := by
          intro a ha b' pos' hpos' h_out
          have h_a : a < n1 := by have := (List.mem_range'_1.mp ha).2; omega
          have h_off_eq : 0 + a * (2 * n2) = 2 * (a * n2) := by ring
          have h_out' : pos' < 2 * (a * n2) ∨ 2 * (a * n2) + 2 * n2 ≤ pos' := by
            rcases h_out with h | h
            · left; omega
            · right; omega
          -- Bridge bare foldl body to defensive foldl body via reverse rewrite.
          show
            ((fun a ha b =>
                (List.range' 0 n2).attach.foldl
                  (fun (b_2 : Vector Byte (2 * n1 * n2))
                       (x_1 : {a' // a' ∈ List.range' 0 n2}) =>
                    (b_2.set (2 * (a * n2 + x_1.val))
                        (Spec.FrodoKEM.encodeSignedEntry sl
                          ((M[a]'(by have := (List.mem_range'_1.mp ha).2; omega))[x_1.val]'(by
                            have := (List.mem_range'_1.mp x_1.property).2; omega)))[0]
                        (by
                          have h_a : a < n1 := by
                            have := (List.mem_range'_1.mp ha).2; omega
                          have h_x : x_1.val < n2 := by
                            have := (List.mem_range'_1.mp x_1.property).2; omega
                          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt a n2 x_1.val n1 h_a h_x
                          have h_eq : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
                          omega)).set (2 * (a * n2 + x_1.val) + 1)
                        (Spec.FrodoKEM.encodeSignedEntry sl
                          ((M[a]'(by have := (List.mem_range'_1.mp ha).2; omega))[x_1.val]'(by
                            have := (List.mem_range'_1.mp x_1.property).2; omega)))[1]
                        (by
                          have h_a : a < n1 := by
                            have := (List.mem_range'_1.mp ha).2; omega
                          have h_x : x_1.val < n2 := by
                            have := (List.mem_range'_1.mp x_1.property).2; omega
                          have := Spec.FrodoKEM.Bounds.idx_mul_add_lt a n2 x_1.val n1 h_a h_x
                          have h_eq : 2 * n1 * n2 = 2 * (n1 * n2) := by ring
                          omega))
                  b)
              a ha b')[pos']'hpos' = b'[pos']'hpos'
          simp only
          rw [← encodeSignedMatrix_inner_get_outside_stripe (α := Byte) n1 n2 a h_a
                (g0 := fun A j =>
                  if h_a : A < n1 then
                    if h : j < n2 then
                      (Spec.FrodoKEM.encodeSignedEntry sl ((M[A]'h_a)[j]'h))[0]
                    else 0
                  else 0)
                (g1 := fun A j =>
                  if h_a : A < n1 then
                    if h : j < n2 then
                      (Spec.FrodoKEM.encodeSignedEntry sl ((M[A]'h_a)[j]'h))[1]
                    else 0
                  else 0)
                b' pos' hpos' h_out']
          apply congrArg (fun v : Vector Byte (2 * n1 * n2) => v[pos']'hpos')
          refine FoldlHelpers.foldl_body_congr _ _ _ _ ?_
          intro x _ b_2
          have h_x : x.val < n2 := by
            have := (List.mem_range'_1.mp x.property).2; omega
          simp only [dif_pos h_a, dif_pos h_x])
        (Vector.replicate (2 * n1 * n2) 0) pos hpos]
  set i := pos / (2 * n2) with hi_def
  have hi : i < n1 := by
    rw [hi_def]; apply Nat.div_lt_of_lt_mul
    have h_n_eq : 2 * n2 * n1 = 2 * n1 * n2 := by ring
    rw [h_n_eq]; exact hpos
  have h_i_mem : i ∈ List.range' 0 n1 :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hi⟩
  have h_div_le : i * (2 * n2) ≤ pos := by
    rw [hi_def]; exact Nat.div_mul_le_self pos (2 * n2)
  have h_mod_lt : pos % (2 * n2) < 2 * n2 := Nat.mod_lt _ (by omega)
  have h_div_add_mod : i * (2 * n2) + pos % (2 * n2) = pos := by
    rw [hi_def, Nat.mul_comm (pos / (2 * n2)) (2 * n2)]
    exact Nat.div_add_mod pos (2 * n2)
  have h_stripe : 0 + i * (2 * n2) ≤ pos ∧ pos < 0 + i * (2 * n2) + 2 * n2 := by
    refine ⟨by omega, ?_⟩
    omega
  have h_ex : ∃ a ∈ List.range' 0 n1, 0 + a * (2 * n2) ≤ pos ∧ pos < 0 + a * (2 * n2) + 2 * n2 :=
    ⟨i, h_i_mem, h_stripe⟩
  rw [dif_pos h_ex]
  have h_choose : h_ex.choose = i := by
    have hsp := h_ex.choose_spec
    by_contra hne
    rcases Nat.lt_or_ge h_ex.choose i with h | h
    · have h_le : (h_ex.choose + 1) * (2 * n2) ≤ i * (2 * n2) :=
        Nat.mul_le_mul_right _ h
      have h_eq : (h_ex.choose + 1) * (2 * n2) = h_ex.choose * (2 * n2) + 2 * n2 := by ring
      have h1 := hsp.2.2
      have h2 := h_stripe.1
      omega
    · have hgt : i < h_ex.choose := lt_of_le_of_ne h (Ne.symm hne)
      have h_le : (i + 1) * (2 * n2) ≤ h_ex.choose * (2 * n2) :=
        Nat.mul_le_mul_right _ hgt
      have h_eq : (i + 1) * (2 * n2) = i * (2 * n2) + 2 * n2 := by ring
      have h1 := h_stripe.2
      have h2 := hsp.2.1
      omega
  rw [h_choose]
  have hj_def : (pos - (0 + i * (2 * n2))) / 2 = (pos % (2 * n2)) / 2 := by
    have h_eq : pos - (0 + i * (2 * n2)) = pos - i * (2 * n2) := by omega
    rw [h_eq]
    have h_mod_eq : pos - i * (2 * n2) = pos % (2 * n2) := by
      have := h_div_add_mod
      omega
    rw [h_mod_eq]
  rw [hj_def]
  have hj : (pos % (2 * n2)) / 2 < n2 := by omega
  simp only [dif_pos hi, dif_pos hj]
  have h_par_eq : (pos - (0 + i * (2 * n2))) % 2 = pos % 2 := by
    have h_eq : pos - (0 + i * (2 * n2)) = pos - i * (2 * n2) := by omega
    rw [h_eq]
    have h_eq2 : i * (2 * n2) = 2 * (i * n2) := by ring
    rw [h_eq2]
    omega
  rw [h_par_eq]

/-! ### `sliceToSpec_eq_encodeSignedMatrix` — main matrix-level bridge

Consumer of `encodeSignedMatrix_getElem` and `encodeSignedEntry_eq_toLE16_of_range`.
Given the per-byte LE split (from `u16_to_bytes_le_into.spec`) and the canonical
sample-range guarantee (propagated through the SHAKE-and-sample pipeline), this
identifies a `Slice U8`'s `toSpec` with `Spec.FrodoKEM.encodeSignedMatrix` applied
to the matrix view of the source `Slice U16`. Used in KeyGen/Encaps/Decaps to
discharge the SK / encoded-S equations. -/

theorem sliceToSpec_eq_encodeSignedMatrix
    (sl : Spec.FrodoKEM.SecurityLevel) {n1 n2 : ℕ} (h_n2_pos : 0 < n2)
    (dst : Slice U8) (src : Slice U16)
    (h_dst_len : dst.length = 2 * n1 * n2)
    (h_src_wf : wfMatrixShape src n1 n2)
    (h_pair : ∀ i : ℕ, (hi : i < src.length) →
      (dst.val[2 * i]'(by
          have _h1 : i < n1 * n2 := h_src_wf ▸ hi
          have h_n_eq : 2 * (n1 * n2) = 2 * n1 * n2 := by ring
          show 2 * i < dst.val.length
          have h_len_eq : dst.val.length = dst.length := rfl
          rw [h_len_eq, h_dst_len]; omega)).val =
        (src.val[i]'hi).val % 256 ∧
      (dst.val[2 * i + 1]'(by
          have _h1 : i < n1 * n2 := h_src_wf ▸ hi
          have h_n_eq : 2 * (n1 * n2) = 2 * n1 * n2 := by ring
          show 2 * i + 1 < dst.val.length
          have h_len_eq : dst.val.length = dst.length := rfl
          rw [h_len_eq, h_dst_len]; omega)).val =
        (src.val[i]'hi).val / 256)
    (h_range : ∀ k : ℕ, (hk : k < src.length) →
      (src.val[k]'hk).val ≤ d sl ∨ 2^16 - d sl ≤ (src.val[k]'hk).val) :
    dst.toSpec (2 * n1 * n2) h_dst_len =
      Spec.FrodoKEM.encodeSignedMatrix sl
        (Slice.toMatrix sl src h_src_wf) := by
  apply Vector.ext
  intro pos h_pos
  -- LHS: (dst.val[pos]).bv  via sliceToSpecBytes def.
  simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn]
  -- RHS: per-cell extractor. The let/have-form in the result is reduced by `dsimp only`.
  rw [encodeSignedMatrix_getElem sl _ pos h_pos h_n2_pos]
  dsimp only
  -- Bounds on i = pos/(2*n2), j = (pos%(2*n2))/2.
  have hi : pos / (2 * n2) < n1 := by
    apply Nat.div_lt_of_lt_mul
    have h_n_eq : 2 * n2 * n1 = 2 * n1 * n2 := by ring
    rw [h_n_eq]; exact h_pos
  have hj : pos % (2 * n2) / 2 < n2 :=
    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))
  -- k := i * n2 + j is the source index.
  have hk_src : pos / (2 * n2) * n2 + pos % (2 * n2) / 2 < src.length := by
    rw [h_src_wf]
    exact Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ hi hj
  -- `Slice.toMatrix` indexed by (i, j) is `u16ToZq sl src.val[i*n2 + j]`.
  have h_mat_get :
      (((Slice.toMatrix sl src h_src_wf)[pos / (2 * n2)]'hi)[pos % (2 * n2) / 2]'hj) =
        u16ToZq sl (src.val[pos / (2 * n2) * n2 + pos % (2 * n2) / 2]'hk_src) := by
    simp only [Slice.toMatrix]
    rw [toMatrixQ_getElem sl _ _ _ hi hj]
    rfl
  rw [h_mat_get]
  -- Abbreviate the source index for readability.
  -- pos = 2 * k + r with k = i*n2 + j, r = pos % 2.
  have h_div_add_mod : 2 * n2 * (pos / (2 * n2)) + pos % (2 * n2) = pos :=
    Nat.div_add_mod pos (2 * n2)
  have h_inner : 2 * (pos % (2 * n2) / 2) + pos % (2 * n2) % 2 = pos % (2 * n2) :=
    Nat.div_add_mod (pos % (2 * n2)) 2
  have h_par : pos % (2 * n2) % 2 = pos % 2 := by
    have h_eq : 2 * n2 * (pos / (2 * n2)) = 2 * (n2 * (pos / (2 * n2))) := by ring
    omega
  have h_mul_swap : pos / (2 * n2) * n2 = n2 * (pos / (2 * n2)) := by ring
  have h_two_n2_swap : 2 * n2 * (pos / (2 * n2)) = 2 * (pos / (2 * n2) * n2) := by ring
  -- Apply the encodeSignedEntry → toLE16 identification under h_range.
  rw [encodeSignedEntry_eq_toLE16_of_range sl _ (h_range _ hk_src)]
  -- Unfold toLE16.
  unfold Spec.FrodoKEM.toLE16
  -- Now both sides are BitVec 8 equalities; case-split on r = pos%2.
  have h_pair_k := h_pair _ hk_src
  set k := pos / (2 * n2) * n2 + pos % (2 * n2) / 2 with hk_def
  have h_x16 : (src.val[k]'hk_src).val < 2^16 := (src.val[k]'hk_src).hBounds
  by_cases h_r : pos % 2 = 0
  · -- r = 0 case: byte 0 = src[k].val % 256.
    rw [if_pos h_r]
    have h_pos_eq : pos = 2 * k := by
      rw [hk_def]; omega
    have h_b0 := h_pair_k.1
    have h_lt : (src.val[k]'hk_src).val % 256 < 2^8 := by omega
    rw [getElem_congr_idx (c := dst.val) h_pos_eq, if_pos h_x16]
    show (dst.val[2 * k]'_).bv = _
    apply BitVec.eq_of_toNat_eq
    show (dst.val[2 * k]'_).val = _
    rw [h_b0]
    simp [BitVec.toNat_ofNat]
  · -- r = 1 case: byte 1 = src[k].val / 256.
    rw [if_neg h_r]
    have h_r_eq : pos % 2 = 1 := by omega
    have h_pos_eq : pos = 2 * k + 1 := by
      rw [hk_def]; omega
    have h_b1 := h_pair_k.2
    have h_lt : (src.val[k]'hk_src).val / 256 < 2^8 := by
      apply Nat.div_lt_iff_lt_mul (by decide) |>.mpr
      exact h_x16
    rw [getElem_congr_idx (c := dst.val) h_pos_eq, if_pos h_x16]
    show (dst.val[2 * k + 1]'_).bv = _
    apply BitVec.eq_of_toNat_eq
    show (dst.val[2 * k + 1]'_).val = _
    rw [h_b1]
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
               List.getElem_cons_zero]
    exact (Nat.mod_eq_of_lt h_lt).symm

end Properties.FrodoKEM
