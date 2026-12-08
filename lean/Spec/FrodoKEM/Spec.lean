import Spec.SHA3.Spec
import Spec.AES.Spec
import Spec.Round

/-!
# FrodoKEM

Based on: draft-longa-cfrg-frodokem-03: FrodoKEM: key encapsulation from learning with errors
URL: https://www.ietf.org/archive/id/draft-longa-cfrg-frodokem-03.txt

All algorithm, section, and equation references are to draft-longa-cfrg-frodokem-03.

## Mechanization notes

- **Matrices** are `Vector (Vector (ZMod q) n2) n1` (row-major). Indexing is `M[i][j]`
  for `0 ≤ i < n1, 0 ≤ j < n2`, matching the standard. Matrix multiplication, addition,
  subtraction, and transpose are defined explicitly.
- **Modular arithmetic** uses `ZMod q` where `q = 2^D`. Since `q > 0`, `ZMod q = Fin q`
  and `.val` extracts the natural number representative in `{0, ..., q-1}`.
- **SHAKE(x, y)** in the standard takes a bit string `x` and output bitlength `y`.
  We use byte-level `SHA3.shake128`/`SHA3.shake256` from SHA3New.lean, converting
  bit lengths to byte lengths (all output lengths in the standard are multiples of 8).
  The standard's `SHAKE` refers to SHAKE128 for SL640 and SHAKE256 for SL976/SL1344
  (Table 1).
- **AES128(k, a)** is `AES.encrypt (p := .aes128) k a` from AES.lean.
- **Byte encoding (§6.1)** matches the project's existing little-endian `𝔹` convention.
  We reuse `bytesToBits`/`bitsToBytes` from Spec.lean.
- **Packing byte encoding (§6.2)** uses big-endian bit-to-byte ordering (MSB first),
  which differs from §6.1. Dedicated `bitsToBytesBE`/`bytesToBitsBE` helpers are defined.
- **Rounding** `⌊ x ⌉` (round to nearest, ties up) uses `⌈ x ⌋` from Round.lean,
  which computes `⌊ x + 1/2 ⌋`.
- **Sample** (§6.5): the standard defines `t = r[1]*2^0 + ... + r[15]*2^14` on
  individual bits. Since the input is 2 bytes, this is algebraically equivalent to
  `t = (r as 16-bit LE value) / 2`, which we use here. The sign bit `r[0]` is
  the LSB of byte 0. This is a deliberate deviation for byte-level simplicity.
- **S^T encoding in sk** (§7.1): each coefficient is a signed 16-bit integer in
  little-endian byte order. We define `encodeSignedMatrix`/`decodeSignedMatrix`.
- **Parameter set naming.** The standard defines 12 parameter sets as
  `{FrodoKEM, eFrodoKEM} × {640, 976, 1344} × {AES, SHAKE}`. We factor this into
  `SecurityLevel × Variant × PRG`.
- **`Encrypt` helper.** We define a shared `Encrypt` function factoring the common
  encryption core of §7.2 (Encapsulate) and §7.3 (Decapsulate). This function has
  no counterpart in the standard. It is currently unused; the top-level functions
  inline the encryption steps for easier review against the RFC.
-/

namespace Spec.FrodoKEM

open Spec (𝔹 bytesToBits bitsToBytes)
open Aeneas (rat_round)
open Aeneas.Notations.SRRange
open Spec.Notations

abbrev BitString (n : ℕ) := Vector Bool n

scoped macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

/-! ## Bounds infrastructure for `get_elem_tactic`

These scoped lemmas let `grind` discharge array-index bounds arising from `for`
loops over `SRRange`. They are activated by `open FrodoKEM.Bounds`. -/

namespace Bounds

open Aeneas in
@[scoped simp, scoped scalar_tac_simps, scoped grind =, scoped agrind =]
theorem mem_srrange_step_one {i start stop : Nat} {h : 0 < 1} :
    i ∈ ({ start, stop, step := 1, step_pos := h } : SRRange) ↔
    start ≤ i ∧ i < stop := by
  simp only [Membership.mem, Nat.mod_one, and_true]

open Aeneas in
/-- Forward-chaining: extract `i < stop` from `i ∈ [start : stop]`. -/
@[scoped grind →]
theorem srrange_upper {i start stop : Nat} {h : 0 < 1}
    (hm : i ∈ ({ start, stop, step := 1, step_pos := h } : SRRange)) :
    i < stop := by
  rw [mem_srrange_step_one] at hm; exact hm.2

open Aeneas in
/-- Forward-chaining: extract `start ≤ i` from `i ∈ [start : stop]`. -/
@[scoped grind →]
theorem srrange_lower {i start stop : Nat} {h : 0 < 1}
    (hm : i ∈ ({ start, stop, step := 1, step_pos := h } : SRRange)) :
    start ≤ i := by
  rw [mem_srrange_step_one] at hm; exact hm.1

/-- `i * d + j < n * d` from `i < n, j < d` (nonlinear). -/
@[scoped grind ←]
theorem idx_mul_add_lt (i d j n : Nat) (hi : i < n) (hj : j < d) :
    i * d + j < n * d := by
  calc i * d + j < i * d + d := by agrind
    _ = (i + 1) * d := by ring
    _ ≤ n * d := Nat.mul_le_mul_right d hi

/-- `(i * n2 + j) * D + k < D * n1 * n2` from `i < n1, j < n2, k < D` (triple nonlinear). -/
@[scoped grind ←]
theorem composite_idx_lt (i n2 j n1 D k : Nat) (hi : i < n1) (hj : j < n2) (hk : k < D) :
    (i * n2 + j) * D + k < D * n1 * n2 := by
  have h1 : i * n2 + j < n1 * n2 := idx_mul_add_lt i n2 j n1 hi hj
  calc (i * n2 + j) * D + k < (i * n2 + j) * D + D := by agrind
    _ = (i * n2 + j + 1) * D := by ring
    _ ≤ n1 * n2 * D := Nat.mul_le_mul_right D h1
    _ = D * n1 * n2 := by ring

/-- `2 * (i * n2 + j) < 2 * n1 * n2` from `i < n1, j < n2`. -/
@[scoped grind ←]
theorem double_idx_lt (i n2 j n1 : Nat) (hi : i < n1) (hj : j < n2) :
    2 * (i * n2 + j) < 2 * n1 * n2 := by
  have h1 : i * n2 + j < n1 * n2 := idx_mul_add_lt i n2 j n1 hi hj
  calc 2 * (i * n2 + j) < 2 * (n1 * n2) := by agrind
    _ = 2 * n1 * n2 := by ring

/-- `2 * (i * n2 + j) + 1 < 2 * n1 * n2` from `i < n1, j < n2`. -/
@[scoped grind ←]
theorem double_idx_succ_lt (i n2 j n1 : Nat) (hi : i < n1) (hj : j < n2) :
    2 * (i * n2 + j) + 1 < 2 * n1 * n2 := by
  have h1 : 2 * (i * n2 + j) < 2 * n1 * n2 := double_idx_lt i n2 j n1 hi hj
  agrind

/-- `2 * (i * n2 + j) + 2 ≤ 2 * n1 * n2` from `i < n1, j < n2` (for `slice` bounds). -/
@[scoped grind ←]
theorem double_idx_add_two_le (i n2 j n1 : Nat) (hi : i < n1) (hj : j < n2) :
    2 * (i * n2 + j) + 2 ≤ 2 * n1 * n2 := by
  have h1 : 2 * (i * n2 + j) + 1 < 2 * n1 * n2 := double_idx_succ_lt i n2 j n1 hi hj
  agrind

end Bounds

open Bounds

/-- Tactic to discharge nonlinear index bounds from SRRange memberships.
    Extracts bounds from memberships, then applies the matching bounds lemma. -/
local macro "idx_bound" : tactic =>
  `(tactic| first
    | exact composite_idx_lt _ _ _ _ _ _ (srrange_lt ‹_›) (srrange_lt ‹_›) (srrange_lt ‹_›)
    | exact double_idx_add_two_le _ _ _ _ (srrange_lt ‹_›) (srrange_lt ‹_›)
    | exact double_idx_succ_lt _ _ _ _ (srrange_lt ‹_›) (srrange_lt ‹_›)
    | exact double_idx_lt _ _ _ _ (srrange_lt ‹_›) (srrange_lt ‹_›)
    | exact idx_mul_add_lt _ _ _ _ (srrange_lt ‹_›) (srrange_lt ‹_›)
    | grind)

/-! ## §5 Parameters -/

inductive SecurityLevel where
  | SL640
  | SL976
  | SL1344

inductive Variant where
  | Standard
  | Ephemeral

/-- PRG choice for matrix A generation (§6.7, §8). -/
inductive PRG where | AES | SHAKE

structure Params where
  sl : SecurityLevel
  variant : Variant
  prg : PRG

/-- Coercion lets us write `D p`, `n p`, `SHAKE p`, etc. instead of `D p.sl`, `n p.sl`, etc.
    All `SecurityLevel`-indexed functions automatically accept `Params`. -/
instance : Coe Params SecurityLevel where coe p := p.sl

abbrev D : SecurityLevel → ℕ
  | .SL640 => 15 | .SL976 => 16 | .SL1344 => 16

abbrev q (sl : SecurityLevel) : ℕ := 2 ^ D sl

abbrev n : SecurityLevel → ℕ
  | .SL640 => 640 | .SL976 => 976 | .SL1344 => 1344

abbrev nbar : ℕ := 8

abbrev B : SecurityLevel → ℕ
  | .SL640 => 2 | .SL976 => 3 | .SL1344 => 4

/-- `d`: positive integer defining the support of `X` (§5). -/
abbrev d : SecurityLevel → ℕ
  | .SL640 => 12 | .SL976 => 10 | .SL1344 => 6

/-- `lenA`: bitlength of seeds for generation of matrix A (§5). -/
abbrev lenA : ℕ := 128

/-- `lensec`: number of bits matching the bit-security level (§5). -/
abbrev lensec : SecurityLevel → ℕ
  | .SL640 => 128 | .SL976 => 192 | .SL1344 => 256

/-- `lenSE`: bitlength of seedSE (§5, Tables 2–3). -/
abbrev lenSE : Params → ℕ
  | ⟨.SL640,  .Standard, _⟩  => 256
  | ⟨.SL976,  .Standard, _⟩  => 384
  | ⟨.SL1344, .Standard, _⟩  => 512
  | ⟨.SL640,  .Ephemeral, _⟩ => 128
  | ⟨.SL976,  .Ephemeral, _⟩ => 192
  | ⟨.SL1344, .Ephemeral, _⟩ => 256

/-- `lensalt`: bitlength of salt (§5, Tables 2–3). -/
abbrev lensalt : Params → ℕ
  | ⟨.SL640,  .Standard, _⟩  => 256
  | ⟨.SL976,  .Standard, _⟩  => 384
  | ⟨.SL1344, .Standard, _⟩  => 512
  | ⟨_, .Ephemeral, _⟩       => 0

/-! ## §9.1 Distribution Tables (Table 5) -/

/-- `T_X`: CDF table for the error distribution (§9.1, Table 5). -/
def T_X : (sl : SecurityLevel) → Vector ℕ (d sl + 1)
  | .SL640  => #v[4643, 13363, 20579, 25843, 29227, 31145, 32103, 32525,
                   32689, 32745, 32762, 32766, 32767]
  | .SL976  => #v[5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731,
                   32760, 32766, 32767]
  | .SL1344 => #v[9142, 23462, 30338, 32361, 32725, 32765, 32767]

/-- `P_X`: weights of the support values `{0, ±1, ±2, ..., ±d}` (§9.1, Table 5).
    Probability is `weight / 2^16`. Satisfies `P_X[0] + 2 * ∑ P_X[1:] = 2^16`. -/
def P_X : (sl : SecurityLevel) → Vector ℕ (d sl + 1)
  | .SL640  => #v[9288, 8720, 7216, 5264, 3384, 1918, 958, 422, 164, 56, 17, 4, 1]
  | .SL976  => #v[11278, 10277, 7774, 4882, 2545, 1101, 396, 118, 29, 6, 1]
  | .SL1344 => #v[18286, 14320, 6876, 2023, 364, 40, 2]

/-! ## SHAKE Wrapper

The standard uses `SHAKE` to denote the parameter-set-specific SHAKE variant:
SHAKE128 for SL640, SHAKE256 for SL976 and SL1344 (Table 1).
`outBits` is the output length in bits, as in the standard; returns `outBits / 8` bytes. -/

def SHAKE (sl : SecurityLevel) {len : ℕ} (input : 𝔹 len) (outBits : ℕ) : 𝔹 (outBits / 8) :=
  match sl with
  | .SL640            => SHA3.shake128 input (outBits / 8)
  | .SL976 | .SL1344  => SHA3.shake256 input (outBits / 8)

/-! ## AES128 Wrapper (§4) -/

def AES128 (key : 𝔹 16) (input : 𝔹 16) : 𝔹 16 :=
  AES.encrypt (p := .aes128) key input

/-! ## Byte Slice Helper

`slice` from `Defs.lean` extracts `len` bytes starting at position `off`,
avoiding the `extract` + `cast` pattern. -/

/-- Encode a natural number `v < 2^16` as 2 bytes in little-endian byte order (§6.1). -/
def toLE16 (v : Nat) : 𝔹 2 :=
  assert! v < 2 ^ 16
  #v[(v % 256 : Nat), (v / 256 : Nat)]

/-! ## Matrix Type and Operations -/

/-- Matrix with `rows` rows, `cols` columns, entries in `ZMod q`. -/
abbrev MatrixQ (rows cols q : ℕ) := Vector (Vector (ZMod q) cols) rows

section MatrixQ
variable {r c c2 q : ℕ}

def MatrixQ.zero (r c q : ℕ) : MatrixQ r c q :=
  Vector.replicate r (Vector.replicate c 0)

def MatrixQ.update (M : MatrixQ r c q) (i j : ℕ) (v : ZMod q)
    (_ : i < r := by get_elem_tactic) (_ : j < c := by get_elem_tactic) : MatrixQ r c q :=
  M.set i (M[i].set j v)

instance : Add (MatrixQ r c q) where
  add A B := Vector.ofFn fun i => Vector.ofFn fun j => A[i][j] + B[i][j]

instance : Sub (MatrixQ r c q) where
  sub A B := Vector.ofFn fun i => Vector.ofFn fun j => A[i][j] - B[i][j]

def MatrixQ.mul (A : MatrixQ r c q) (B : MatrixQ c c2 q) : MatrixQ r c2 q :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    Finset.univ.sum fun (k : Fin c) => A[i][k] * B[k][j]

instance : HMul (MatrixQ r c q) (MatrixQ c c2 q) (MatrixQ r c2 q) where
  hMul := MatrixQ.mul

def MatrixQ.transpose (A : MatrixQ r c q) : MatrixQ c r q :=
  Vector.ofFn fun j => Vector.ofFn fun i => A[i][j]

scoped postfix:max "ᵀ" => MatrixQ.transpose

instance [DecidableEq (ZMod q)] : BEq (MatrixQ r c q) where
  beq A B := decide (A = B)

end MatrixQ

/-! ## §6.2 Byte Encoding of Bit Strings for the Packing Functions

Pack and Unpack use big-endian (MSB-first) bit-to-byte ordering,
unlike the standard little-endian encoding of §6.1. -/

/-- Convert a bit string to bytes using the §6.2 big-endian convention:
    `byte[i] = b[8i] * 2^7 + b[8i+1] * 2^6 + ... + b[8i+7] * 2^0`. -/
def bitsToBytesBE {ℓ : ℕ} (b : BitString (8 * ℓ)) : 𝔹 ℓ := Id.run do
  let mut bytes := Vector.replicate ℓ (0 : Byte)
  for hi : i in [0 : ℓ] do
    let mut byte : Byte := 0
    for hj : j in [0 : 8] do
      byte := byte + ((b[8 * i + j]).toNat * 2 ^ (7 - j) : Byte)
    bytes := bytes.set i byte
  pure bytes

/-- Convert bytes to a bit string using the §6.2 big-endian convention. -/
def bytesToBitsBE {ℓ : ℕ} (bytes : 𝔹 ℓ) : BitString (8 * ℓ) := Id.run do
  let mut b := Vector.replicate (8 * ℓ) false
  for hi : i in [0 : ℓ] do
    let mut byte := bytes[i]
    for hj : j in [0 : 8] do
      b := b.set (8 * i + (7 - j)) (byte % 2 ≠ 0)
      byte := byte / 2
  pure b

/-! ## §6.3 Matrix Encoding of Bit Strings -/

/-- `ec(val) = val * q / 2^B` (§6.3).
    Since `q = 2^D` and `B ≤ D`, we have `q / 2^B = 2^(D-B)`, which is exact. -/
def ec (sl : SecurityLevel) (val : ℕ) : ZMod (q sl) :=
  val * 2 ^ (D sl - B sl)

/-- `dc(c) = ⌊ c * 2^B / q ⌉ mod 2^B` (§6.3).
    Rounds `c * 2^B / q` to the nearest integer (ties up), then reduces mod `2^B`. -/
def dc (sl : SecurityLevel) (c : ZMod (q sl)) : ℕ :=
  (⌈ (c.val * 2 ^ B sl : ℚ) / (q sl : ℚ) ⌋).toNat % 2 ^ B sl

/-- `Encode(b)`: encode a bit string of length `B * nbar^2` as an `nbar × nbar` matrix (§6.3). -/
def Encode (sl : SecurityLevel) (b : BitString (B sl * nbar * nbar)) :
    MatrixQ nbar nbar (q sl) := Id.run do
  let mut C := MatrixQ.zero nbar nbar (q sl)
  for hi : i in [: nbar] do
    for hj : j in [: nbar] do
      let mut val : ℕ := 0
      for hk : k in [: B sl] do
        val := val + b[(i * nbar + j) * B sl + k].toNat * 2 ^ k
      C := C.update i j (ec sl val)
  pure C

/-- `Decode(C)`: decode an `nbar × nbar` matrix to a bit string of length `B * nbar^2` (§6.3). -/
def Decode (sl : SecurityLevel) (C : MatrixQ nbar nbar (q sl)) :
    BitString (B sl * nbar * nbar) := Id.run do
  let mut b : BitString (B sl * nbar * nbar) := Vector.replicate _ 0
  for hi : i in [: nbar] do
    for hj : j in [: nbar] do
      let c := dc sl C[i][j]
      for hk : k in [: B sl] do
        b := b.set ((i * nbar + j) * B sl + k) (c.testBit k)
  pure b

/-! ## §6.4 Packing Matrices Modulo q -/

/-- `Pack(C, n1, n2)`: pack an `n1 × n2` matrix with entries in `Z_q` to a byte array
    by concatenating the D-bit coefficients in big-endian bit order (§6.2, §6.4). -/
def Pack (sl : SecurityLevel) {n1 n2 : ℕ} (C : MatrixQ n1 n2 (q sl))
    (h8 : 8 ∣ D sl * n1 * n2 := by grind) :
    𝔹 (D sl * n1 * n2 / 8) := Id.run do
  let mut b := Vector.replicate (D sl * n1 * n2) false
  for hi : i in [: n1] do
    for hj : j in [: n2] do
      let Cij := C[i][j].val
      for hk : k in [: D sl] do
        b := b.set ((i * n2 + j) * D sl + k)
          (Cij.testBit (D sl - 1 - k)) (by idx_bound)
  bitsToBytesBE (b.cast (by grind))

/-- `Unpack(o, n1, n2)`: unpack a byte array to an `n1 × n2` matrix (§6.4). -/
def Unpack (sl : SecurityLevel) {n1 n2 : ℕ} (o : 𝔹 (D sl * n1 * n2 / 8))
    (h8 : 8 ∣ D sl * n1 * n2 := by grind) :
    MatrixQ n1 n2 (q sl) := Id.run do
  let b := (bytesToBitsBE o).cast (Nat.mul_div_cancel' h8)
  let mut C := MatrixQ.zero n1 n2 (q sl)
  for hi : i in [: n1] do
    for hj : j in [: n2] do
      let mut Cij : ℕ := 0
      for hk : k in [: D sl] do
        Cij := Cij + (b[(i * n2 + j) * D sl + k]'(by idx_bound)).toNat * 2 ^ (D sl - 1 - k)
      C := C.update i j Cij
  pure C

/-! ## §6.5 Sampling from the Error Distribution -/

/-- `Sample(r)`: sample from the error distribution `X` using a 16-bit string `r` (§6.5).
    Returns an element of `ZMod q` (negative values wrap around mod `q`).
    Uses the identity: `t = r[1]*2^0 + ... + r[15]*2^14 = (r as 16-bit LE value) / 2`. -/
def Sample (sl : SecurityLevel) (r : 𝔹 2) : ZMod (q sl) :=
  let v : ℕ := r[0].val + r[1].val * 256
  let t := v / 2
  Id.run do
    let mut e := 0
    for hi : i in [0 : d sl] do
      if t > (T_X sl)[i] then e := e + 1
    if v % 2 = 1 then e := -e
    pure e

/-! ## §6.6 Matrix Sampling from the Error Distribution -/

/-- `SampleMatrix((r^(0), ..., r^(n1*n2-1)), n1, n2)` (§6.6):
    sample an `n1 × n2` matrix by calling `Sample` on successive 16-bit strings.
    Input: `2 * n1 * n2` bytes (each `r^(i)` is 2 bytes). -/
def SampleMatrix (sl : SecurityLevel) {n1 n2 : ℕ} (r : 𝔹 (2 * n1 * n2)) :
    MatrixQ n1 n2 (q sl) := Id.run do
  let mut E := MatrixQ.zero n1 n2 (q sl)
  for hi : i in [0 : n1] do
    for hj : j in [0 : n2] do
      let ri := slice r (2 * (i * n2 + j)) 2 (by idx_bound)
      E := E.update i j (Sample sl ri)
  pure E

/-! ## §6.7 Pseudorandom Matrix Generation -/

/-! ### §6.7.1 Matrix A Generation with AES128 -/

/-- `Gen` using AES128 (§6.7.1): generate the `n × n` pseudorandom matrix `A` from `seedA`.
    Each AES128 call produces 8 coefficients (16 bytes → 8 × 16-bit LE integers). -/
def GenAES (sl : SecurityLevel) (seedA : 𝔹 16) : MatrixQ (n sl) (n sl) (q sl) := Id.run do
  let mut A := MatrixQ.zero (n sl) (n sl) (q sl)
  for hi : i in [0 : n sl] do
    for hj : j in [0 : n sl : 8] do
      -- b = i ‖ j ‖ 0 ‖ 0 ‖ 0 ‖ 0 ‖ 0 ‖ 0  (each unsigned integer as 2 bytes LE, §6.7.1)
      let input : 𝔹 16 := toLE16 i ‖ toLE16 j ‖ Vector.replicate 12 0
      let output := AES128 seedA input
      for hk : k in [0 : 8] do
        let val : ℕ := (output[2 * k]).val + (output[2 * k + 1]).val * 256
        A := A.update i (j + k) ((val % q sl : ℕ) : ZMod (q sl)) (by grind) (by
          cases sl <;> simp_all [FrodoKEM.n, Membership.mem] <;> grind)
  pure A

/-! ### §6.7.2 Matrix A Generation with SHAKE128 -/

/-- `Gen` using SHAKE128 (§6.7.2): generate the `n × n` pseudorandom matrix `A` from `seedA`.
    Each SHAKE128 call produces one full matrix row (`n` coefficients). -/
def GenSHAKE (sl : SecurityLevel) (seedA : 𝔹 16) : MatrixQ (n sl) (n sl) (q sl) := Id.run do
  let mut A := MatrixQ.zero (n sl) (n sl) (q sl)
  for hi : i in [0 : n sl] do
    -- b = i ‖ seedA  (i as 2 bytes LE per §6.1, seedA is 16 bytes)
    let input : 𝔹 18 := toLE16 i ‖ seedA
    let output := SHA3.shake128 input (2 * n sl)
    for hj : j in [0 : n sl] do
      let v : ZMod (q sl) := output[2 * j].val + output[2 * j + 1].val * 256
      A := A.update i j v
  pure A

/-- `Gen(seedA)`: generate the `n × n` pseudorandom matrix `A` (§6.7). -/
def Gen (p : Params) (seedA : 𝔹 16) : MatrixQ (n p) (n p) (q p) :=
  match p.prg with
  | .AES   => GenAES p seedA
  | .SHAKE => GenSHAKE p seedA

/-! ## Signed Matrix Encoding (§7.1)

The secret key stores `S^T` with each coefficient as a signed 16-bit integer
encoded in little-endian byte order:
`value = -c[15] * 2^15 + (c[0] * 2^0 + c[1] * 2^1 + ... + c[14] * 2^14)`. -/

/-- Encode a `ZMod q` entry as a signed 16-bit LE integer (2 bytes).
    Values in `{0, ..., q/2}` are positive; values in `{q/2+1, ..., q-1}` are negative
    (two's complement). -/
def encodeSignedEntry (sl : SecurityLevel) (x : ZMod (q sl)) : 𝔹 2 :=
  let v := x.val
  let w : ℕ := if v ≤ q sl / 2 then v else 2 ^ 16 - (q sl - v)
  toLE16 w

/-- Decode a signed 16-bit LE integer (2 bytes) to `ZMod q`. -/
def decodeSignedEntry (sl : SecurityLevel) (bytes : 𝔹 2) : ZMod (q sl) :=
  let w : ℕ := bytes[0].val + bytes[1].val * 256
  if w < 2 ^ 15 then w
  else - ((2 ^ 16 - w) : ZMod (q sl))

/-- Encode an `n1 × n2` matrix row-by-row as `2 * n1 * n2` bytes of signed 16-bit LE entries. -/
def encodeSignedMatrix {n1 n2 : ℕ} (sl : SecurityLevel) (M : MatrixQ n1 n2 (q sl)) :
    𝔹 (2 * n1 * n2) := Id.run do
  let mut out := Vector.replicate (2 * n1 * n2) (0 : Byte)
  for hi : i in [0 : n1] do
    for hj : j in [0 : n2] do
      let bytes := encodeSignedEntry sl M[i][j]
      out := out.set (2 * (i * n2 + j)) bytes[0] (by idx_bound)
      out := out.set (2 * (i * n2 + j) + 1) bytes[1] (by idx_bound)
  pure out

/-- Decode `2 * n1 * n2` bytes to an `n1 × n2` matrix of signed 16-bit LE entries. -/
def decodeSignedMatrix {n1 n2 : ℕ} (sl : SecurityLevel) (data : 𝔹 (2 * n1 * n2)) :
    MatrixQ n1 n2 (q sl) := Id.run do
  let mut M := MatrixQ.zero n1 n2 (q sl)
  for hi : i in [0 : n1] do
    for hj : j in [0 : n2] do
      let bytes := slice data (2 * (i * n2 + j)) 2 (by idx_bound)
      M := M.update i j (decodeSignedEntry sl bytes)
  pure M

/-! ## §7.1 Key Generation and §7.1.1 Internal Key Generation -/

/-- Byte length of the packed matrix `b = Pack(B, n, nbar)`. -/
abbrev bLen (sl : SecurityLevel) : ℕ := D sl * n sl * nbar / 8

/-- Byte length of the public key `pk = seedA ‖ b`. -/
abbrev pkLen (sl : SecurityLevel) : ℕ := 16 + bLen sl

/-- Byte length of `S^T` encoded as signed 16-bit LE entries. -/
abbrev stLen (sl : SecurityLevel) : ℕ := 2 * nbar * n sl

/-- Byte length of the secret key `sk = s ‖ seedA ‖ b ‖ S^T ‖ pkh`. -/
abbrev skLen (p : Params) : ℕ := lensec p / 8 + pkLen p + stLen p + lensec p / 8

/-- Byte length of `c1 = Pack(B', nbar, n)`. -/
abbrev c1Len (sl : SecurityLevel) : ℕ := D sl * nbar * n sl / 8

/-- Byte length of `c2 = Pack(C, nbar, nbar)`. -/
abbrev c2Len (sl : SecurityLevel) : ℕ := D sl * nbar * nbar / 8

/-- Byte length of the ciphertext `ct = c1 ‖ c2 ‖ salt`. -/
abbrev ctLen (p : Params) : ℕ := c1Len p + c2Len p + lensalt p / 8

/-- Byte length of the shared secret. -/
abbrev ssLen (sl : SecurityLevel) : ℕ := lensec sl / 8

/-- `KeyGenInternal` (§7.1.1): deterministically generate a FrodoKEM keypair `(pk, sk)`.

    Inputs: randomness `s` (lensec bits), `seedSE` (lenSE bits), `z` (lenA bits).
    Outputs: `pk = seedA ‖ b`, `sk = s ‖ seedA ‖ b ‖ S^T ‖ pkh`. -/
def KeyGenInternal (p : Params)
    (s : 𝔹 (ssLen p))
    (seedSE : 𝔹 (lenSE p / 8))
    (z : 𝔹 (lenA / 8)) :
    𝔹 (pkLen p) × 𝔹 (skLen p) :=
  let seedA := SHAKE p z lenA
  let A := Gen p seedA
  let r := SHAKE p (#v[(0x5F : Byte)] ‖ seedSE) (16 * 2 * n p * nbar)
  let ST := SampleMatrix p (slice r 0 (2 * nbar * n p))
  let E := SampleMatrix p (slice r (2 * nbar * n p) (2 * n p * nbar) )
  let S := ST ᵀ
  let B := A * S + E
  let b := Pack p B
  let pk := seedA ‖ b
  let pkh := SHAKE p pk (lensec p)
  let sk := s ‖ pk ‖ encodeSignedMatrix p ST ‖ pkh
  (pk, sk)

/-- `KeyGen` (§7.1), with its three random choices supplied explicitly.

    The draft wrapper samples `s`, `seedSE`, and `z`, then calls
    `KeyGenInternal`. The executable specification exposes those samples as
    arguments, matching the KATs and the implementation's explicit-randomness
    verification model. -/
abbrev KeyGen := KeyGenInternal

/-! ## Encrypt helper

The following `Encrypt` function factors the common encryption core shared by
Encapsulate (§7.2) and Decapsulate (§7.3). It has no counterpart in the standard,
and is currently unused: the top-level functions below inline the encryption steps
as in the standard. -/

/-- Shared encryption core: given `seedSE`, `seedA`, `b`, and plaintext `u`,
    compute `(c1, c2)` using fresh ephemeral matrices `S'`, `E'`, `E''`. -/
def Encrypt (p : Params)
    (seedSE : 𝔹 (lenSE p / 8)) (seedA : 𝔹 16)
    (b : 𝔹 (bLen p)) (u : 𝔹 (ssLen p)) :
    𝔹 (c1Len p) × 𝔹 (c2Len p) :=
  let r := SHAKE p (#v[(0x96 : Byte)] ‖ seedSE) (16 * (2 * n p * nbar + nbar * nbar))
  let S' := SampleMatrix p (slice r 0 (2 * nbar * n p))
  let E' := SampleMatrix p (slice r (2 * nbar * n p) (2 * nbar * n p))
  let A := Gen p seedA
  let B' := S' * A + E'
  let c1 := Pack p B'
  let E'' := SampleMatrix p (slice r (2 * 2 * nbar * n p) (2 * nbar * nbar))
  let B := Unpack p b
  let V := S' * B + E''
  let C := V + Encode p ((bytesToBits u).cast (by grind))
  let c2 := Pack p C
  (c1, c2)

/-! ## §7.2 Encapsulation -/

/-- `Encapsulate` (§7.2): encapsulate a shared secret under a public key.

    Inputs: public key `pk = seedA ‖ b`, randomness `u` (lensec bits), `salt` (lensalt bits).
    Outputs: ciphertext `ct = c1 ‖ c2 ‖ salt`, shared secret `ss`. -/
def Encapsulate (p : Params)
    (pk : 𝔹 (pkLen p))
    (u : 𝔹 (ssLen p))
    (salt : 𝔹 (lensalt p / 8)) :
    𝔹 (ctLen p) × 𝔹 (ssLen p) :=
  let seedA := slice pk 0 16
  let b := slice pk 16 (bLen p)
  let pkh := SHAKE p pk (lensec p)
  let shaken := SHAKE p (pkh ‖ u ‖ salt) (lenSE p + lensec p)
  let seedSE := slice shaken 0 (lenSE p / 8)
  let k := slice shaken (lenSE p / 8) (ssLen p)
  let r := SHAKE p (#v[(0x96 : Byte)] ‖ seedSE) (16 * (2 * n p * nbar + nbar * nbar))
  let S' := SampleMatrix p (slice r 0 (2 * nbar * n p))
  let E' := SampleMatrix p (slice r (2 * nbar * n p) (2 * nbar * n p))
  let A := Gen p seedA
  let B' := S' * A + E'
  let c1 := Pack p B'
  let E'' := SampleMatrix p (slice r (2 * 2 * nbar * n p) (2 * nbar * nbar))
  let B := Unpack p b
  let V := S' * B + E''
  let C := V + Encode p ((bytesToBits u).cast (by grind))
  let c2 := Pack p C
  let ct := c1 ‖ c2 ‖ salt
  let ss := SHAKE p (c1 ‖ c2 ‖ salt ‖ k) (lensec p)
  (ct, ss)

/-! ## §7.3 Decapsulation -/

/-- `Decapsulate` (§7.3): decapsulate a ciphertext using the secret key.

    Inputs: ciphertext `ct = c1 ‖ c2 ‖ salt`,
            secret key `sk = s ‖ seedA ‖ b ‖ S^T ‖ pkh`.
    Output: shared secret `ss`. -/
def Decapsulate (p : Params)
    (ct : 𝔹 (ctLen p))
    (sk : 𝔹 (skLen p)) :
    𝔹 (ssLen p) :=
  -- Parse sk = s ‖ seedA ‖ b ‖ S^T ‖ pkh
  let s := slice sk 0 (ssLen p)
  let seedA := slice sk (ssLen p) 16
  let b := slice sk (ssLen p + 16) (bLen p)
  let ST := decodeSignedMatrix p (slice sk (ssLen p + pkLen p) (stLen p))
  let S := STᵀ
  let pkh := slice sk (ssLen p + pkLen p + stLen p) (ssLen p)
  let c1 := slice ct 0 (c1Len p)
  let c2 := slice ct (c1Len p) (c2Len p)
  let salt := slice ct (c1Len p + c2Len p) (lensalt p / 8)
  let B' := Unpack p c1
  let C := Unpack p c2
  let M := C - B' * S
  let u' : 𝔹 (ssLen p) := bitsToBytes ((Decode p M).cast (by grind))
  let hash_out := SHAKE p (pkh ‖ u' ‖ salt) (lenSE p + lensec p)
  let seedSE' := slice hash_out 0 (lenSE p / 8)
  let k' := slice hash_out (lenSE p / 8) (ssLen p)
  let r := SHAKE p (#v[(0x96 : Byte)] ‖ seedSE') (16 * (2 * n p * nbar + nbar * nbar))
  let S' := SampleMatrix p (slice r 0 (2 * nbar * n p))
  let E' := SampleMatrix p (slice r (2 * nbar * n p) (2 * nbar * n p))
  let A := Gen p seedA
  let B'' := S' * A + E'
  let E'' := SampleMatrix p (slice r (2 * 2 * nbar * n p) (2 * nbar * nbar))
  let B := Unpack p b
  let V := S' * B + E''
  let C' := V + Encode p ((bytesToBits u').cast (by grind))
  let kHat := if B' == B'' && C == C' then k' else s
  let ss := SHAKE p (c1 ‖ c2 ‖ salt ‖ kHat) (lensec p)
  ss

/-! ## §9 Parameter Sets (convenience definitions) -/

def FrodoKEM640_AES : Params := ⟨.SL640, .Standard, .AES⟩
def FrodoKEM640_SHAKE : Params := ⟨.SL640, .Standard, .SHAKE⟩
def FrodoKEM976_AES : Params := ⟨.SL976, .Standard, .AES⟩
def FrodoKEM976_SHAKE : Params := ⟨.SL976, .Standard, .SHAKE⟩
def FrodoKEM1344_AES : Params := ⟨.SL1344, .Standard, .AES⟩
def FrodoKEM1344_SHAKE : Params := ⟨.SL1344, .Standard, .SHAKE⟩
def eFrodoKEM640_AES : Params := ⟨.SL640, .Ephemeral, .AES⟩
def eFrodoKEM640_SHAKE : Params := ⟨.SL640, .Ephemeral, .SHAKE⟩
def eFrodoKEM976_AES : Params := ⟨.SL976, .Ephemeral, .AES⟩
def eFrodoKEM976_SHAKE : Params := ⟨.SL976, .Ephemeral, .SHAKE⟩
def eFrodoKEM1344_AES : Params := ⟨.SL1344, .Ephemeral, .AES⟩
def eFrodoKEM1344_SHAKE : Params := ⟨.SL1344, .Ephemeral, .SHAKE⟩

end Spec.FrodoKEM
