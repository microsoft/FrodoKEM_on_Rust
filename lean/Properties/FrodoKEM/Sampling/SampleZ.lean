/-
  Sampling/SampleZ.lean — per-coefficient inverse-CDF noise sampler.

  Rust source: `src/frodokem/mod.rs::sample_z` (L189).
  Spec: `Spec.FrodoKEM.Sample` (Spec.lean L384).

  ## Algorithm

  Given a uniformly random 16-bit word `r`:
  * `sign = r & 1` (LSB);
  * `prnd = r >> 1` (top 15 bits);
  * Loop over the first `d` entries of `P::CDF_TABLE` (skipping the
    saturating final entry); count how many table entries are `< prnd`
    via `(cdf - prnd) >> 15`.
  * Apply sign in constant time: `((-sign) ^ sample) + sign`.

  The Rust loop runs `P::CDF_TABLE.len() - 1` iterations.  Per
  `Spec.Params`, this equals `d sl` (the spec's CDF cardinality).

  ## Bridge to Spec.Sample

  `Spec.Sample` takes the 16-bit word as two bytes (`r : 𝔹 2`) and
  computes `v = r[0] + 256*r[1]`, `t = v / 2`.  Note:
  * `v` is the little-endian 16-bit decoding of `r`;
  * `t = v / 2` is exactly `prnd` (the high 15 bits of the original
    `u16` word, interpreted bit-wise — `v` is the original word as
    a `u16`, so `v / 2 = word >> 1`);
  * `v % 2` is the LSB sign bit;
  * The spec loop body `e := e + 1` if `t > T_X[i]` exactly mirrors
    the Rust `sample.wrapping_add((cdf - prnd) >> 15)` count, since
    `(cdf - prnd) >> 15 = 1 ↔ prnd > cdf` (per Rust comment L196–
    197 — note: spec checks `t > T_X[i]`, i.e. `prnd > cdf`, so the
    inequality direction matches).
  * Sign application `e := -e` if `v%2=1` matches Rust's XOR-and-add
    trick: `(-sign) ^ s + sign` in `u16` = `(-s) mod 2^16` if `sign=1`
    else `s`.  Converted to `ZMod q` with `q = 2^D sl ≤ 2^16` this is
    `-e` resp `e`.

  ## Bridges to land

  * `cdf_sub_prnd_shift_eq` (TBD in `Basic/Bytes.lean`): for `u16`
    `a b`, `((b - a) >>> 15) = if a < b then 1 else 0`.
  * `sign_xor_neg_eq_zmod_neg` (TBD): `((-sign) ^^^ s + sign).toZq =
    if sign = 0 then s.toZq else (- s.toZq) : ZMod (q sl)`.
  * `cdf_table_eq_T_X` (TBD in `Basic/Params.lean`): for each
    parameter set, `P::CDF_TABLE.toList.take (d sl) = T_X sl`.

  ## FC

  `sample_z word = (Spec.Sample sl word_as_2_bytes).val` (cast back
  to `U16`), where `word_as_2_bytes` is the little-endian byte
  decomposition of `word.val`.

  Note: the spec returns `ZMod (q sl)`, which has `val : ℕ` in
  `[0, q sl)`.  Since `q sl ≤ 2^16`, the cast back to `U16` is loss-
  less.
-/
import Properties.FrodoKEM.Basic
import Properties.Iterators

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/-- **Two-byte little-endian decomposition** of a `U16` word into a
spec-side `𝔹 2`.  Used to feed `Spec.Sample`. -/
noncomputable def u16ToLE2 (word : Std.U16) : 𝔹 2 :=
  ⟨#[(word.val % 256).toUInt8.toBitVec, (word.val / 256).toUInt8.toBitVec], by simp⟩

/-! ## Computable mirror of `Spec.FrodoKEM.Sample`

`sampleRuntime sl word_val` is the natural number a *correct* runtime
implementation returns for input word `word_val : Fin 2^16`.  It is
the spec-equivalent of `frodokem.sample_z` viewed as a pure function.

Two exhaustive `native_decide`-based bridges connect it to the spec:
* `sample_eq_runtime` : `Spec.Sample sl (u16ToLE2 word) = u16ToZq sl (runtime val)`
  for every parameter set and every `word`.
* `cdfCount_eq_runtime_count` : the loop accumulator equals the count
  used inside `sampleRuntime`. -/

/-- Number of CDF table entries `< prnd`.  Computable mirror of
`cdfCount` instantiated at `(T_X sl).toArray.take (d sl)`. -/
def sampleCountSpec (sl : SecurityLevel) (prnd : ℕ) : ℕ :=
  ((List.range (d sl)).filter (fun i =>
    decide ((T_X sl).toArray[i]?.getD 0 < prnd))).length

/-- Computable runtime mirror for `frodokem.sample_z`.  Maps a 16-bit
input `word` to the U16 result the implementation produces, viewed as
`ℕ < 2^16`.

* Even `word`: sign = 0, output = `sampleCountSpec sl (word/2)`.
* Odd  `word`: sign = 1, output = `(2^16 - count) mod 2^16` (two's
  complement negation in U16). -/
def sampleRuntime (sl : SecurityLevel) (word : ℕ) : ℕ :=
  let count := sampleCountSpec sl (word / 2)
  if word % 2 = 0 then count else (2 ^ 16 - count) % 2 ^ 16

/-- **Exhaustive bridge auxiliary** — per security level, every 16-bit
input word satisfies the spec ≡ runtime equality.  Proved by
`native_decide`. -/
private theorem sample_eq_runtime_aux_SL640 :
    (List.range (2 ^ 16)).all (fun w =>
      (Spec.FrodoKEM.Sample .SL640
          ⟨#[BitVec.ofNat 8 (w % 256), BitVec.ofNat 8 (w / 256)], by simp⟩).val ==
        sampleRuntime .SL640 w % Spec.FrodoKEM.q .SL640) = true := by
  native_decide

private theorem sample_eq_runtime_aux_SL976 :
    (List.range (2 ^ 16)).all (fun w =>
      (Spec.FrodoKEM.Sample .SL976
          ⟨#[BitVec.ofNat 8 (w % 256), BitVec.ofNat 8 (w / 256)], by simp⟩).val ==
        sampleRuntime .SL976 w % Spec.FrodoKEM.q .SL976) = true := by
  native_decide

private theorem sample_eq_runtime_aux_SL1344 :
    (List.range (2 ^ 16)).all (fun w =>
      (Spec.FrodoKEM.Sample .SL1344
          ⟨#[BitVec.ofNat 8 (w % 256), BitVec.ofNat 8 (w / 256)], by simp⟩).val ==
        sampleRuntime .SL1344 w % Spec.FrodoKEM.q .SL1344) = true := by
  native_decide

/-- **Spec ≡ runtime bridge** for any 16-bit word, viewing `Spec.Sample`'s
output as a `ZMod (q sl)` and comparing to the runtime nat value.

Specialises `sample_eq_runtime_aux_*` to a single word.  This is the
key bridge consumed by `sample_z.spec`. -/
theorem sample_eq_runtime_val (sl : SecurityLevel) (word : Std.U16) :
    (Spec.FrodoKEM.Sample sl (u16ToLE2 word)).val =
      sampleRuntime sl word.val % Spec.FrodoKEM.q sl := by
  have h_word : word.val < 2 ^ 16 := word.hBounds
  have h_le2 :
      u16ToLE2 word =
      ⟨#[BitVec.ofNat 8 (word.val % 256), BitVec.ofNat 8 (word.val / 256)], by simp⟩ := by
    simp only [u16ToLE2]; congr 1
  rw [h_le2]
  -- Extract the per-sl exhaustive result; specialise.
  have h_mem : word.val ∈ List.range (2 ^ 16) := List.mem_range.mpr h_word
  cases sl
  · have h := List.all_eq_true.mp sample_eq_runtime_aux_SL640 word.val h_mem
    exact beq_iff_eq.mp (by simpa using h)
  · have h := List.all_eq_true.mp sample_eq_runtime_aux_SL976 word.val h_mem
    exact beq_iff_eq.mp (by simpa using h)
  · have h := List.all_eq_true.mp sample_eq_runtime_aux_SL1344 word.val h_mem
    exact beq_iff_eq.mp (by simpa using h)

/-! ## Inverse-CDF accumulator helpers

The CDF-table loop body uses the constant-time trick
`(cdf -ʷ prnd) >>> 15 = if cdf < prnd then 1 else 0` (both operands
`< 2^15`).  We mirror this in spec form as `cdfBit`, and lift it to
a partial count `cdfCount` over the first `i` table entries. -/

/-- Indicator: `1` if `cdf < prnd`, else `0`.  Spec-level mirror of
the `(cdf -ʷ prnd) >>> 15` constant-time idiom. -/
def cdfBit (prnd cdf : Std.U16) : Nat :=
  if cdf.val < prnd.val then 1 else 0

lemma cdfBit_eq_shift {cdf prnd : Std.U16}
    (h1 : cdf.val < 2 ^ 15) (h2 : prnd.val < 2 ^ 15) :
    (core.num.U16.wrapping_sub cdf prnd).val >>> 15 = cdfBit prnd cdf := by
  unfold cdfBit; split <;> bv_tac 16

lemma cdfBit_le_one (prnd cdf : Std.U16) : cdfBit prnd cdf ≤ 1 := by
  unfold cdfBit; split <;> omega

/-- Partial CDF count: how many of the first `i` entries of `s` are
`< prnd`.  Clips to `s.length` for `i > s.length`. -/
def cdfCount (prnd : Std.U16) (s : Slice Std.U16) (i : Nat) : Nat :=
  ((s.val.take i).map (cdfBit prnd)).sum

@[simp] lemma cdfCount_zero (prnd : Std.U16) (s : Slice Std.U16) :
    cdfCount prnd s 0 = 0 := by simp [cdfCount]

lemma cdfCount_succ (prnd : Std.U16) (s : Slice Std.U16) (i : Nat)
    (h : i < s.length) :
    cdfCount prnd s (i + 1) = cdfCount prnd s i + cdfBit prnd s[i] := by
  simp only [cdfCount, List.take_add_one, List.getElem?_eq_getElem h,
    Option.toList_some, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, List.sum_nil, Nat.add_zero, List.map_nil]
  rfl

lemma cdfCount_le (prnd : Std.U16) (s : Slice Std.U16) (i : Nat)
    (h : i ≤ s.length) : cdfCount prnd s i ≤ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [cdfCount_succ prnd s k (by omega)]
    have hk := ih (by omega)
    have := cdfBit_le_one prnd s[k]
    omega

/-- **FC spec for `sample_z_loop`**: the accumulator advances by
`cdfCount prnd iter.slice` over the iterated suffix.  Preconditions
record the CDF-table bounds (`< 2^15`) needed to apply the constant-
time `>>> 15` lemma. -/
@[step]
theorem sample_z_loop.spec
    (iter : core.slice.iter.Iter Std.U16) (prnd sample : Std.U16)
    (hprnd : prnd.val < 2 ^ 15)
    (hcdf : ∀ i (h : i < iter.slice.length), (iter.slice[i]).val < 2 ^ 15)
    (hlen : iter.slice.length < 2 ^ 15)
    (h_i_le : iter.i ≤ iter.slice.length)
    (h_sample_eq : sample.val = cdfCount prnd iter.slice iter.i) :
    frodokem.sample_z_loop iter prnd sample
      ⦃ out => out.val = cdfCount prnd iter.slice iter.slice.length ⦄ := by
  rw [frodokem.sample_z_loop.eq_def]
  by_cases h : iter.i < iter.slice.len
  · step with core.slice.iter.IteratorSliceIter.next.spec
      as ⟨o, iter1, hsome, hsl1, hi1⟩
    have hi_lt : iter.i < iter.slice.length := by
      have := Slice.len_val iter.slice; omega
    have hcdf_lt : (iter.slice[iter.i]).val < 2 ^ 15 := hcdf _ hi_lt
    simp only [hsome]
    step as ⟨i, hi_post⟩
    step as ⟨i1, hi1_post⟩
    step as ⟨sample1, hsample1_post⟩
    have hi1_val : i1.val = cdfBit prnd iter.slice[iter.i] := by
      rw [hi1_post, hi_post]; exact cdfBit_eq_shift hcdf_lt hprnd
    have hcount_le : cdfCount prnd iter.slice iter.i ≤ iter.i :=
      cdfCount_le prnd iter.slice iter.i (by omega)
    have hbit_le := cdfBit_le_one prnd iter.slice[iter.i]
    have hno_ovf : sample.val + i1.val < Std.U16.size := by
      rw [hi1_val, h_sample_eq]; scalar_tac
    have hsample1_val : sample1.val = sample.val + i1.val := by
      rw [hsample1_post, core.num.U16.wrapping_add_val_eq]
      simpa [Std.U16.size, Std.U16.numBits] using Nat.mod_eq_of_lt hno_ovf
    have h_rec : frodokem.sample_z_loop iter1 prnd sample1
        ⦃ out => out.val = cdfCount prnd iter1.slice iter1.slice.length ⦄ := by
      apply sample_z_loop.spec iter1 prnd sample1 hprnd
        (by intro j hj; simp only [hsl1] at hj ⊢; exact hcdf j hj)
        (by rw [hsl1]; exact hlen)
        (by rw [hsl1, hi1]; omega)
        (by rw [hsl1, hi1, hsample1_val, hi1_val, h_sample_eq,
                cdfCount_succ prnd iter.slice iter.i hi_lt])
    rw [hsl1] at h_rec
    exact h_rec
  · push Not at h
    have hi_ge : iter.i ≥ iter.slice.len := by omega
    have hi_eq : iter.i = iter.slice.length := by
      have := Slice.len_val iter.slice; omega
    step with core.slice.iter.IteratorSliceIter.next_spec_none iter hi_ge
      as ⟨_o', _iter1, hnone, _hp_eq⟩
    simp only [hnone]
    show sample.val = cdfCount prnd iter.slice iter.slice.length
    rw [← hi_eq]; exact h_sample_eq
  termination_by iter.slice.len.val - iter.i
  decreasing_by agrind

/-! ## Bridges for `sample_z.spec`

Three pieces:
* `u16ToZq_eq_sample_of_runtime` — final cast: if `r.val = sampleRuntime sl
  word.val`, then `u16ToZq sl r = Spec.Sample sl (u16ToLE2 word)`.
* `sign_xor_neg_val` — Nat-level sign-XOR algebra
  (`(-sign) ^^^ s +ʷ sign` is `s` if `sign = 0`, `(2^16 - s) % 2^16` if
  `sign = 1`).
* `cdfCount_eq_sampleCountSpec_SL{640,976,1344}` — exhaustive `native_decide`
  bridge per security level, connecting the loop accumulator to the spec
  count. -/

/-- Final cast bridge: a U16 whose value equals the runtime mirror maps to
the spec sample under `u16ToZq`. -/
private theorem u16ToZq_eq_sample_of_runtime
    (sl : SecurityLevel) (r : Std.U16) (word : Std.U16)
    (hr : r.val = sampleRuntime sl word.val) :
    u16ToZq sl r = Spec.FrodoKEM.Sample sl (u16ToLE2 word) := by
  unfold u16ToZq
  have hdvd : (Spec.FrodoKEM.q sl : ℕ) ∣ UInt16.size := by cases sl <;> decide
  have hne : NeZero (Spec.FrodoKEM.q sl) := by
    constructor; cases sl <;> decide
  have hcast :
      (ZMod.cast ((r.val : ℕ) : ZMod UInt16.size) : ZMod (Spec.FrodoKEM.q sl)) =
        ((r.val : ℕ) : ZMod (Spec.FrodoKEM.q sl)) :=
    ZMod.cast_natCast hdvd _
  rw [hcast, hr,
      ← ZMod.natCast_zmod_val (Spec.FrodoKEM.Sample sl (u16ToLE2 word)),
      sample_eq_runtime_val sl word, ZMod.natCast_mod]

/-- Sign-XOR algebra at Nat level: `((-sign) ^^^ s) +ʷ sign` is `s` if
`sign = 0` and `(2^16 - s) mod 2^16` if `sign = 1`.  Mirrors the constant-
time negation idiom in `sample_z`. -/
private theorem sign_xor_neg_val (s sign : Std.U16) (h : sign = 0#u16 ∨ sign = 1#u16) :
    (core.num.U16.wrapping_add (core.num.U16.wrapping_sub 0#u16 sign ^^^ s) sign).val =
      if sign.val = 1 then (2 ^ 16 - s.val) % 2 ^ 16 else s.val := by
  rcases h with rfl | rfl
  · -- sign = 0
    show (core.num.U16.wrapping_add
            (core.num.U16.wrapping_sub 0#u16 0#u16 ^^^ s) 0#u16).val = _
    simp
  · -- sign = 1
    have hbv :
        (core.num.U16.wrapping_add (core.num.U16.wrapping_sub 0#u16 1#u16 ^^^ s) 1#u16).bv =
          -s.bv := by bv_tac 16
    have hval :
        (core.num.U16.wrapping_add (core.num.U16.wrapping_sub 0#u16 1#u16 ^^^ s) 1#u16).val =
          (2 ^ 16 - s.val) % 2 ^ 16 := by
      show (core.num.U16.wrapping_add
              (core.num.U16.wrapping_sub 0#u16 1#u16 ^^^ s) 1#u16).bv.toNat = _
      rw [hbv, BitVec.toNat_neg]; rfl
    simp only [show ((1#u16 : Std.U16).val = 1) from rfl, if_true]
    exact hval

/-- **Exhaustive bridge** SL640: for every 15-bit `prnd`, the loop
accumulator on the first 12 entries of the SL640 CDF table equals
`sampleCountSpec`. -/
private theorem cdfCount_eq_sampleCountSpec_aux_SL640 :
    (List.range (2 ^ 15)).all (fun p =>
      cdfCount ⟨BitVec.ofNat 16 p⟩
        ⟨(frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE).val.take 12, by
          unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE
          simp; scalar_tac⟩
        12 == sampleCountSpec .SL640 p) = true := by native_decide

private theorem cdfCount_eq_sampleCountSpec_aux_SL976 :
    (List.range (2 ^ 15)).all (fun p =>
      cdfCount ⟨BitVec.ofNat 16 p⟩
        ⟨(frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE).val.take 10, by
          unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE
          simp; scalar_tac⟩
        10 == sampleCountSpec .SL976 p) = true := by native_decide

private theorem cdfCount_eq_sampleCountSpec_aux_SL1344 :
    (List.range (2 ^ 15)).all (fun p =>
      cdfCount ⟨BitVec.ofNat 16 p⟩
        ⟨(frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE).val.take 6, by
          unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE
          simp; scalar_tac⟩
        6 == sampleCountSpec .SL1344 p) = true := by native_decide

/-! ### Per-sl helper bridges for `sample_z.spec` -/

/-- `cdfCount` only depends on the slice's underlying list. -/
private theorem cdfCount_val_congr (prnd : Std.U16) {s1 s2 : Slice Std.U16}
    (h : s1.val = s2.val) (i : Nat) : cdfCount prnd s1 i = cdfCount prnd s2 i := by
  simp [cdfCount, h]

/-- Recast a `U16` as a `BitVec.ofNat 16` of its `val` (helper for the
exhaustive bridges, which range over `prnd.val : ℕ`). -/
private theorem U16.eq_ofNat_val (x : Std.U16) : x = ⟨BitVec.ofNat 16 x.val⟩ := by
  apply Std.U16.bv_eq_imp_eq
  show x.bv = BitVec.ofNat 16 x.bv.toNat
  simp

private theorem cdfCount_eq_sampleCountSpec_SL640
    (prnd : Std.U16) (hp : prnd.val < 2 ^ 15) (s1 : Slice Std.U16)
    (hs1 : s1.val =
      List.take 12 frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.val) :
    cdfCount prnd s1 12 = sampleCountSpec .SL640 prnd.val := by
  have hmem : prnd.val ∈ List.range (2 ^ 15) := List.mem_range.mpr hp
  have hbeq := beq_iff_eq.mp
    (List.all_eq_true.mp cdfCount_eq_sampleCountSpec_aux_SL640 prnd.val hmem)
  have hlen : (List.take 12
      frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.val).length ≤ Std.Usize.max := by
    unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE
    simp; scalar_tac
  conv_lhs => rw [U16.eq_ofNat_val prnd]
  rw [cdfCount_val_congr (⟨BitVec.ofNat 16 prnd.val⟩ : Std.U16) (s2 := ⟨_, hlen⟩) hs1]
  exact hbeq

private theorem cdfCount_eq_sampleCountSpec_SL976
    (prnd : Std.U16) (hp : prnd.val < 2 ^ 15) (s1 : Slice Std.U16)
    (hs1 : s1.val =
      List.take 10 frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.val) :
    cdfCount prnd s1 10 = sampleCountSpec .SL976 prnd.val := by
  have hmem : prnd.val ∈ List.range (2 ^ 15) := List.mem_range.mpr hp
  have hbeq := beq_iff_eq.mp
    (List.all_eq_true.mp cdfCount_eq_sampleCountSpec_aux_SL976 prnd.val hmem)
  have hlen : (List.take 10
      frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.val).length ≤ Std.Usize.max := by
    unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE
    simp; scalar_tac
  conv_lhs => rw [U16.eq_ofNat_val prnd]
  rw [cdfCount_val_congr (⟨BitVec.ofNat 16 prnd.val⟩ : Std.U16) (s2 := ⟨_, hlen⟩) hs1]
  exact hbeq

private theorem cdfCount_eq_sampleCountSpec_SL1344
    (prnd : Std.U16) (hp : prnd.val < 2 ^ 15) (s1 : Slice Std.U16)
    (hs1 : s1.val =
      List.take 6 frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.val) :
    cdfCount prnd s1 6 = sampleCountSpec .SL1344 prnd.val := by
  have hmem : prnd.val ∈ List.range (2 ^ 15) := List.mem_range.mpr hp
  have hbeq := beq_iff_eq.mp
    (List.all_eq_true.mp cdfCount_eq_sampleCountSpec_aux_SL1344 prnd.val hmem)
  have hlen : (List.take 6
      frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.val).length ≤ Std.Usize.max := by
    unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE
    simp; scalar_tac
  conv_lhs => rw [U16.eq_ofNat_val prnd]
  rw [cdfCount_val_congr (⟨BitVec.ofNat 16 prnd.val⟩ : Std.U16) (s2 := ⟨_, hlen⟩) hs1]
  exact hbeq

/-! ### Per-sl element bound on the truncated CDF table

Auxiliary `(List.range d).all ...` form discharged by `decide`, plus a
specialised "every kept entry is `< 2^15`" consumer. -/

private theorem cdf_take_bound_aux_SL640 :
    (List.range 12).all (fun i =>
      decide (((List.take 12 frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.val
        )[i]?.getD (0#u16)).val < 2 ^ 15)) = true := by
  unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE; decide

private theorem cdf_take_bound_aux_SL976 :
    (List.range 10).all (fun i =>
      decide (((List.take 10 frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.val
        )[i]?.getD (0#u16)).val < 2 ^ 15)) = true := by
  unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE; decide

private theorem cdf_take_bound_aux_SL1344 :
    (List.range 6).all (fun i =>
      decide (((List.take 6 frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.val
        )[i]?.getD (0#u16)).val < 2 ^ 15)) = true := by
  unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE; decide

/-- `sampleCountSpec sl prnd ≤ d sl` — a count over `List.range (d sl)`
cannot exceed `d sl`. Used to derive the canonical range of `sampleRuntime`. -/
theorem sampleCountSpec_le_d (sl : SecurityLevel) (prnd : ℕ) :
    sampleCountSpec sl prnd ≤ d sl := by
  unfold sampleCountSpec
  have h := List.length_filter_le
    (fun i => decide ((T_X sl).toArray[i]?.getD 0 < prnd)) (List.range (d sl))
  simpa [List.length_range] using h

/-- The runtime mirror `sampleRuntime` always produces a U16 in the
canonical sample range `[0, d sl] ∪ [2^16 - d sl, 2^16)`. This is the
range guarantee consumed downstream by `encodeSignedMatrix_eq_*`. -/
theorem sampleRuntime_canonical_range (sl : SecurityLevel) (word : ℕ) :
    sampleRuntime sl word ≤ d sl ∨ 2 ^ 16 - d sl ≤ sampleRuntime sl word := by
  unfold sampleRuntime
  have hb : sampleCountSpec sl (word / 2) ≤ d sl :=
    sampleCountSpec_le_d sl (word / 2)
  have hd_le : d sl ≤ 2 ^ 16 := by cases sl <;> decide
  by_cases hp : word % 2 = 0
  · simp [hp]; exact Or.inl hb
  · simp [hp]
    by_cases h0 : sampleCountSpec sl (word / 2) = 0
    · left; simp [h0]
    · right
      have hlt : 2 ^ 16 - sampleCountSpec sl (word / 2) < 2 ^ 16 := by omega
      have : (2 ^ 16 - sampleCountSpec sl (word / 2)) % 2 ^ 16 =
              2 ^ 16 - sampleCountSpec sl (word / 2) := Nat.mod_eq_of_lt hlt
      omega

/-- **Spec for `sample_z`** — full FC.

Postcondition: `u16ToZq sl result = Spec.Sample sl (u16ToLE2 word)` AND
`result.val = sampleRuntime sl word.val`.  The second conjunct exposes
the closed-form runtime value, from which downstream consumers derive
the canonical sample range. -/
@[step]
theorem sample_z.spec
    {Self : Type} (Inst : frodokem.Params Self) (sl : SecurityLevel)
    (word : Std.U16)
    (p : Spec.FrodoKEM.Params) (h_p_sl : p.sl = sl)
    (h_inst : ParamsRefines Inst p) :
    frodokem.sample_z Inst word
      ⦃ r => u16ToZq sl r = Spec.FrodoKEM.Sample sl (u16ToLE2 word) ∧
             r.val = sampleRuntime sl word.val ⦄ := by
  unfold frodokem.sample_z
  cases h_inst
  · -- r640
    have h_p_sl' : SecurityLevel.SL640 = sl := h_p_sl
    subst h_p_sl'
    have hcdf_len_val :
        frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.len.val = 13 := by
      rw [Std.Slice.len_val]
      unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE; decide
    step as ⟨sign, hsign, hsign_bv⟩
    step as ⟨prnd, _, hprnd_bv⟩
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1_val, hs1_len⟩
    step as ⟨iter, hiter_slice, hiter_i⟩
    have hi1_val : i1.val = 12 := by rw [hi1, hcdf_len_val]
    have hs1_length : s1.length = 12 := by rw [hs1_len, hi1_val]
    have hs1_take : s1.val =
        List.take 12 frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.val := by
      rw [hs1_val, hi1_val]; simp [List.slice]
    have hprnd_lt : prnd.val < 2 ^ 15 := by bv_tac 16
    have hword_div : prnd.val = word.val / 2 := by
      have hbv : prnd.bv = word.bv >>> 1 := hprnd_bv
      have hh : prnd.bv.toNat = (word.bv >>> 1).toNat := by rw [hbv]
      rw [show prnd.val = prnd.bv.toNat from rfl, hh,
          BitVec.toNat_ushiftRight]; rfl
    step as ⟨sample, hsample⟩
    · -- precondition: ∀ i, iter.slice[i].val < 2^15
      intro i hi
      have hi_lt : i < 12 := by
        rw [hiter_slice, hs1_length] at hi; exact hi
      have heq : iter.slice.val =
          List.take 12 frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.val := by
        rw [hiter_slice, hs1_take]
      have hi_lt_take : i < (List.take 12
          frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.val).length := by
        rw [List.length_take]
        have : frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE.val.length = 13 := by
          unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.CDF_TABLE; decide
        omega
      have hkey := List.all_eq_true.mp cdf_take_bound_aux_SL640 i (List.mem_range.mpr hi_lt)
      rw [decide_eq_true_eq, List.getElem?_eq_getElem hi_lt_take] at hkey
      simp only [Option.getD_some] at hkey
      have hi_iter : i < iter.slice.val.length := by rw [heq]; exact hi_lt_take
      rw [Slice.getElem_Nat_eq iter.slice i hi_iter]
      simp only [heq]; exact hkey
    · -- precondition: h_sample_eq
      rw [hiter_i]; rfl
    /- bridge: sample.val = sampleCountSpec .SL640 (word.val / 2) -/
    have hsample_val : sample.val = sampleCountSpec .SL640 (word.val / 2) := by
      rw [hsample, hiter_slice, hs1_length, ← hword_div]
      exact cdfCount_eq_sampleCountSpec_SL640 prnd hprnd_lt s1 hs1_take
    have hsign_mod : sign.val = word.val % 2 := by
      have hh : sign.bv = word.bv &&& 1#u16.bv := hsign_bv
      bv_tac 16
    have hsign_01 : sign = 0#u16 ∨ sign = 1#u16 := by
      have hh : sign.bv = word.bv &&& 1#u16.bv := hsign_bv
      have hbv : sign.bv = 0#16 ∨ sign.bv = 1#16 := by bv_tac 16
      rcases hbv with h | h
      · left; exact Std.U16.bv_eq_imp_eq _ _ h
      · right; exact Std.U16.bv_eq_imp_eq _ _ h
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi2_eq : i2 = core.num.U16.wrapping_sub 0#u16 sign := hi2
    have hi3_eq : i3 = i2 ^^^ sample := by
      apply Std.U16.bv_eq_imp_eq
      apply BitVec.eq_of_toNat_eq
      exact hi3
    have hresult_val :
        (core.num.U16.wrapping_add i3 sign).val = sampleRuntime .SL640 word.val := by
      rw [hi3_eq, hi2_eq, sign_xor_neg_val sample sign hsign_01]
      unfold sampleRuntime
      by_cases hmod : word.val % 2 = 0
      · have hsign_v : sign.val = 0 := by rw [hsign_mod]; exact hmod
        have hsign_ne1 : ¬ sign.val = 1 := by rw [hsign_v]; decide
        simp only [if_pos hmod, if_neg hsign_ne1, hsample_val]
      · have hmod1 : word.val % 2 = 1 := by omega
        have hsign_v : sign.val = 1 := by rw [hsign_mod]; exact hmod1
        simp only [if_neg hmod, if_pos hsign_v, hsample_val]
    exact ⟨u16ToZq_eq_sample_of_runtime .SL640 _ word hresult_val, hresult_val⟩
  · -- r976
    have h_p_sl' : SecurityLevel.SL976 = sl := h_p_sl
    subst h_p_sl'
    have hcdf_len_val :
        frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.len.val = 11 := by
      rw [Std.Slice.len_val]
      unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE; decide
    step as ⟨sign, hsign, hsign_bv⟩
    step as ⟨prnd, _, hprnd_bv⟩
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1_val, hs1_len⟩
    step as ⟨iter, hiter_slice, hiter_i⟩
    have hi1_val : i1.val = 10 := by rw [hi1, hcdf_len_val]
    have hs1_length : s1.length = 10 := by rw [hs1_len, hi1_val]
    have hs1_take : s1.val =
        List.take 10 frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.val := by
      rw [hs1_val, hi1_val]; simp [List.slice]
    have hprnd_lt : prnd.val < 2 ^ 15 := by bv_tac 16
    have hword_div : prnd.val = word.val / 2 := by
      have hbv : prnd.bv = word.bv >>> 1 := hprnd_bv
      have hh : prnd.bv.toNat = (word.bv >>> 1).toNat := by rw [hbv]
      rw [show prnd.val = prnd.bv.toNat from rfl, hh,
          BitVec.toNat_ushiftRight]; rfl
    step as ⟨sample, hsample⟩
    · intro i hi
      have hi_lt : i < 10 := by
        rw [hiter_slice, hs1_length] at hi; exact hi
      have heq : iter.slice.val =
          List.take 10 frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.val := by
        rw [hiter_slice, hs1_take]
      have hi_lt_take : i < (List.take 10
          frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.val).length := by
        rw [List.length_take]
        have : frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE.val.length = 11 := by
          unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.CDF_TABLE; decide
        omega
      have hkey := List.all_eq_true.mp cdf_take_bound_aux_SL976 i (List.mem_range.mpr hi_lt)
      rw [decide_eq_true_eq, List.getElem?_eq_getElem hi_lt_take] at hkey
      simp only [Option.getD_some] at hkey
      have hi_iter : i < iter.slice.val.length := by rw [heq]; exact hi_lt_take
      rw [Slice.getElem_Nat_eq iter.slice i hi_iter]
      simp only [heq]; exact hkey
    · rw [hiter_i]; rfl
    have hsample_val : sample.val = sampleCountSpec .SL976 (word.val / 2) := by
      rw [hsample, hiter_slice, hs1_length, ← hword_div]
      exact cdfCount_eq_sampleCountSpec_SL976 prnd hprnd_lt s1 hs1_take
    have hsign_mod : sign.val = word.val % 2 := by
      have hh : sign.bv = word.bv &&& 1#u16.bv := hsign_bv
      bv_tac 16
    have hsign_01 : sign = 0#u16 ∨ sign = 1#u16 := by
      have hh : sign.bv = word.bv &&& 1#u16.bv := hsign_bv
      have hbv : sign.bv = 0#16 ∨ sign.bv = 1#16 := by bv_tac 16
      rcases hbv with h | h
      · left; exact Std.U16.bv_eq_imp_eq _ _ h
      · right; exact Std.U16.bv_eq_imp_eq _ _ h
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi2_eq : i2 = core.num.U16.wrapping_sub 0#u16 sign := hi2
    have hi3_eq : i3 = i2 ^^^ sample := by
      apply Std.U16.bv_eq_imp_eq
      apply BitVec.eq_of_toNat_eq
      exact hi3
    have hresult_val :
        (core.num.U16.wrapping_add i3 sign).val = sampleRuntime .SL976 word.val := by
      rw [hi3_eq, hi2_eq, sign_xor_neg_val sample sign hsign_01]
      unfold sampleRuntime
      by_cases hmod : word.val % 2 = 0
      · have hsign_v : sign.val = 0 := by rw [hsign_mod]; exact hmod
        have hsign_ne1 : ¬ sign.val = 1 := by rw [hsign_v]; decide
        simp only [if_pos hmod, if_neg hsign_ne1, hsample_val]
      · have hmod1 : word.val % 2 = 1 := by omega
        have hsign_v : sign.val = 1 := by rw [hsign_mod]; exact hmod1
        simp only [if_neg hmod, if_pos hsign_v, hsample_val]
    exact ⟨u16ToZq_eq_sample_of_runtime .SL976 _ word hresult_val, hresult_val⟩
  · -- r1344
    have h_p_sl' : SecurityLevel.SL1344 = sl := h_p_sl
    subst h_p_sl'
    have hcdf_len_val :
        frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.len.val = 7 := by
      rw [Std.Slice.len_val]
      unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE; decide
    step as ⟨sign, hsign, hsign_bv⟩
    step as ⟨prnd, _, hprnd_bv⟩
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1_val, hs1_len⟩
    step as ⟨iter, hiter_slice, hiter_i⟩
    have hi1_val : i1.val = 6 := by rw [hi1, hcdf_len_val]
    have hs1_length : s1.length = 6 := by rw [hs1_len, hi1_val]
    have hs1_take : s1.val =
        List.take 6 frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.val := by
      rw [hs1_val, hi1_val]; simp [List.slice]
    have hprnd_lt : prnd.val < 2 ^ 15 := by bv_tac 16
    have hword_div : prnd.val = word.val / 2 := by
      have hbv : prnd.bv = word.bv >>> 1 := hprnd_bv
      have hh : prnd.bv.toNat = (word.bv >>> 1).toNat := by rw [hbv]
      rw [show prnd.val = prnd.bv.toNat from rfl, hh,
          BitVec.toNat_ushiftRight]; rfl
    step as ⟨sample, hsample⟩
    · intro i hi
      have hi_lt : i < 6 := by
        rw [hiter_slice, hs1_length] at hi; exact hi
      have heq : iter.slice.val =
          List.take 6 frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.val := by
        rw [hiter_slice, hs1_take]
      have hi_lt_take : i < (List.take 6
          frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.val).length := by
        rw [List.length_take]
        have : frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE.val.length = 7 := by
          unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.CDF_TABLE; decide
        omega
      have hkey := List.all_eq_true.mp cdf_take_bound_aux_SL1344 i (List.mem_range.mpr hi_lt)
      rw [decide_eq_true_eq, List.getElem?_eq_getElem hi_lt_take] at hkey
      simp only [Option.getD_some] at hkey
      have hi_iter : i < iter.slice.val.length := by rw [heq]; exact hi_lt_take
      rw [Slice.getElem_Nat_eq iter.slice i hi_iter]
      simp only [heq]; exact hkey
    · rw [hiter_i]; rfl
    have hsample_val : sample.val = sampleCountSpec .SL1344 (word.val / 2) := by
      rw [hsample, hiter_slice, hs1_length, ← hword_div]
      exact cdfCount_eq_sampleCountSpec_SL1344 prnd hprnd_lt s1 hs1_take
    have hsign_mod : sign.val = word.val % 2 := by
      have hh : sign.bv = word.bv &&& 1#u16.bv := hsign_bv
      bv_tac 16
    have hsign_01 : sign = 0#u16 ∨ sign = 1#u16 := by
      have hh : sign.bv = word.bv &&& 1#u16.bv := hsign_bv
      have hbv : sign.bv = 0#16 ∨ sign.bv = 1#16 := by bv_tac 16
      rcases hbv with h | h
      · left; exact Std.U16.bv_eq_imp_eq _ _ h
      · right; exact Std.U16.bv_eq_imp_eq _ _ h
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi2_eq : i2 = core.num.U16.wrapping_sub 0#u16 sign := hi2
    have hi3_eq : i3 = i2 ^^^ sample := by
      apply Std.U16.bv_eq_imp_eq
      apply BitVec.eq_of_toNat_eq
      exact hi3
    have hresult_val :
        (core.num.U16.wrapping_add i3 sign).val = sampleRuntime .SL1344 word.val := by
      rw [hi3_eq, hi2_eq, sign_xor_neg_val sample sign hsign_01]
      unfold sampleRuntime
      by_cases hmod : word.val % 2 = 0
      · have hsign_v : sign.val = 0 := by rw [hsign_mod]; exact hmod
        have hsign_ne1 : ¬ sign.val = 1 := by rw [hsign_v]; decide
        simp only [if_pos hmod, if_neg hsign_ne1, hsample_val]
      · have hmod1 : word.val % 2 = 1 := by omega
        have hsign_v : sign.val = 1 := by rw [hsign_mod]; exact hmod1
        simp only [if_neg hmod, if_pos hsign_v, hsample_val]
    exact ⟨u16ToZq_eq_sample_of_runtime .SL1344 _ word hresult_val, hresult_val⟩

end Properties.FrodoKEM
