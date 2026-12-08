/-
  Encoding/Pack.lean — `frodo_pack` (matrix → byte stream).

  Rust source: `src/frodokem/mod.rs::frodo_pack` (L420).
  Spec target: `Spec.FrodoKEM.Pack` (Spec.lean L353).

  ## Algorithm

  Pack a row-major `n1 × n2` `U16` matrix (length `n1*n2`) into a byte
  array of length `D * n1 * n2 / 8`.  Each coefficient contributes its
  low `D` bits to the output stream, MSB-first within the coefficient
  (`reverse_low_bits`), then each output byte is bit-reversed again
  (`reverse_byte_bits`).  The two reversals together implement the
  §6.2 big-endian bit-to-byte ordering used by `Spec.FrodoKEM.Pack`.

  The Rust loop uses a 32-bit `buffer` accumulator + a `bits` counter
  refilled by an inner `while bits < 8`.  This is a producer-consumer
  loop: one output byte per outer iteration, variable number of
  coefficients per refill.

  ## Decompose plan

  Outer loop:
  ```
  #decompose frodo_pack_loop frodo_pack_loop.fold
    letRange <inner-while-pos> 1 => frodo_pack_loop_refill
  ```
  Inner while: extract a `_refill` helper that pulls coefficients
  until `bits ≥ 8`.  The two helpers cleanly separate the (variable-
  length) refill phase from the (fixed-length) byte-emit phase.

  ## FC strategy

  Outer-loop invariant ties:
  * `buffer`'s low `bits` bits = the next `bits` bits of the output
    bit-stream (per `Spec.FrodoKEM.Pack`'s `bitsToBytesBE` model).
  * `out[..out_idx]` = `bitsToBytesBE` of the bits already emitted.
  * `in_idx`'s position in the input matrix matches the consumed
    bit count.

  Bridge: `bitReverseLow_u16_eq_bigEndianBits` (TBD in
  `Properties/FrodoKEM/Basic/Bytes.lean`) reduces the two reverse
  ops to the big-endian bit slice that `bitsToBytesBE` consumes.
-/
import Properties.FrodoKEM.Basic
import Properties.FrodoKEM.Encoding.ReverseBits
import Properties.Iterators

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/- ## Inner loop: refill `bits` to ≥ 8 -/

/- Flat-bit abstraction for the Pack bitstream.

Position `p` corresponds to `getLsbD(input[p/D], D-1-p%D)`, i.e. the
high `d`-th bit of coefficient `p/d` (so the stream is big-endian
within each coefficient). Returns `false` out of bounds. -/
def packBit (input : Slice Std.U16) (D : Nat) (p : Nat) : Bool :=
  if h : p / D < input.length then
    (input.val[p / D]'(by scalar_tac)).bv.getLsbD (D - 1 - p % D)
  else false

@[step]
private theorem frodo_pack_loop0_loop0.spec
    (input : Slice Std.U16) (d : Std.U8) (buffer : Std.U32) (bits : Std.U8)
    (in_idx : Std.Usize)
    (hd_lo : 8 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hbound : bits.val < 8 → in_idx.val < input.length) :
    frodokem.frodo_pack_loop0_loop0 input d buffer bits in_idx
      ⦃ (_buffer' : Std.U32) (bits' : Std.U8) (in_idx' : Std.Usize) =>
        bits'.val ≥ 8 ∧
        (bits.val < 8 →
          bits'.val = bits.val + d.val ∧ in_idx'.val = in_idx.val + 1) ∧
        (¬(bits.val < 8) →
          bits' = bits ∧ in_idx' = in_idx) ⦄ := by
  rw [frodokem.frodo_pack_loop0_loop0.eq_def]
  split
  case isTrue hlt =>
    have hlt' : bits.val < 8 := by scalar_tac
    have hidx : in_idx.val < input.length := hbound hlt'
    step as ⟨ _elem ⟩
    step
    step as ⟨ _v ⟩
    step as ⟨ _i2 ⟩
    step as ⟨ _buffer1 ⟩
    step as ⟨ bits1, hbits1 ⟩
    step as ⟨ in_idx1, hidx1 ⟩
    have hbits1_ge : bits1.val ≥ 8 := by scalar_tac
    have hbound1 : bits1.val < 8 → in_idx1.val < input.length := by
      intro hb; exfalso; scalar_tac
    step as ⟨ _buffer2, bits2, in_idx2, hbits2_ge, hrun2, hnorun2 ⟩
    have hnorun2' := hnorun2 (by scalar_tac)
    obtain ⟨ hbits2eq, hidx2eq ⟩ := hnorun2'
    subst hbits2eq; subst hidx2eq
    refine ⟨ by scalar_tac, fun _ => ⟨ by scalar_tac, by scalar_tac ⟩, ?_ ⟩
    intro h; exact absurd hlt' h
  case isFalse hge =>
    have hge' : ¬ bits.val < 8 := by scalar_tac
    refine ⟨ by scalar_tac, fun h => absurd h hge', ?_ ⟩
    intro _; exact ⟨ rfl, rfl ⟩
  termination_by 2 - (if bits.val < 8 then 0 else 1)
  decreasing_by agrind

/- ## Inner-loop value spec (`spec_val`)

Strengthens `frodo_pack_loop0_loop0.spec` with the per-bit invariant that
`buffer`'s low `bits` bits correspond to the abstract `packBit` stream
starting at `base = in_idx * d - bits`.

This is the per-iteration witness consumed by `frodo_pack_loop0.spec_gen_val`. -/
private theorem frodo_pack_loop0_loop0.spec_val
    (input : Slice Std.U16) (d : Std.U8) (buffer : Std.U32) (bits : Std.U8)
    (in_idx : Std.Usize)
    (hd_lo : 8 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hbound : bits.val < 8 → in_idx.val < input.length)
    (hbase : in_idx.val * d.val ≥ bits.val)
    (hbuf_inv : ∀ j, j < bits.val →
      buffer.bv.getLsbD j = packBit input d.val (in_idx.val * d.val - bits.val + j))
    (hbuf_clean : ∀ j, bits.val ≤ j → j < 32 → buffer.bv.getLsbD j = false) :
    frodokem.frodo_pack_loop0_loop0 input d buffer bits in_idx
      ⦃ (buffer' : Std.U32) (bits' : Std.U8) (in_idx' : Std.Usize) =>
        bits'.val ≥ 8 ∧
        (bits.val < 8 →
          bits'.val = bits.val + d.val ∧ in_idx'.val = in_idx.val + 1) ∧
        (¬(bits.val < 8) →
          buffer' = buffer ∧ bits' = bits ∧ in_idx' = in_idx) ∧
        in_idx'.val * d.val ≥ bits'.val ∧
        (∀ j, j < bits'.val →
          buffer'.bv.getLsbD j =
            packBit input d.val (in_idx'.val * d.val - bits'.val + j)) ∧
        (∀ j, bits'.val ≤ j → j < 32 → buffer'.bv.getLsbD j = false) ⦄ := by
  rw [frodokem.frodo_pack_loop0_loop0.eq_def]
  split
  case isTrue hlt =>
    have hlt' : bits.val < 8 := by scalar_tac
    have hidx : in_idx.val < input.length := hbound hlt'
    step as ⟨ elem, helem ⟩
    step with reverse_low_bits.val as ⟨ i1, hi1_val ⟩
    step as ⟨ v, hv ⟩
    have hv_bv : v.bv = BitVec.setWidth 32 i1.bv := by
      rw [hv]; exact Std.UScalar.cast_bv_eq .U32 i1
    step as ⟨ i2, _, hi2_bv ⟩
    step as ⟨ buffer1, _, hbuf1_bv ⟩
    step as ⟨ bits1, hbits1 ⟩
    step as ⟨ in_idx1, hidx1 ⟩
    -- Three-region characterization of buffer1
    have hbuf1_low : ∀ j, j < bits.val →
        buffer1.bv.getLsbD j = buffer.bv.getLsbD j := by
      intro j hj
      simp only [hbuf1_bv, BitVec.getLsbD_or, hi2_bv, BitVec.getLsbD_shiftLeft,
        hv_bv, BitVec.getLsbD_setWidth]
      simp [show ¬(bits.val ≤ j) from by scalar_tac]
    have hbuf1_mid : ∀ j, bits.val ≤ j → j < bits.val + d.val →
        buffer1.bv.getLsbD j = i1.bv.getLsbD (j - bits.val) := by
      intro j hj_lo hj_hi
      have hj32 : j < 32 := by scalar_tac
      have hbuf_j := hbuf_clean j hj_lo hj32
      simp only [hbuf1_bv, BitVec.getLsbD_or, hbuf_j, Bool.false_or,
        hi2_bv, BitVec.getLsbD_shiftLeft, hv_bv, BitVec.getLsbD_setWidth]
      simp [hj32, show ¬(j < bits.val) from by scalar_tac,
            show (j - bits.val) < 32 from by scalar_tac]
    have hbuf1_high : ∀ j, bits.val + d.val ≤ j → j < 32 →
        buffer1.bv.getLsbD j = false := by
      intro j hj_lo hj_hi
      have hbuf_j := hbuf_clean j (by scalar_tac) hj_hi
      simp only [hbuf1_bv, BitVec.getLsbD_or, hbuf_j, Bool.false_or,
        hi2_bv, BitVec.getLsbD_shiftLeft, hv_bv, BitVec.getLsbD_setWidth]
      simp [hj_hi, show ¬(j < bits.val) from by scalar_tac,
            show (j - bits.val) < 32 from by scalar_tac, hi1_val,
            show ¬((j - bits.val) < d.val) from by scalar_tac]
    -- Base address invariance: (in_idx+1)*d - (bits+d) = in_idx*d - bits
    have hbase_addr : ∀ j, in_idx1.val * d.val - bits1.val + j =
        in_idx.val * d.val - bits.val + j := by
      intro j
      have : (in_idx.val + 1) * d.val = in_idx.val * d.val + d.val := by ring
      rw [hidx1, hbits1, this]; agrind
    have hbuf_inv1 : ∀ j, j < bits1.val →
        buffer1.bv.getLsbD j =
          packBit input d.val (in_idx1.val * d.val - bits1.val + j) := by
      intro j hj
      rw [hbase_addr]
      by_cases hjb : j < bits.val
      · exact (hbuf1_low j hjb).trans (hbuf_inv j hjb)
      · have hj_lo : bits.val ≤ j := by scalar_tac
        have hj_hi : j < bits.val + d.val := by scalar_tac
        rw [hbuf1_mid j hj_lo hj_hi, hi1_val]
        simp [show (j - bits.val) < d.val from by scalar_tac]
        have hd_pos : 0 < d.val := by scalar_tac
        have hk_lt : j - bits.val < d.val := by scalar_tac
        have hpos_eq : in_idx.val * d.val - bits.val + j =
            d.val * in_idx.val + (j - bits.val) := by
          have : in_idx.val * d.val = d.val * in_idx.val := by ring
          rw [this]; agrind
        simp only [packBit, hpos_eq,
          Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hk_lt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
        have h_in : in_idx.val < input.val.length := by scalar_tac
        simp [h_in, ← helem]
    have hbuf_clean1 : ∀ j, bits1.val ≤ j → j < 32 →
        buffer1.bv.getLsbD j = false := by
      intro j hj_lo hj_hi; exact hbuf1_high j (by scalar_tac) hj_hi
    have hbits1_ge : bits1.val ≥ 8 := by scalar_tac
    have hbound1 : bits1.val < 8 → in_idx1.val < input.length := by
      intro hb; exfalso; scalar_tac
    apply Aeneas.Std.WP.spec_mono
    · exact frodo_pack_loop0_loop0.spec_val input d buffer1 bits1 in_idx1
        hd_lo hd_hi hbound1
        (by have : (in_idx.val + 1) * d.val = in_idx.val * d.val + d.val := by ring
            rw [hidx1, hbits1, this]; agrind)
        hbuf_inv1 hbuf_clean1
    · rintro ⟨ buffer', bits', in_idx' ⟩
        ⟨ hge', _, hnorun', hbase', hbuf_inv', hbuf_clean' ⟩
      have hn := hnorun' (by scalar_tac)
      obtain ⟨ hbuf_eq, hbits_eq, hidx_eq ⟩ := hn
      subst hbuf_eq; subst hbits_eq; subst hidx_eq
      refine ⟨ hge', fun _ => ⟨ by scalar_tac, by scalar_tac ⟩,
              fun h => absurd hlt' h, hbase', hbuf_inv', hbuf_clean' ⟩
  case isFalse hge =>
    have hge' : ¬ bits.val < 8 := by scalar_tac
    refine ⟨ by scalar_tac, fun h => absurd h hge', ?_, hbase, hbuf_inv, hbuf_clean ⟩
    intro _; exact ⟨ rfl, rfl, rfl ⟩
  termination_by 2 - (if bits.val < 8 then 0 else 1)
  decreasing_by agrind

/- ## Loop spec (per-byte emit; structural-in-loop, FC-at-leaf) -/

/-- Per-iteration invariant for `frodo_pack_loop`.

Convention (S10): the loop spec carries **structural invariants only**
(consumed-prefix bits = matrix-bits-up-to-`in_idx`, output prefix =
`bitsToBytesBE` of that prefix, accumulator buffer holds the trailing
< 8 bits).  The full equation `out.toBytes = Pack p C` is derived at
leaf wrapper `frodo_pack.spec` from the structural invariant once the
loop exits (`bits = 0` ∧ `in_idx = n1*n2`).

Stated parametrically over the abstract bit-stream `bits_at i` so the
loop spec is reusable across the two call sites (`n1*n2 = N*NBAR`,
`n1*n2 = NBAR*NBAR`). -/
def frodoPackInv {n1 n2 : ℕ} (sl : SecurityLevel)
    (_input : MatrixU16 n1 n2) (out_idx in_idx : Std.Usize)
    (_buffer : Std.U32) (bits : Std.U8) (_out : Slice Std.U8) : Prop :=
  -- Structural invariants placeholders; the actual invariant ties
  -- `out[..out_idx]` to `Spec.FrodoKEM.Pack`'s bit-stream prefix
  -- and `buffer | (input[in_idx..] >> bits)` to the suffix.
  out_idx.val ≤ D sl * n1 * n2 / 8 ∧
  bits.val < 8 ∧
  in_idx.val ≤ n1 * n2 ∧
  -- TBD: bitstream-equality clause connecting partial output to
  -- `bitsToBytesBE (Pack-bits-prefix input out_idx)`.
  True

/- **Spec for `frodo_pack_loop0`** — outer loop, structural invariants.

Mirrors Son's `frodo_pack_loop0.spec_gen` (PackUnpack.lean L340–L427):
maintains the bit-stream invariant `in_idx * d = iter.start * 8 + bits`
across iterations, plus length preservation. The actual value-level
bit-stream equation (output bytes = `bitsToBytesBE` prefix) is left to
the leaf wrapper. -/
@[step]
theorem frodo_pack_loop0.spec
    (iter : core.ops.range.Range Std.Usize)
    (out : Slice Std.U8) (input : Slice Std.U16) (d : Std.U8)
    (buffer : Std.U32) (bits : Std.U8) (in_idx : Std.Usize)
    (hd_lo : 8 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hiter : iter.start.val ≤ iter.«end».val)
    (hend : iter.«end».val = out.length)
    (hinv : in_idx.val * d.val = iter.start.val * 8 + bits.val)
    (hbits : bits.val ≤ d.val + 7)
    (hin_idx : in_idx.val ≤ input.length)
    (halign : out.length * 8 = input.length * d.val) :
    frodokem.frodo_pack_loop0 iter out input d buffer bits in_idx
      ⦃ (out' : Slice Std.U8) (bits' : Std.U8) (in_idx' : Std.Usize) =>
          out'.length = out.length ∧
          in_idx'.val * d.val = out.length * 8 + bits'.val ∧
          bits'.val ≤ d.val + 7 ∧
          in_idx'.val ≤ input.length ⦄ := by
  rw [frodokem.frodo_pack_loop0.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have hbound : bits.val < 8 → in_idx.val < input.length := by
      intro hblt
      have : in_idx.val * d.val < input.length * d.val := by
        calc in_idx.val * d.val
            = iter.start.val * 8 + bits.val := hinv
          _ < iter.start.val * 8 + 8 := by scalar_tac
          _ = (iter.start.val + 1) * 8 := by ring
          _ ≤ out.length * 8 := by scalar_tac
          _ = input.length * d.val := halign
      exact Nat.lt_of_mul_lt_mul_right this
    step as ⟨ _buffer1, bits1, in_idx1, hge8, hrun, hnorun ⟩
    step as ⟨ _i ⟩
    step as ⟨ _i1 ⟩
    step
    step as ⟨ s, hs_len ⟩
    step as ⟨ _buffer2 ⟩
    step as ⟨ bits2, hbits2 ⟩
    have hinv' : in_idx1.val * d.val = iter1.start.val * 8 + bits2.val := by
      rw [hstart']
      by_cases hlt : bits.val < 8
      · obtain ⟨ hbits1_eq, hidx1_eq ⟩ := hrun hlt
        calc in_idx1.val * d.val
            = (in_idx.val + 1) * d.val := by rw [hidx1_eq]
          _ = in_idx.val * d.val + d.val := by ring
          _ = (iter.start.val * 8 + bits.val) + d.val := by rw [hinv]
          _ = iter.start.val * 8 + (bits.val + d.val) := by ring
          _ = iter.start.val * 8 + bits1.val := by rw [hbits1_eq]
          _ = iter.start.val * 8 + (bits2.val + 8) := by scalar_tac
          _ = (iter.start.val + 1) * 8 + bits2.val := by ring
      · obtain ⟨ hbits1_eq, hidx1_eq ⟩ := hnorun hlt
        rw [hidx1_eq]
        calc in_idx.val * d.val
            = iter.start.val * 8 + bits.val := hinv
          _ = iter.start.val * 8 + bits1.val := by rw [hbits1_eq]
          _ = iter.start.val * 8 + (bits2.val + 8) := by scalar_tac
          _ = (iter.start.val + 1) * 8 + bits2.val := by ring
    have hbits' : bits2.val ≤ d.val + 7 := by
      by_cases hlt : bits.val < 8
      · have := (hrun hlt).1; scalar_tac
      · obtain ⟨ hbits1_eq, _ ⟩ := hnorun hlt
        rw [hbits1_eq] at hbits2 hge8; scalar_tac
    have hin_idx' : in_idx1.val ≤ input.length := by
      by_cases hlt : bits.val < 8
      · have := (hrun hlt).2; scalar_tac
      · obtain ⟨ _, hidx1_eq ⟩ := hnorun hlt; rw [hidx1_eq]; exact hin_idx
    apply Aeneas.Std.WP.spec_mono
    · have hs_len' : s.length = out.length := by rw [hs_len]; simp
      exact frodo_pack_loop0.spec iter1 s input d _buffer2 bits2 in_idx1
        hd_lo hd_hi (by scalar_tac) (by rw [hend', hs_len']; exact hend)
        hinv' hbits' hin_idx' (by rw [hs_len']; exact halign)
    · rintro ⟨ out', bits', in_idx' ⟩ ⟨ hlen_s, hinv_f, hbits_f, hidx_f ⟩
      have hs_eq : s.length = out.length := by rw [hs_len]; simp
      rw [hs_eq] at hlen_s hinv_f
      exact ⟨ hlen_s, hinv_f, hbits_f, hidx_f ⟩
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only []
    have hinv_eq : in_idx.val * d.val = out.length * 8 + bits.val := by
      have heq : iter.start.val = out.length := by scalar_tac
      rw [heq] at hinv; exact hinv
    exact ⟨ rfl, hinv_eq, hbits, hin_idx ⟩
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

/- ## Outer-loop value spec (`spec_gen_val`)

Strengthens `frodo_pack_loop0.spec` with the byte-stream invariant: after
the loop, every output byte's bits correspond to the `packBit` stream.
Ported from Son's `frodo_pack_loop0.spec_gen_val` (PackUnpack.lean L849–L1015). -/
private theorem frodo_pack_loop0.spec_gen_val
    (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) (input : Slice Std.U16)
    (d : Std.U8) (buffer : Std.U32) (bits : Std.U8) (in_idx : Std.Usize)
    (hd_lo : 8 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hiter : iter.start.val ≤ iter.«end».val) (hend : iter.«end».val = out.length)
    (hinv : in_idx.val * d.val = iter.start.val * 8 + bits.val)
    (hbits : bits.val ≤ d.val + 7)
    (hin_idx : in_idx.val ≤ input.length)
    (halign : out.length * 8 = input.length * d.val)
    (hbuf_inv : ∀ j, j < bits.val →
      buffer.bv.getLsbD j = packBit input d.val (iter.start.val * 8 + j))
    (hbuf_clean : ∀ j, bits.val ≤ j → j < 32 → buffer.bv.getLsbD j = false)
    (hout_inv : ∀ idx (h_idx : idx < iter.start.val) k (_h_k : k < 8),
      (out.val[idx]'(by scalar_tac)).bv.getLsbD k =
        packBit input d.val (idx * 8 + (7 - k))) :
    frodokem.frodo_pack_loop0 iter out input d buffer bits in_idx
      ⦃ (out' : Slice Std.U8) (bits' : Std.U8) (in_idx' : Std.Usize) =>
        out'.length = out.length ∧
        in_idx'.val * d.val = out.length * 8 + bits'.val ∧
        bits'.val ≤ d.val + 7 ∧
        in_idx'.val ≤ input.length ∧
        (∀ idx (h_idx : idx < out'.length) k (_h_k : k < 8),
          (out'.val[idx]'(by scalar_tac)).bv.getLsbD k =
            packBit input d.val (idx * 8 + (7 - k))) ⦄ := by
  rw [frodokem.frodo_pack_loop0.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have hbound : bits.val < 8 → in_idx.val < input.length := by
      intro hblt
      have : in_idx.val * d.val < input.length * d.val := by
        calc in_idx.val * d.val
            = iter.start.val * 8 + bits.val := hinv
          _ < iter.start.val * 8 + 8 := by scalar_tac
          _ = (iter.start.val + 1) * 8 := by ring
          _ ≤ out.length * 8 := by scalar_tac
          _ = input.length * d.val := halign
      exact Nat.lt_of_mul_lt_mul_right this
    have hbase_eq : in_idx.val * d.val - bits.val = iter.start.val * 8 := by
      scalar_tac
    -- Inner loop with value tracking
    step with frodo_pack_loop0_loop0.spec_val as
      ⟨ buffer1, bits1, in_idx1, hge8, hrun, hnorun, hbase_ge, hbuf1_inv, hbuf1_clean ⟩
    step as ⟨ i, _, hi_bv ⟩
    step as ⟨ i1, hi1 ⟩
    step with reverse_byte_bits.val as ⟨ i2, hi2_bv ⟩
    step as ⟨ s, hs_len ⟩
    step as ⟨ buffer2, _, hbuf2_bv ⟩
    step as ⟨ bits2, hbits2 ⟩
    -- Base address preserved across inner loop
    have hbase1_eq : in_idx1.val * d.val - bits1.val = iter.start.val * 8 := by
      by_cases hlt : bits.val < 8
      · obtain ⟨ hbits1_eq, hidx1_eq ⟩ := hrun hlt
        have : (in_idx.val + 1) * d.val = in_idx.val * d.val + d.val := by ring
        rw [hidx1_eq, hbits1_eq, this]; scalar_tac
      · obtain ⟨ _, hb, hi ⟩ := hnorun hlt
        subst hb; subst hi; scalar_tac
    -- i1.bv = setWidth 8 i.bv
    have hi1_bv : i1.bv = BitVec.setWidth 8 i.bv := by
      rw [hi1]; exact Std.UScalar.cast_bv_eq .U8 i
    -- i2.bv.getLsbD k = buffer1.bv.getLsbD (7 - k) for k < 8
    have hi2_chain : ∀ k, k < 8 →
        i2.bv.getLsbD k = buffer1.bv.getLsbD (7 - k) := by
      intro k hk
      simp only [hi2_bv, BitVec.getLsbD_reverse, BitVec.getMsbD,
        show k < 8 from hk, hi1_bv, BitVec.getLsbD_setWidth,
        show (8 : ℕ) - 1 = 7 from rfl, show 7 - k < 8 from by scalar_tac,
        decide_true, Bool.true_and, hi_bv, BitVec.getLsbD_and]
      have h255 : 255#u32.bv.getLsbD (7 - k) = true := by
        have h_all : ∀ (n : Fin 8), (255#u32).bv.getLsbD n.val = true := by native_decide
        exact h_all ⟨ 7 - k, by scalar_tac ⟩
      rw [h255, Bool.and_true]
    -- Alignment invariant for next iteration
    have hinv' : in_idx1.val * d.val = (iter.start.val + 1) * 8 + bits2.val := by
      have heq : in_idx1.val * d.val = iter.start.val * 8 + bits1.val := by scalar_tac
      rw [heq]; ring_nf; scalar_tac
    have hbits' : bits2.val ≤ d.val + 7 := by
      by_cases hlt : bits.val < 8
      · have := (hrun hlt).1; scalar_tac
      · obtain ⟨ _, hb, _ ⟩ := hnorun hlt; subst hb; scalar_tac
    have hin_idx' : in_idx1.val ≤ input.length := by
      by_cases hlt : bits.val < 8
      · have := (hrun hlt).2
        have hbound' : in_idx.val < input.length := hbound hlt
        scalar_tac
      · obtain ⟨ _, _, hi ⟩ := hnorun hlt; subst hi; exact hin_idx
    have hs_length : s.length = out.length := by rw [hs_len]; simp
    -- buffer2 invariant
    have hbuf2_inv : ∀ j, j < bits2.val →
        buffer2.bv.getLsbD j = packBit input d.val ((iter.start.val + 1) * 8 + j) := by
      intro j hj
      simp only [hbuf2_bv, BitVec.getLsbD_ushiftRight]
      conv in buffer1.bv.getLsbD (8 + j) =>
        rw [show (8 : ℕ) + j = j + 8 from Nat.add_comm 8 j]
      have hj8 : j + 8 < bits1.val := by scalar_tac
      rw [hbuf1_inv (j + 8) hj8, hbase1_eq]
      congr 1; ring
    have hbuf2_clean : ∀ j, bits2.val ≤ j → j < 32 →
        buffer2.bv.getLsbD j = false := by
      intro j hj_lo hj_hi
      simp only [hbuf2_bv, BitVec.getLsbD_ushiftRight]
      conv in buffer1.bv.getLsbD (8 + j) =>
        rw [show (8 : ℕ) + j = j + 8 from Nat.add_comm 8 j]
      by_cases h32 : j + 8 < 32
      · exact hbuf1_clean (j + 8) (by scalar_tac) h32
      · exact BitVec.getLsbD_of_ge buffer1.bv (j + 8) (by scalar_tac)
    -- Output invariant: old bytes from out, new byte = i2
    have hs_val_eq : s.val = out.val.set iter.start.val i2 := by
      rw [hs_len, Slice.set_val_eq]
    have hs_val_len : s.val.length = out.length := by
      rw [hs_val_eq]; simp
    have hout_inv' : ∀ idx (h_idx : idx < iter.start.val + 1) k (_h_k : k < 8),
        (s.val[idx]'(by rw [hs_val_len]; scalar_tac)).bv.getLsbD k =
            packBit input d.val (idx * 8 + (7 - k)) := by
      intro idx hidx k hk
      by_cases heq : idx = iter.start.val
      · subst heq
        have hsval : s.val[iter.start.val]'(by rw [hs_val_len]; scalar_tac) = i2 := by
          simp [hs_val_eq, List.getElem_set_self]
        rw [hsval, hi2_chain k hk, hbuf1_inv (7 - k) (by scalar_tac), hbase1_eq]
      · have hidx' : idx < iter.start.val := by scalar_tac
        have hsval : s.val[idx]'(by rw [hs_val_len]; scalar_tac) =
            out.val[idx]'(by scalar_tac) := by
          simp [hs_val_eq, Ne.symm heq]
        rw [hsval]
        exact hout_inv idx hidx' k hk
    apply Aeneas.Std.WP.spec_mono
    · exact frodo_pack_loop0.spec_gen_val iter1 s input d buffer2 bits2 in_idx1
        hd_lo hd_hi (by scalar_tac) (by rw [hend', hend, ← hs_length])
        (by rw [hstart']; exact hinv') hbits' hin_idx'
        (by rw [hs_length]; exact halign)
        (fun j hj => by rw [hstart']; exact hbuf2_inv j hj)
        hbuf2_clean
        (by intro idx hidx k hk
            rw [hstart'] at hidx
            have h := hout_inv' idx hidx k hk
            convert h using 2)
    · rintro ⟨ out', bits', in_idx' ⟩ ⟨ hlen_s, hinv_f, hbits_f, hidx_f, hout_f ⟩
      rw [hs_length] at hlen_s hinv_f
      refine ⟨ hlen_s, hinv_f, hbits_f, hidx_f, ?_ ⟩
      intro idx hidx k hk
      have h := hout_f idx hidx k hk
      convert h using 2
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only []
    have hinv_eq : in_idx.val * d.val = out.length * 8 + bits.val := by
      have heq : iter.start.val = out.length := by scalar_tac
      rw [heq] at hinv; exact hinv
    refine ⟨ rfl, hinv_eq, hbits, hin_idx, ?_ ⟩
    intro idx hidx k hk
    exact hout_inv idx (by scalar_tac) k hk
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

/- ## Spec characterization of `Pack`

The wrapper FC equation reduces — via `Vector.ext` and `BitVec.testBit` extensionality
— to a per-bit equality between the runtime byte-stream and `Pack`'s output.  The
runtime invariant (carried by `spec_gen_val`) is:

    `(out'.val[i]).bv.getLsbD k = packBit input D (8*i + (7-k))`

We need the matching spec-side equation:

    `(Pack sl C h8)[i].getLsbD k = (Cij of (i,j)).val.testBit (D-1-k)`

`Pack_getElem_getLsbD` composes (a) `bitsToBytesBE_getLsbD` (already proved) with
(b) a 3-level loop characterization of the inner bit vector, then (c) the bridge
`u16ToZq_testBit` to align spec cells with runtime `U16`s. -/

/-- **Per-cell bridge**: the high `(D-1-k)`-th bit of the matrix coefficient
at `(a, b)` equals the bit at flat position `(a*n2+b)*D + k` of the input
slice's bit-stream (`packBit input D _`).

Ported from Son's `inner_value_bridge` (PackUnpack.lean L1555–L1582). -/
private theorem inner_value_bridge
    (sl : SecurityLevel) {n1 n2 : ℕ}
    (input : Slice Std.U16) (h_input_len : input.length = n1 * n2)
    (a : ℕ) (ha : a < n1) (b : ℕ) (hb : b < n2)
    (c : ℕ) (hc : c < D sl) :
    Nat.testBit (((toMatrixQ sl (sliceToMatrixU16 input h_input_len))[a]'ha)[b]'hb).val
        (D sl - 1 - c) =
      packBit input (D sl) ((a * n2 + b) * D sl + c) := by
  have hD : 0 < D sl := by cases sl <;> decide
  have h_idx_lt : a * n2 + b < input.length := by
    rw [h_input_len]; exact Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ ha hb
  rw [toMatrixQ_getElem, sliceToMatrixU16_getElem]
  rw [u16ToZq_testBit sl _ (D sl - 1 - c) (by scalar_tac)]
  have h_div : ((a * n2 + b) * D sl + c) / D sl = a * n2 + b := by
    rw [show (a * n2 + b) * D sl + c = c + (a * n2 + b) * D sl from by ring,
        Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hc, Nat.zero_add]
  have h_mod : ((a * n2 + b) * D sl + c) % D sl = c := by
    rw [show (a * n2 + b) * D sl + c = c + (a * n2 + b) * D sl from by ring,
        Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hc
  simp only [packBit, h_div, h_mod, dif_pos h_idx_lt]

open Properties.FrodoKEM.FoldlHelpers

/-- Auxiliary cell-access function for the Pack foldl characterization.
Returns the high `(D-1-a_2)`-th bit of cell (a, a_1) of the matrix obtained
by `sliceToMatrixU16`.  Strict form: requires bound preconditions
`a < n1`, `a_1 < n2` rather than branching on them. -/
private def packCellBit (sl : SecurityLevel) {n1 n2 : ℕ}
    (input : Slice Std.U16) (h_input_len : input.length = n1 * n2)
    (a a_1 a_2 : ℕ) (ha : a < n1) (ha_1 : a_1 < n2) : Bool :=
  Nat.testBit
    (((toMatrixQ sl (sliceToMatrixU16 input h_input_len))[a]'ha)[a_1]'ha_1).val
    (D sl - 1 - a_2)

set_option maxHeartbeats 16000000 in
/-- **Foldl-level characterization** of the triple-attach foldl that builds
`Pack`'s bit-stream `b`: at any position `pos < D * n1 * n2`,
`b[pos] = packBit input D pos`.

Matches the exact shape produced by unfolding `Spec.FrodoKEM.Pack` and
applying the standard `Std.Legacy.Range.forIn'`/`List.forIn'_pure_yield_eq_foldl`
simp lemmas. Strict form: bodies use `.set i val (composite_idx_lt …)` —
no `.set!`, no branching. -/
private theorem Pack_inner_foldl_getElem
    (sl : SecurityLevel) {n1 n2 : ℕ}
    (input : Slice Std.U16) (h_input_len : input.length = n1 * n2)
    (pos : ℕ) (hpos : pos < D sl * n1 * n2) :
    ((List.range' 0 n1).attach.foldl
      (fun (b : Vector Bool (D sl * n1 * n2))
           (x : {x // x ∈ List.range' 0 n1}) =>
        (List.range' 0 n2).attach.foldl
          (fun b (x_1 : {x_1 // x_1 ∈ List.range' 0 n2}) =>
            (List.range' 0 (D sl)).attach.foldl
              (fun b (x_2 : {x_2 // x_2 ∈ List.range' 0 (D sl)}) =>
                b.set ((x.val * n2 + x_1.val) * D sl + x_2.val)
                  (packCellBit sl input h_input_len x.val x_1.val x_2.val
                    (by have := List.mem_range'_1.mp x.property; omega)
                    (by have := List.mem_range'_1.mp x_1.property; omega))
                  (Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _
                    (by have := List.mem_range'_1.mp x.property; omega)
                    (by have := List.mem_range'_1.mp x_1.property; omega)
                    (by have := List.mem_range'_1.mp x_2.property; omega)))
              b)
          b)
      (Vector.replicate (D sl * n1 * n2) false))[pos]'hpos =
      packBit input (D sl) pos := by
  have hD : 0 < D sl := by cases sl <;> decide
  -- Bound on the inner stripe `[(a*n2+a_1)*D, (a*n2+a_1)*D + D)`.
  have h_stripe_le : ∀ a a_1, a < n1 → a_1 < n2 →
      (a * n2 + a_1) * D sl + D sl ≤ D sl * n1 * n2 := by
    intro a a_1 ha ha_1
    have h1 : a * n2 + a_1 + 1 ≤ n1 * n2 := by
      have : a * n2 + a_1 + 1 ≤ (a + 1) * n2 := by
        rw [Nat.add_one_mul]; omega
      calc a * n2 + a_1 + 1
          ≤ (a + 1) * n2 := this
        _ ≤ n1 * n2 := Nat.mul_le_mul_right _ ha
    have h2 : (a * n2 + a_1) * D sl + D sl = (a * n2 + a_1 + 1) * D sl := by ring
    rw [h2]
    calc (a * n2 + a_1 + 1) * D sl
        ≤ (n1 * n2) * D sl := Nat.mul_le_mul_right _ h1
      _ = D sl * n1 * n2 := by ring
  -- Bound on the middle stripe `[a*n2*D, a*n2*D + n2*D)`.
  have h_middle_le : ∀ a, a < n1 →
      a * n2 * D sl + n2 * D sl ≤ D sl * n1 * n2 := by
    intro a ha
    have h1 : (a + 1) * n2 * D sl ≤ n1 * n2 * D sl :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    have h2 : (a + 1) * n2 * D sl = a * n2 * D sl + n2 * D sl := by ring
    have h3 : n1 * n2 * D sl = D sl * n1 * n2 := by ring
    omega
  -- Outer bound: 0 + n1 * (n2 * D sl) ≤ D sl * n1 * n2.
  have h_outer_le : 0 + n1 * (n2 * D sl) ≤ D sl * n1 * n2 := by
    have : n1 * (n2 * D sl) = D sl * n1 * n2 := by ring
    rw [Nat.zero_add, this]
  -- Step 1: Convert innermost foldl (writing packCellBit) to flat strict form
  -- writing packBit at flat positions in `[(a*n2+a_1)*D, (a*n2+a_1)*D + D)`.
  have h_inner : ∀ a (ha : a < n1) a_1 (ha_1 : a_1 < n2)
      (b : Vector Bool (D sl * n1 * n2)),
      (List.range' 0 (D sl)).attach.foldl
        (fun b (x_2 : {x_2 // x_2 ∈ List.range' 0 (D sl)}) =>
          b.set ((a * n2 + a_1) * D sl + x_2.val)
            (packCellBit sl input h_input_len a a_1 x_2.val ha ha_1)
            (Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ ha ha_1
              (by have := List.mem_range'_1.mp x_2.property; omega)))
        b =
      (List.range' ((a * n2 + a_1) * D sl) (D sl)).attach.foldl
        (fun b (i : {i // i ∈ List.range' ((a * n2 + a_1) * D sl) (D sl)}) =>
          b.set i.val (packBit input (D sl) i.val)
            (mem_range'_lt (h_stripe_le a a_1 ha ha_1) i.property))
        b := by
    intro a ha a_1 ha_1 b
    -- Rebase the inner foldl from `[0,D)` to `[base, base+D)`.
    rw [foldl_offset_eq_flat ((a * n2 + a_1) * D sl) (D sl)
          (h_stripe_le a a_1 ha ha_1)
          (fun k => packCellBit sl input h_input_len a a_1 k ha ha_1) b]
    -- Apply pointwise body congruence: packCellBit ... (i - base) = packBit input D i.
    refine foldl_set_congr
      (fun k => packCellBit sl input h_input_len a a_1 (k - (a * n2 + a_1) * D sl) ha ha_1)
      (packBit input (D sl))
      (List.range' ((a * n2 + a_1) * D sl) (D sl))
      (fun i hi => mem_range'_lt (h_stripe_le a a_1 ha ha_1) hi) b ?_
    intro i hi_mem
    have hi := List.mem_range'_1.mp hi_mem
    have hc : i - (a * n2 + a_1) * D sl < D sl := by omega
    have h := inner_value_bridge sl input h_input_len a ha a_1 ha_1
      (i - (a * n2 + a_1) * D sl) hc
    have hsum : (a * n2 + a_1) * D sl + (i - (a * n2 + a_1) * D sl) = i := by omega
    rw [hsum] at h
    show packCellBit sl input h_input_len a a_1 _ ha ha_1 = packBit input (D sl) i
    unfold packCellBit
    exact h
  -- Step 2: collapse middle foldl into flat strict form on the middle stripe.
  have h_middle : ∀ a (ha : a < n1) (b : Vector Bool (D sl * n1 * n2)),
      (List.range' 0 n2).attach.foldl
        (fun b (x_1 : {x_1 // x_1 ∈ List.range' 0 n2}) =>
          (List.range' 0 (D sl)).attach.foldl
            (fun b (x_2 : {x_2 // x_2 ∈ List.range' 0 (D sl)}) =>
              b.set ((a * n2 + x_1.val) * D sl + x_2.val)
                (packCellBit sl input h_input_len a x_1.val x_2.val ha
                  (by have := List.mem_range'_1.mp x_1.property; omega))
                (Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ ha
                  (by have := List.mem_range'_1.mp x_1.property; omega)
                  (by have := List.mem_range'_1.mp x_2.property; omega)))
            b)
        b =
      (List.range' (a * n2 * D sl) (n2 * D sl)).attach.foldl
        (fun b (i : {i // i ∈ List.range' (a * n2 * D sl) (n2 * D sl)}) =>
          b.set i.val (packBit input (D sl) i.val)
            (mem_range'_lt (h_middle_le a ha) i.property))
        b := by
    intro a ha b
    -- Trans through: replace inner body with its flat strict form using h_inner,
    -- then flatten the two stripes via foldl_of_foldl.
    trans (List.range' 0 n2).attach.foldl
        (fun b (x_1 : {x_1 // x_1 ∈ List.range' 0 n2}) =>
          (List.range' ((a * n2 + x_1.val) * D sl) (D sl)).attach.foldl
            (fun b (i : {i // i ∈ List.range' ((a * n2 + x_1.val) * D sl) (D sl)}) =>
              b.set i.val (packBit input (D sl) i.val)
                (mem_range'_lt (h_stripe_le a x_1.val ha
                  (by have := List.mem_range'_1.mp x_1.property; omega)) i.property))
            b) b
    · apply foldl_body_congr
      intro x_1 hx_1_mem b'
      have hx_1 : x_1.val < n2 := by
        have := List.mem_range'_1.mp x_1.property; omega
      exact h_inner a ha x_1.val hx_1 b'
    · -- Bridge `(a*n2 + x_1)*D = a*n2*D + x_1*D` (by ring) via foldl_stripe_subst,
      -- then apply foldl_of_foldl.
      trans (List.range' 0 n2).attach.foldl
          (fun b (x_1 : {x_1 // x_1 ∈ List.range' 0 n2}) =>
            (List.range' (a * n2 * D sl + x_1.val * D sl) (D sl)).attach.foldl
              (fun b (i : {i // i ∈ List.range' (a * n2 * D sl + x_1.val * D sl) (D sl)}) =>
                b.set i.val (packBit input (D sl) i.val)
                  (mem_range'_lt (by
                    have hx_1 : x_1.val < n2 := by
                      have := List.mem_range'_1.mp x_1.property; omega
                    have h := h_stripe_le a x_1.val ha hx_1
                    have h_eq : (a * n2 + x_1.val) * D sl = a * n2 * D sl + x_1.val * D sl := by
                      ring
                    rw [h_eq] at h; exact h) i.property))
              b) b
      · refine foldl_body_congr _ _ _ b ?_
        intro x_1 _ b'
        have hx_1 : x_1.val < n2 := by
          have := List.mem_range'_1.mp x_1.property; omega
        have h_eq : (a * n2 + x_1.val) * D sl = a * n2 * D sl + x_1.val * D sl := by ring
        exact foldl_stripe_subst ((a * n2 + x_1.val) * D sl)
          (a * n2 * D sl + x_1.val * D sl) (D sl) h_eq (packBit input (D sl))
          (h_stripe_le a x_1.val ha hx_1) b'
      · exact foldl_of_foldl (packBit input (D sl)) (a * n2 * D sl) (D sl) n2
                (h_middle_le a ha) b
  -- Step 3: collapse outer foldl into flat strict form over `[0, n1*n2*D)`.
  have h_outer :
      (List.range' 0 n1).attach.foldl
        (fun (b : Vector Bool (D sl * n1 * n2))
             (x : {x // x ∈ List.range' 0 n1}) =>
          (List.range' 0 n2).attach.foldl
            (fun b (x_1 : {x_1 // x_1 ∈ List.range' 0 n2}) =>
              (List.range' 0 (D sl)).attach.foldl
                (fun b (x_2 : {x_2 // x_2 ∈ List.range' 0 (D sl)}) =>
                  b.set ((x.val * n2 + x_1.val) * D sl + x_2.val)
                    (packCellBit sl input h_input_len x.val x_1.val x_2.val
                      (by have := List.mem_range'_1.mp x.property; omega)
                      (by have := List.mem_range'_1.mp x_1.property; omega))
                    (Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _
                      (by have := List.mem_range'_1.mp x.property; omega)
                      (by have := List.mem_range'_1.mp x_1.property; omega)
                      (by have := List.mem_range'_1.mp x_2.property; omega)))
                b)
              b)
        (Vector.replicate (D sl * n1 * n2) false) =
      (List.range' 0 (n1 * (n2 * D sl))).attach.foldl
        (fun (b : Vector Bool (D sl * n1 * n2))
             (i : {i // i ∈ List.range' 0 (n1 * (n2 * D sl))}) =>
          b.set i.val (packBit input (D sl) i.val)
            (mem_range'_lt h_outer_le i.property))
        (Vector.replicate (D sl * n1 * n2) false) := by
    trans (List.range' 0 n1).attach.foldl
        (fun (b : Vector Bool (D sl * n1 * n2))
             (x : {x // x ∈ List.range' 0 n1}) =>
          (List.range' (x.val * n2 * D sl) (n2 * D sl)).attach.foldl
            (fun b (i : {i // i ∈ List.range' (x.val * n2 * D sl) (n2 * D sl)}) =>
              b.set i.val (packBit input (D sl) i.val)
                (mem_range'_lt (h_middle_le x.val
                  (by have := List.mem_range'_1.mp x.property; omega)) i.property))
            b) (Vector.replicate (D sl * n1 * n2) false)
    · apply foldl_body_congr
      intro x hx_mem b'
      have hx : x.val < n1 := by
        have := List.mem_range'_1.mp x.property; omega
      exact h_middle x.val hx b'
    · -- Bridge `x * n2 * D = 0 + x * (n2 * D)` (by ring) via foldl_stripe_subst,
      -- then apply foldl_of_foldl.
      trans (List.range' 0 n1).attach.foldl
          (fun (b : Vector Bool (D sl * n1 * n2))
               (x : {x // x ∈ List.range' 0 n1}) =>
            (List.range' (0 + x.val * (n2 * D sl)) (n2 * D sl)).attach.foldl
              (fun b (i : {i // i ∈ List.range' (0 + x.val * (n2 * D sl)) (n2 * D sl)}) =>
                b.set i.val (packBit input (D sl) i.val)
                  (mem_range'_lt (by
                    have hx : x.val < n1 := by
                      have := List.mem_range'_1.mp x.property; omega
                    have h := h_middle_le x.val hx
                    have h_eq : x.val * n2 * D sl = 0 + x.val * (n2 * D sl) := by ring
                    rw [h_eq] at h; exact h) i.property))
              b) (Vector.replicate (D sl * n1 * n2) false)
      · refine foldl_body_congr _ _ _ (Vector.replicate (D sl * n1 * n2) false) ?_
        intro x _ b'
        have hx : x.val < n1 := by
          have := List.mem_range'_1.mp x.property; omega
        have h_eq : x.val * n2 * D sl = 0 + x.val * (n2 * D sl) := by ring
        exact foldl_stripe_subst (x.val * n2 * D sl) (0 + x.val * (n2 * D sl))
          (n2 * D sl) h_eq (packBit input (D sl)) (h_middle_le x.val hx) b'
      · exact foldl_of_foldl (packBit input (D sl)) 0 (n2 * D sl) n1
                h_outer_le (Vector.replicate (D sl * n1 * n2) false)
  -- Step 4: apply foldl_write to extract the value at `pos`.
  rw [h_outer]
  have h_pos_in : pos < 0 + n1 * (n2 * D sl) := by
    have h_eq : n1 * (n2 * D sl) = D sl * n1 * n2 := by ring
    rw [Nat.zero_add, h_eq]; exact hpos
  exact foldl_write (packBit input (D sl)) 0 (n1 * (n2 * D sl))
          h_outer_le (Vector.replicate (D sl * n1 * n2) false) pos hpos
          (Nat.zero_le _) h_pos_in

/-- **Pack composition**: byte `i` of `Pack sl C` has `k`-th LSB equal to
`packBit input D (8 * i + (7 - k))`. -/
private theorem Pack_getElem_getLsbD
    (sl : SecurityLevel) {n1 n2 : ℕ} (_h_n1_pos : 0 < n1) (_h_n2_pos : 0 < n2)
    (input : Slice Std.U16) (h_input_len : input.length = n1 * n2)
    (h_8 : 8 ∣ D sl * n1 * n2)
    (i : ℕ) (hi : i < D sl * n1 * n2 / 8) (k : ℕ) (hk : k < 8) :
    ((Pack sl (toMatrixQ sl (sliceToMatrixU16 input h_input_len)) h_8)[i]'hi).getLsbD k =
      packBit input (D sl) (8 * i + (7 - k)) := by
  -- Unfold Pack to expose the triple attach-foldl then bitsToBytesBE.
  -- NOTE: do NOT include `Vector.set_eq_set!` in the simp set: we want the
  -- attach + `.set` (strict) form to match the new `Pack_inner_foldl_getElem`.
  unfold Spec.FrodoKEM.Pack
  simp only [Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
             pure_bind, List.forIn'_pure_yield_eq_foldl, Nat.div_one,
             tsub_zero, add_tsub_cancel_right]
  -- Apply bitsToBytesBE_getLsbD to expose the inner bit at position 8*i + (7-k).
  rw [bitsToBytesBE_getLsbD]
  · -- Position `pos = 8*i + (7-k)` satisfies `pos < D sl * n1 * n2`.
    have hpos : 8 * i + (7 - k) < D sl * n1 * n2 := by
      have : 8 * (D sl * n1 * n2 / 8) = D sl * n1 * n2 := Nat.mul_div_cancel' h_8
      grind
    -- Strip the Vector.cast: `(Vector.cast e v)[j] = v[j]`.
    simp only [Vector.getElem_cast]
    -- Now the foldl body writes `Nat.testBit (...).val (D-1-x_2)` directly.
    -- The new `Pack_inner_foldl_getElem` writes `packCellBit ...` instead, which
    -- definitionally unfolds to the same thing.  Unfold packCellBit on the RHS
    -- of the lemma application to align the two foldls.
    have h_thm := Pack_inner_foldl_getElem sl input h_input_len (8 * i + (7 - k)) hpos
    simp only [packCellBit] at h_thm
    exact h_thm
  · exact hk

/- ## Leaf wrapper — full FC equation -/

/-- **Spec for `frodo_pack`** — full FC against `Spec.FrodoKEM.Pack`.

Two valid input shapes (from the `assert!` in the Rust body):
* `input.length = n p.sl * nbar` (called from `frodokem_keygen_ex` and
  `frodokem_encaps_ex` for `ct_1`, with output of length `c1Len p`);
* `input.length = nbar * nbar` (called from `frodokem_encaps_ex` for
  `ct_2` and once for the public key, with output of length `c2Len p`).

`h_input_shape` captures the disjunction so the leading `if/massert` in
`frodo_pack` can be discharged.

Postcondition (full FC): `out_final.toSpec = Pack sl C`, where
`C = toMatrixQ sl (sliceToMatrixU16 input)`. -/
@[step]
theorem frodo_pack.spec
    (p : Spec.FrodoKEM.Params)
    (out : Slice Std.U8) (input : Slice Std.U16)
    (n1 n2 : ℕ) (h_n1 : 0 < n1) (h_n2 : 0 < n2)
    (h_input_len : input.length = n1 * n2)
    (h_out_len : out.length = D p.sl * n1 * n2 / 8)
    (h_8 : 8 ∣ D p.sl * n1 * n2)
    (h_input_shape :
      input.length = n p.sl * nbar ∨ input.length = nbar * nbar) :
    frodokem.frodo_pack p.Inst out input
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = D p.sl * n1 * n2 / 8),
            out'.toSpec _ h_out_len' =
              Pack p.sl (toMatrixQ p.sl (sliceToMatrixU16 input h_input_len)) h_8 ⦄ := by
  unfold frodokem.frodo_pack
  -- Useful arithmetic facts about the chosen parameter set.
  have h_D_lo : 8 ≤ D p.sl := by cases p.sl <;> decide
  have h_D_hi : D p.sl ≤ 16 := by cases p.sl <;> decide
  have h_D_pos : 0 < D p.sl := by cases p.sl <;> decide
  have h_n_pos : 0 < n p.sl := by cases p.sl <;> decide
  have h_nbar_pos : (0 : ℕ) < nbar := by decide
  -- Discharge the leading `if/massert` on input shape using `h_input_shape`.
  step as ⟨ i1_n, h_i1_n ⟩
  step as ⟨ i2_nb, h_i2_nb ⟩
  · -- Overflow on `i1_n * NBAR`: at most `1344 * 8 ≤ Usize.max`.
    have h_n_max : n p.sl ≤ 1344 := by cases p.sl <;> decide
    have h_nbar_val : frodokem.NBAR.val = 8 := NBAR_val
    rw [h_i1_n, h_nbar_val]; scalar_tac
  have h_nbar_val : frodokem.NBAR.val = 8 := NBAR_val
  have h_i2_val : (i2_nb.val : ℕ) = n p.sl * nbar := by
    rw [h_i2_nb, h_i1_n, h_nbar_val]
  -- Branch on `h_input_shape` to discharge the if/else, then continue.
  rcases h_input_shape with h_shape | h_shape
  · -- Branch 1: `input.length = n p.sl * nbar` → `if` is true.
    have h_eq : input.len = i2_nb := by
      apply Std.UScalar.eq_of_val_eq; rw [h_i2_val]; exact h_shape
    simp only [h_eq, if_true]
    -- LOGQ
    step as ⟨ logq, h_logq ⟩
    -- input.len * LOGQ
    step as ⟨ mul, h_mul ⟩
    · -- overflow: `i2_nb.val * logq.val = (n p.sl * nbar) * D p.sl ≤ 1344 * 8 * 16`
      rw [h_logq, h_i2_val]
      have : n p.sl ≤ 1344 := by cases p.sl <;> decide
      have : nbar = 8 := rfl
      scalar_tac
    -- /8
    step as ⟨ rv, h_rv ⟩
    -- massert: out.len = rv (auto-discharged by `step`)
    step
    -- lift cast U8 (auto-discharged)
    step as ⟨ d, h_d ⟩
    -- Derive `d.val = D p.sl`
    have h_d_val : d.val = D p.sl := by
      rw [h_d, Std.UScalar.cast_val_eq]
      rw [h_logq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    -- Call the loop spec via `step with`.
    have h_align : out.length * 8 = input.length * d.val := by
      rw [h_d_val, h_input_len, h_out_len, Nat.div_mul_cancel h_8]; ring
    have hloop := frodo_pack_loop0.spec_gen_val
      { start := 0#usize, «end» := out.len } out input d 0#u32 0#u8 0#usize
      (by rw [h_d_val]; exact h_D_lo)
      (by rw [h_d_val]; exact h_D_hi)
      (by simp) (by simp) (by simp) (by simp) (by simp)
      h_align
      (by intro j hj; simp at hj)
      (by intro j _ _; simp [BitVec.getLsbD_zero])
      (by intro idx hidx _ _; simp at hidx)
    step with hloop as ⟨ out_f, bits_f, in_idx_f, h_len_f, h_inv_f, h_bits_f, h_idx_f, h_byte_inv ⟩
    -- Derive final shape: `bits_f = 0` and `in_idx_f = input.len = i2_nb`.
    have h_bits_zero : bits_f.val = 0 := by
      have h1 : in_idx_f.val * d.val ≤ input.length * d.val :=
        Nat.mul_le_mul_right _ h_idx_f
      have h2 : in_idx_f.val * d.val = input.length * d.val + bits_f.val := by
        rw [h_inv_f, h_align]
      have h3 : bits_f.val ≤ 0 := by scalar_tac
      exact Nat.le_zero.mp h3
    have h_bits_eq : bits_f = 0#u8 := Std.UScalar.eq_of_val_eq (by rw [h_bits_zero]; rfl)
    have h_idx_eq : in_idx_f = i2_nb := by
      apply Std.UScalar.eq_of_val_eq
      have h_d_pos : 0 < d.val := by rw [h_d_val]; exact h_D_pos
      have h_in_eq : in_idx_f.val * d.val = input.length * d.val := by
        rw [h_inv_f, h_align, h_bits_zero]; ring
      have : in_idx_f.val = input.length := Nat.eq_of_mul_eq_mul_right h_d_pos h_in_eq
      rw [this]; show input.length = i2_nb.val; rw [h_i2_val]; exact h_shape
    step
    step
    -- Now show the postcondition: out_f.toSpec _ _ = Pack ...
    have h_out_f_len : out_f.length = D p.sl * n1 * n2 / 8 := by rw [h_len_f, h_out_len]
    refine ⟨h_out_f_len, ?_⟩
    -- Vector equality per byte.
    apply Vector.ext
    intro i hi
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn]
    show (out_f.val[i]'(by rw [show out_f.val.length = out_f.length from rfl, h_out_f_len]; exact hi)).bv.getLsbD k = _
    -- LHS via `h_byte_inv` gives `packBit input d (i*8 + (7-k))`.
    have h_lhs := h_byte_inv i (by rw [h_len_f, h_out_len]; exact hi) k hk
    rw [h_lhs]
    -- RHS via `Pack_getElem_getLsbD` gives `packBit input (D sl) (8*i + (7-k))`.
    rw [Pack_getElem_getLsbD p.sl h_n1 h_n2 input h_input_len h_8 i hi k hk]
    -- Bridge `i*8` vs `8*i` and `d.val` vs `D sl`.
    rw [h_d_val, Nat.mul_comm i 8]
  · -- Branch 2: `input.length = nbar * nbar`.
    by_cases h_eq : input.len = i2_nb
    · -- Vacuous: `input.length = nbar*nbar` but `input.len = i2_nb = n*nbar` and `n ≥ 640 > nbar = 8`.
      exfalso
      have h_nb_n : i2_nb.val = n p.sl * nbar := h_i2_val
      have h_len : input.length = i2_nb.val := by
        show input.length = i2_nb.val
        rw [← h_eq]; rfl
      have h_n_ge : n p.sl ≥ 640 := by cases p.sl <;> decide
      have h_nbar_lt : nbar = 8 := rfl
      have : (nbar : ℕ) * nbar = n p.sl * nbar := by
        rw [← h_shape, h_len, h_nb_n]
      have h_n_eq : n p.sl = nbar := by
        have h_nbar_pos' : 0 < nbar := h_nbar_pos
        exact Nat.eq_of_mul_eq_mul_right h_nbar_pos' this.symm
      scalar_tac
    · simp only [h_eq, if_false]
      -- The else branch is a `massert (input.len = nbar*nbar)`.
      step
      step
      -- Now follow Branch 1's continuation with n1=nbar, n2=nbar.
      step as ⟨ logq, h_logq ⟩
      step as ⟨ mul, h_mul ⟩
      step as ⟨ rv, h_rv ⟩
      step
      step as ⟨ d, h_d ⟩
      have h_d_val : d.val = D p.sl := by
        rw [h_d, Std.UScalar.cast_val_eq, h_logq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have h_align : out.length * 8 = input.length * d.val := by
        rw [h_d_val, h_input_len, h_out_len, Nat.div_mul_cancel h_8]; ring
      have hloop := frodo_pack_loop0.spec_gen_val
        { start := 0#usize, «end» := out.len } out input d 0#u32 0#u8 0#usize
        (by rw [h_d_val]; exact h_D_lo)
        (by rw [h_d_val]; exact h_D_hi)
        (by simp) (by simp) (by simp) (by simp) (by simp)
        h_align
        (by intro j hj; simp at hj)
        (by intro j _ _; simp [BitVec.getLsbD_zero])
        (by intro idx hidx _ _; simp at hidx)
      step with hloop as ⟨ out_f, bits_f, in_idx_f, h_len_f, h_inv_f, h_bits_f, h_idx_f, h_byte_inv ⟩
      have h_bits_zero : bits_f.val = 0 := by
        have h1 : in_idx_f.val * d.val ≤ input.length * d.val :=
          Nat.mul_le_mul_right _ h_idx_f
        have h2 : in_idx_f.val * d.val = input.length * d.val + bits_f.val := by
          rw [h_inv_f, h_align]
        have h3 : bits_f.val ≤ 0 := by scalar_tac
        exact Nat.le_zero.mp h3
      have h_bits_eq : bits_f = 0#u8 := Std.UScalar.eq_of_val_eq (by rw [h_bits_zero]; rfl)
      have h_idx_eq : in_idx_f.val = input.length := by
        have h_d_pos : 0 < d.val := by rw [h_d_val]; exact h_D_pos
        have h_in_eq : in_idx_f.val * d.val = input.length * d.val := by
          rw [h_inv_f, h_align, h_bits_zero]; ring
        exact Nat.eq_of_mul_eq_mul_right h_d_pos h_in_eq
      have h_idx_eq' : in_idx_f = input.len := by
        apply Std.UScalar.eq_of_val_eq
        rw [h_idx_eq, Slice.len_val]
      step
      step
      have h_out_f_len : out_f.length = D p.sl * n1 * n2 / 8 := by rw [h_len_f, h_out_len]
      refine ⟨h_out_f_len, ?_⟩
      apply Vector.ext
      intro i hi
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn]
      show (out_f.val[i]'(by rw [show out_f.val.length = out_f.length from rfl, h_out_f_len]; exact hi)).bv.getLsbD k = _
      have h_lhs := h_byte_inv i (by rw [h_len_f, h_out_len]; exact hi) k hk
      rw [h_lhs]
      rw [Pack_getElem_getLsbD p.sl h_n1 h_n2 input h_input_len h_8 i hi k hk]
      rw [h_d_val, Nat.mul_comm i 8]

end Properties.FrodoKEM
