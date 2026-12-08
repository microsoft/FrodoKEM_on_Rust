/-
  Encoding/Unpack.lean — `frodo_unpack` (byte stream → matrix).

  Rust source: `src/frodokem/mod.rs::frodo_unpack` (L447).
  Spec target: `Spec.FrodoKEM.Unpack` (Spec.lean L366).

  ## Algorithm

  Dual of `frodo_pack`: consume a byte stream of length
  `D * n1 * n2 / 8`, emit a `u16` matrix of length `n1 * n2`.  Each
  output coefficient draws its low `D` bits from the bit stream,
  using the same two-stage bit-reversal as Pack (per-byte then per
  coefficient via `reverse_low_bits`).

  ## Decompose plan

  Similar producer-consumer split: outer loop emits one `u16` per
  iteration; inner `while bits < d` refills the 32-bit accumulator
  from `input` bytes.  Extract `frodo_unpack_loop_refill` for the
  refill phase via:
  ```
  #decompose frodo_unpack_loop frodo_unpack_loop.fold
    letRange <inner-while-pos> 1 => frodo_unpack_loop_refill
  ```

  ## FC strategy

  Outer-loop invariant ties the prefix-emitted matrix to
  `Spec.FrodoKEM.Unpack` applied to the consumed bytes; the full FC
  equation (`toMatrixQ out_final = Unpack sl input`) is the leaf
  conclusion.

  Bridge: same `bitReverseLow_u16_eq_bigEndianBits` plus its dual.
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

/- ## Inner loop: refill `bits` to ≥ `d` (consume input bytes) -/

@[step]
private theorem frodo_unpack_loop0_loop0.spec
    (input : Slice Std.U8) (d : Std.U8) (buffer : Std.U32) (bits : Std.U8)
    (in_idx : Std.Usize)
    (hd_lo : 1 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hbits_hi : bits.val ≤ d.val + 7)
    (hbound : ∀ k : ℕ, bits.val + 8 * k < d.val →
              in_idx.val + k < input.length) :
    frodokem.frodo_unpack_loop0_loop0 input d buffer bits in_idx
      ⦃ (_buffer' : Std.U32) (bits' : Std.U8) (in_idx' : Std.Usize) =>
        bits'.val ≥ d.val ∧
        bits'.val < d.val + 8 ∧
        ∃ k : ℕ, bits'.val = bits.val + 8 * k ∧
                  in_idx'.val = in_idx.val + k ⦄ := by
  rw [frodokem.frodo_unpack_loop0_loop0.eq_def]
  split
  case isTrue hlt =>
    have hlt' : bits.val < d.val := by scalar_tac
    have hidx_bound := hbound 0 (by scalar_tac)
    step as ⟨ _elem ⟩
    step
    step as ⟨ _i1 ⟩
    step as ⟨ _i2 ⟩
    step as ⟨ _buffer1 ⟩
    step as ⟨ in_idx1, hidx1 ⟩
    step as ⟨ bits1, hbits1 ⟩
    have hbound' : ∀ k : ℕ, bits1.val + 8 * k < d.val →
                   in_idx1.val + k < input.length := by
      intro k hk
      have := hbound (k + 1) (by scalar_tac)
      scalar_tac
    step as ⟨ _buffer', _bits', _in_idx', hge2, hlt2, k', hbits2, hidx2 ⟩
    refine ⟨ by scalar_tac, by scalar_tac, k' + 1, by scalar_tac, by scalar_tac ⟩
  case isFalse hge =>
    exact ⟨ by scalar_tac, by scalar_tac, 0, by scalar_tac, by scalar_tac ⟩
  termination_by d.val - bits.val
  decreasing_by scalar_tac

/- ## Inner-loop value spec (`spec_val`)

Strengthens `frodo_unpack_loop0_loop0.spec` with the per-bit invariant that
`buffer`'s low `bits` bits correspond to the abstract `unpackBit` stream
starting at `base = in_idx * 8 - bits`. -/

/- Flat-bit abstraction for the Unpack decode bitstream.
Position `p` corresponds to `getLsbD(input[p/8], 7 - p%8)`, i.e. the
big-endian bit `p%8` of byte `p/8`. Returns `false` out of bounds. -/
def unpackBit (input : Slice Std.U8) (p : Nat) : Bool :=
  if h : p / 8 < input.length then
    (input.val[p / 8]'(by scalar_tac)).bv.getLsbD (7 - p % 8)
  else false

private theorem frodo_unpack_loop0_loop0.spec_val
    (input : Slice Std.U8) (d : Std.U8) (buffer : Std.U32) (bits : Std.U8)
    (in_idx : Std.Usize)
    (hd_lo : 1 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hbits_hi : bits.val ≤ d.val + 7)
    (hbound : ∀ k : ℕ, bits.val + 8 * k < d.val →
              in_idx.val + k < input.length)
    (hbase : in_idx.val * 8 ≥ bits.val)
    (hbuf_inv : ∀ j, j < bits.val →
      buffer.bv.getLsbD j = unpackBit input (in_idx.val * 8 - bits.val + j))
    (hbuf_clean : ∀ j, bits.val ≤ j → j < 32 → buffer.bv.getLsbD j = false) :
    frodokem.frodo_unpack_loop0_loop0 input d buffer bits in_idx
      ⦃ (buffer' : Std.U32) (bits' : Std.U8) (in_idx' : Std.Usize) =>
        bits'.val ≥ d.val ∧
        bits'.val < d.val + 8 ∧
        (∃ k : ℕ, bits'.val = bits.val + 8 * k ∧
                   in_idx'.val = in_idx.val + k) ∧
        in_idx'.val * 8 ≥ bits'.val ∧
        (∀ j, j < bits'.val →
          buffer'.bv.getLsbD j =
            unpackBit input (in_idx'.val * 8 - bits'.val + j)) ∧
        (∀ j, bits'.val ≤ j → j < 32 → buffer'.bv.getLsbD j = false) ⦄ := by
  rw [frodokem.frodo_unpack_loop0_loop0.eq_def]
  split
  case isTrue hlt =>
    have hlt' : bits.val < d.val := by scalar_tac
    have hidx_bound := hbound 0 (by scalar_tac)
    step as ⟨ elem, helem ⟩
    step with reverse_byte_bits.val as ⟨ b, hb_val ⟩
    step as ⟨ i1, hi1 ⟩
    have hi1_bv : i1.bv = BitVec.setWidth 32 b.bv := by
      rw [hi1]; exact Std.UScalar.cast_bv_eq .U32 b
    step as ⟨ i2, _, hi2_bv ⟩
    step as ⟨ buffer1, _, hbuf1_bv ⟩
    step as ⟨ in_idx1, hidx1 ⟩
    step as ⟨ bits1, hbits1 ⟩
    have hbuf1_low : ∀ j, j < bits.val →
        buffer1.bv.getLsbD j = buffer.bv.getLsbD j := by
      intro j hj
      simp only [hbuf1_bv, BitVec.getLsbD_or, hi2_bv, BitVec.getLsbD_shiftLeft,
        hi1_bv, BitVec.getLsbD_setWidth]
      simp [show ¬(bits.val ≤ j) from by scalar_tac]
    have hbuf1_mid : ∀ j, bits.val ≤ j → j < bits.val + 8 →
        buffer1.bv.getLsbD j = b.bv.getLsbD (j - bits.val) := by
      intro j hj_lo hj_hi
      have hj32 : j < 32 := by scalar_tac
      have hbuf_j := hbuf_clean j hj_lo hj32
      simp only [hbuf1_bv, BitVec.getLsbD_or, hbuf_j, Bool.false_or,
        hi2_bv, BitVec.getLsbD_shiftLeft, hi1_bv, BitVec.getLsbD_setWidth]
      simp [hj32, show ¬(j < bits.val) from by scalar_tac,
            show (j - bits.val) < 32 from by scalar_tac]
    have hbuf1_high : ∀ j, bits.val + 8 ≤ j → j < 32 →
        buffer1.bv.getLsbD j = false := by
      intro j hj_lo hj_hi
      have hbuf_j := hbuf_clean j (by scalar_tac) hj_hi
      have hb_oor : b.bv.getLsbD (j - bits.val) = false :=
        BitVec.getLsbD_of_ge b.bv (j - bits.val) (by scalar_tac)
      simp only [hbuf1_bv, BitVec.getLsbD_or, hbuf_j, Bool.false_or,
        hi2_bv, BitVec.getLsbD_shiftLeft, hi1_bv, BitVec.getLsbD_setWidth]
      simp [hj_hi, show ¬(j < bits.val) from by scalar_tac,
            show (j - bits.val) < 32 from by scalar_tac, hb_oor]
    have hbase_addr : ∀ j, in_idx1.val * 8 - bits1.val + j =
        in_idx.val * 8 - bits.val + j := by
      intro j
      have : (in_idx.val + 1) * 8 = in_idx.val * 8 + 8 := by ring
      rw [hidx1, hbits1, this]; scalar_tac
    have hbuf_inv1 : ∀ j, j < bits1.val →
        buffer1.bv.getLsbD j =
          unpackBit input (in_idx1.val * 8 - bits1.val + j) := by
      intro j hj
      rw [hbase_addr]
      by_cases hjb : j < bits.val
      · exact (hbuf1_low j hjb).trans (hbuf_inv j hjb)
      · have hj_lo : bits.val ≤ j := by scalar_tac
        have hj_hi : j < bits.val + 8 := by scalar_tac
        rw [hbuf1_mid j hj_lo hj_hi, hb_val]
        have hk_lt8 : j - bits.val < 8 := by scalar_tac
        simp only [BitVec.getLsbD_reverse, BitVec.getMsbD, hk_lt8]
        have hpos_eq : in_idx.val * 8 - bits.val + j =
            8 * in_idx.val + (j - bits.val) := by
          have : in_idx.val * 8 = 8 * in_idx.val := by ring
          rw [this]; scalar_tac
        have h_in : in_idx.val < input.length := hidx_bound
        simp only [unpackBit, hpos_eq,
          Nat.mul_add_div (by scalar_tac : 0 < 8), Nat.div_eq_of_lt hk_lt8, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt8]
        simp [h_in, ← helem]
    have hbuf_clean1 : ∀ j, bits1.val ≤ j → j < 32 →
        buffer1.bv.getLsbD j = false := by
      intro j hj_lo hj_hi; exact hbuf1_high j (by scalar_tac) hj_hi
    have hbound' : ∀ k : ℕ, bits1.val + 8 * k < d.val →
                   in_idx1.val + k < input.length := by
      intro k hk
      have := hbound (k + 1) (by scalar_tac)
      scalar_tac
    apply Aeneas.Std.WP.spec_mono
    · exact frodo_unpack_loop0_loop0.spec_val input d buffer1 bits1 in_idx1
        hd_lo hd_hi (by scalar_tac) hbound'
        (by have : (in_idx.val + 1) * 8 = in_idx.val * 8 + 8 := by ring
            rw [hidx1, hbits1, this]; scalar_tac)
        hbuf_inv1 hbuf_clean1
    · rintro ⟨ buffer', bits', in_idx' ⟩
        ⟨ hge', hlt', ⟨ k', hbits', hidx' ⟩, hbase', hbuf_inv', hbuf_clean' ⟩
      exact ⟨ hge', hlt', ⟨ k' + 1, by scalar_tac, by scalar_tac ⟩,
             hbase', hbuf_inv', hbuf_clean' ⟩
  case isFalse hge =>
    exact ⟨ by scalar_tac, by scalar_tac, ⟨ 0, by scalar_tac, by scalar_tac ⟩,
           hbase, hbuf_inv, hbuf_clean ⟩
  termination_by d.val - bits.val
  decreasing_by scalar_tac

/- If all bits at positions ≥ d are false, then the value is < 2^d. -/
private theorem val_lt_two_pow_of_high_bits_false (x : Std.U16) (d : Nat)
    (h : ∀ k, d ≤ k → x.bv.getLsbD k = false) :
    x.val < 2 ^ d := by
  have hx_tb : ∀ k, d ≤ k → x.val.testBit k = false := by
    intro k hk
    have := h k hk
    simp [BitVec.getLsbD, Std.UScalar.bv_toNat] at this
    exact this
  apply Nat.lt_of_testBit d
  · exact hx_tb d (Nat.le_refl d)
  · simp
  · intro j hj
    rw [hx_tb j (by scalar_tac)]
    simp [show d ≠ j by scalar_tac]

/- ## Outer loop: emit one `u16` per iteration -/

/-- **Spec for `frodo_unpack_loop0`** — outer loop, structural invariants.

Maintains `in_idx * 8 = iter.start * d + bits` plus length preservation. -/
@[step]
theorem frodo_unpack_loop0.spec
    (iter : core.ops.range.Range Std.Usize)
    (out : Slice Std.U16) (input : Slice Std.U8) (d : Std.U8)
    (buffer : Std.U32) (bits : Std.U8) (in_idx : Std.Usize)
    (hd_lo : 8 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hiter : iter.start.val ≤ iter.«end».val)
    (hend : iter.«end».val = out.length)
    (hinv : in_idx.val * 8 = iter.start.val * d.val + bits.val)
    (hbits : bits.val ≤ d.val + 7)
    (hin_idx : in_idx.val ≤ input.length)
    (halign : out.length * d.val = input.length * 8) :
    frodokem.frodo_unpack_loop0 iter out input d buffer bits in_idx
      ⦃ (out' : Slice Std.U16) (bits' : Std.U8) (in_idx' : Std.Usize) =>
          out'.length = out.length ∧
          in_idx'.val * 8 = out.length * d.val + bits'.val ∧
          bits'.val ≤ d.val + 7 ∧
          in_idx'.val ≤ input.length ⦄ := by
  rw [frodokem.frodo_unpack_loop0.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have hinner_bound : ∀ k : ℕ, bits.val + 8 * k < d.val →
                        in_idx.val + k < input.length := by
      intro k hk
      have hkey : (in_idx.val + k) * 8 < input.length * 8 := by
        calc (in_idx.val + k) * 8
            = in_idx.val * 8 + 8 * k := by ring
          _ = (iter.start.val * d.val + bits.val) + 8 * k := by rw [hinv]
          _ = iter.start.val * d.val + (bits.val + 8 * k) := by ring
          _ < iter.start.val * d.val + d.val := by scalar_tac
          _ = (iter.start.val + 1) * d.val := by ring
          _ ≤ out.length * d.val := by
            have hle : iter.start.val + 1 ≤ out.length := by scalar_tac
            exact Nat.mul_le_mul_right d.val hle
          _ = input.length * 8 := halign
      exact Nat.lt_of_mul_lt_mul_right hkey
    step as ⟨ _buffer1, bits1, in_idx1, hge_d, hlt_d8, k, hbits1, hidx1 ⟩
    step as ⟨ pow_d ⟩
    step as ⟨ _mask ⟩
    · have hpow_eq : pow_d.val = 1 <<< d.val % Std.U32.size := by assumption
      simp only [Nat.shiftLeft_eq] at hpow_eq
      have h2_16 : (2 : ℕ) ^ d.val ≤ 2 ^ 16 :=
        Nat.pow_le_pow_right (by scalar_tac) hd_hi
      have h_lt : 1 * 2 ^ d.val < Std.U32.size := by
        have hu32 : Std.U32.size = 2 ^ 32 := by native_decide
        scalar_tac
      rw [hpow_eq, Nat.mod_eq_of_lt h_lt]
      simp only [one_mul]
      exact Nat.one_le_two_pow
    step as ⟨ _i2 ⟩
    step as ⟨ _v ⟩
    step as ⟨ _buffer2 ⟩
    step as ⟨ bits2, _hbits2_eq ⟩
    step
    step as ⟨ s, hs_len ⟩
    have hinv' : in_idx1.val * 8 = iter1.start.val * d.val + bits2.val := by
      rw [hstart']
      calc in_idx1.val * 8
          = (in_idx.val + k) * 8 := by rw [hidx1]
        _ = in_idx.val * 8 + 8 * k := by ring
        _ = (iter.start.val * d.val + bits.val) + 8 * k := by rw [hinv]
        _ = iter.start.val * d.val + (bits.val + 8 * k) := by ring
        _ = iter.start.val * d.val + bits1.val := by rw [hbits1]
        _ = iter.start.val * d.val + (bits2.val + d.val) := by scalar_tac
        _ = (iter.start.val + 1) * d.val + bits2.val := by ring
    have hbits' : bits2.val ≤ d.val + 7 := by scalar_tac
    have hin_idx' : in_idx1.val ≤ input.length := by
      have hbits2_lt : bits2.val < 8 := by scalar_tac
      have h1 : in_idx1.val * 8 ≤ input.length * 8 + 7 := by
        have hstart_eq : iter1.start.val = iter.start.val + 1 := hstart'
        calc in_idx1.val * 8
            = iter1.start.val * d.val + bits2.val := hinv'
          _ ≤ out.length * d.val + 7 := by
            rw [hstart_eq]
            have hle : iter.start.val + 1 ≤ out.length := by scalar_tac
            have hmul := Nat.mul_le_mul_right d.val hle
            scalar_tac
          _ = input.length * 8 + 7 := by rw [halign]
      by_contra h_contra
      push Not at h_contra
      have hge1 : in_idx1.val ≥ input.length + 1 := by scalar_tac
      have hge8 : in_idx1.val * 8 ≥ (input.length + 1) * 8 := by scalar_tac
      scalar_tac
    apply Aeneas.Std.WP.spec_mono
    · have hs_len' : s.length = out.length := by rw [hs_len]; simp
      exact frodo_unpack_loop0.spec iter1 s input d _buffer2 bits2 in_idx1
        hd_lo hd_hi (by scalar_tac) (by rw [hend', hs_len']; exact hend)
        hinv' hbits' hin_idx' (by rw [hs_len']; exact halign)
    · rintro ⟨ out', bits', in_idx' ⟩ ⟨ hlen_s, hinv_f, hbits_f, hidx_f ⟩
      have hs_eq : s.length = out.length := by rw [hs_len]; simp
      rw [hs_eq] at hlen_s hinv_f
      exact ⟨ hlen_s, hinv_f, hbits_f, hidx_f ⟩
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only []
    have hinv_eq : in_idx.val * 8 = out.length * d.val + bits.val := by
      have heq : iter.start.val = out.length := by scalar_tac
      rw [heq] at hinv; exact hinv
    exact ⟨ rfl, hinv_eq, hbits, hin_idx ⟩
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

/-- **Spec for `frodo_unpack_loop0`** — value-tracking strengthening.

Strengthens `frodo_unpack_loop0.spec` with the per-byte invariant: after
the loop, every output U16 element matches `unpackBit` at the right
positions, and every element has `.val < 2 ^ d`.
Ported from Son's `frodo_unpack_loop0.spec_gen_val` (PackUnpack.lean L1165). -/
private theorem frodo_unpack_loop0.spec_gen_val
    (iter : core.ops.range.Range Std.Usize)
    (out : Slice Std.U16) (input : Slice Std.U8) (d : Std.U8)
    (buffer : Std.U32) (bits : Std.U8) (in_idx : Std.Usize)
    (hd_lo : 8 ≤ d.val) (hd_hi : d.val ≤ 16)
    (hiter : iter.start.val ≤ iter.«end».val)
    (hend : iter.«end».val = out.length)
    (hinv : in_idx.val * 8 = iter.start.val * d.val + bits.val)
    (hbits : bits.val ≤ d.val + 7)
    (hin_idx : in_idx.val ≤ input.length)
    (halign : out.length * d.val = input.length * 8)
    (hbuf_inv : ∀ j, j < bits.val →
      buffer.bv.getLsbD j = unpackBit input (iter.start.val * d.val + j))
    (hbuf_clean : ∀ j, bits.val ≤ j → j < 32 → buffer.bv.getLsbD j = false)
    (hout_inv : ∀ idx (h_idx : idx < iter.start.val) k (_h_k : k < d.val),
      (out.val[idx]'(by scalar_tac)).bv.getLsbD k =
        (decide (k < d.val) &&
          unpackBit input (idx * d.val + (d.val - 1 - k))))
    (hout_bound : ∀ idx (h_idx : idx < iter.start.val),
      (out.val[idx]'(by scalar_tac)).val < 2 ^ d.val) :
    frodokem.frodo_unpack_loop0 iter out input d buffer bits in_idx
      ⦃ (out' : Slice Std.U16) (bits' : Std.U8) (in_idx' : Std.Usize) =>
        out'.length = out.length ∧
        in_idx'.val * 8 = out.length * d.val + bits'.val ∧
        bits'.val ≤ d.val + 7 ∧
        in_idx'.val ≤ input.length ∧
        (∀ idx (h_idx : idx < out'.length) k (_h_k : k < d.val),
          (out'.val[idx]'(by scalar_tac)).bv.getLsbD k =
            (decide (k < d.val) &&
              unpackBit input (idx * d.val + (d.val - 1 - k)))) ∧
        (∀ idx (h_idx : idx < out'.length),
          (out'.val[idx]'(by scalar_tac)).val < 2 ^ d.val) ⦄ := by
  rw [frodokem.frodo_unpack_loop0.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have hbound_inner : ∀ k : ℕ, bits.val + 8 * k < d.val →
        in_idx.val + k < input.length := by
      intro k hk
      have hkey : (in_idx.val + k) * 8 < input.length * 8 := by
        calc (in_idx.val + k) * 8
            = in_idx.val * 8 + 8 * k := by ring
          _ = (iter.start.val * d.val + bits.val) + 8 * k := by rw [hinv]
          _ = iter.start.val * d.val + (bits.val + 8 * k) := by ring
          _ < iter.start.val * d.val + d.val := by scalar_tac
          _ = (iter.start.val + 1) * d.val := by ring
          _ ≤ out.length * d.val := by
            have hle : iter.start.val + 1 ≤ out.length := by scalar_tac
            exact Nat.mul_le_mul_right d.val hle
          _ = input.length * 8 := halign
      exact Nat.lt_of_mul_lt_mul_right hkey
    have hbase_eq : in_idx.val * 8 - bits.val = iter.start.val * d.val := by
      scalar_tac
    step with frodo_unpack_loop0_loop0.spec_val as
      ⟨ buffer1, bits1, in_idx1, hge_d, hlt_d8, k, hbits1, hidx1, hbase_ge,
        hbuf1_inv, hbuf1_clean ⟩
    step as ⟨ pow_d ⟩
    step as ⟨ mask ⟩
    · have hpow_eq : pow_d.val = 1 <<< d.val % Std.U32.size := by assumption
      simp only [Nat.shiftLeft_eq] at hpow_eq
      have h2_16 : (2 : ℕ) ^ d.val ≤ 2 ^ 16 :=
        Nat.pow_le_pow_right (by scalar_tac) hd_hi
      have h_lt : 1 * 2 ^ d.val < Std.U32.size := by
        have hu32 : Std.U32.size = 2 ^ 32 := by native_decide
        scalar_tac
      rw [hpow_eq, Nat.mod_eq_of_lt h_lt]
      simp only [one_mul]
      exact Nat.one_le_two_pow
    step as ⟨ i2, _, hi2_bv ⟩
    step as ⟨ v, hv_eq ⟩
    step as ⟨ buffer2, _, hbuf2_bv ⟩
    step as ⟨ bits2, hbits2 ⟩
    step with reverse_low_bits.val as ⟨ i3, hi3_val ⟩
    step as ⟨ s, hs_len ⟩
    have hbase1_eq : in_idx1.val * 8 - bits1.val = iter.start.val * d.val := by
      have h_eq1 : in_idx1.val * 8 = in_idx.val * 8 + 8 * k := by
        have : (in_idx.val + k) * 8 = in_idx.val * 8 + 8 * k := by ring
        rw [hidx1, this]
      rw [h_eq1, hbits1]; scalar_tac
    -- i2 = buffer1 &&& mask, mask has low d bits set
    have hmask_val : mask.val = 2 ^ d.val - 1 := by
      have hp : pow_d.val = 1 <<< d.val % Std.U32.size := by assumption
      simp only [Nat.shiftLeft_eq, one_mul] at hp
      have hmask_eq : mask.val = pow_d.val - 1 := by assumption
      rw [hmask_eq, hp, Nat.mod_eq_of_lt]
      have hu32 : Std.U32.size = 2 ^ 32 := by native_decide
      have h2_16 : (2 : ℕ) ^ d.val ≤ 2 ^ 16 :=
        Nat.pow_le_pow_right (by scalar_tac) hd_hi
      scalar_tac
    have hi2_low : ∀ j, j < d.val →
        i2.bv.getLsbD j = buffer1.bv.getLsbD j := by
      intro j hj
      simp only [hi2_bv, BitVec.getLsbD_and]
      suffices hmask : mask.bv.getLsbD j = true by simp [hmask]
      simp only [BitVec.getLsbD, Std.UScalar.bv_toNat, hmask_val]
      exact Aeneas.SimpScalar.Nat.testBit_two_pow_sub_one_of_lt d.val j hj
    have hi2_high : ∀ j, d.val ≤ j → j < 32 →
        i2.bv.getLsbD j = false := by
      intro j hj_lo hj_hi
      simp only [hi2_bv, BitVec.getLsbD_and]
      have hmask_j : mask.bv.getLsbD j = false := by
        simp only [BitVec.getLsbD, Std.UScalar.bv_toNat, hmask_val]
        by_cases hjlt : j < 32
        · have : 2 ^ d.val - 1 < 2 ^ j := by
            have h1 : 2 ^ d.val ≤ 2 ^ j := Nat.pow_le_pow_right (by scalar_tac) hj_lo
            scalar_tac
          exact Nat.testBit_lt_two_pow this
        · scalar_tac
      simp [hmask_j]
    have hv_bv : v.bv = BitVec.setWidth 16 i2.bv := by
      rw [hv_eq]; exact Std.UScalar.cast_bv_eq .U16 i2
    have hi3_chain : ∀ k, k < d.val →
        i3.bv.getLsbD k =
          (decide (k < d.val) &&
            unpackBit input (iter.start.val * d.val + (d.val - 1 - k))) := by
      intro k hk
      rw [hi3_val k]
      simp [hk]
      have hdk : d.val - 1 - k < d.val := by scalar_tac
      rw [hv_bv, BitVec.getLsbD_setWidth]
      simp only [show d.val - 1 - k < 16 from by scalar_tac, decide_true, Bool.true_and]
      rw [hi2_low (d.val - 1 - k) hdk]
      have h := hbuf1_inv (d.val - 1 - k) (by scalar_tac : d.val - 1 - k < bits1.val)
      rw [hbase1_eq] at h
      exact h
    have hi3_high : ∀ k, d.val ≤ k → i3.bv.getLsbD k = false := by
      intro k hk
      have := hi3_val k
      simp [show ¬(k < d.val) from by scalar_tac] at this
      exact this
    have hinv' : in_idx1.val * 8 = (iter.start.val + 1) * d.val + bits2.val := by
      have h1 : in_idx1.val * 8 = iter.start.val * d.val + bits1.val := by
        have hm : (in_idx.val + k) * 8 = in_idx.val * 8 + 8 * k := by ring
        rw [hidx1, hm, hinv, hbits1]; ring
      have h2 : bits1.val = bits2.val + d.val := by scalar_tac
      rw [h1, h2]; ring
    have hbits' : bits2.val ≤ d.val + 7 := by scalar_tac
    have hin_idx' : in_idx1.val ≤ input.length := by
      have hbits2_lt : bits2.val < 8 := by scalar_tac
      have h1 : in_idx1.val * 8 ≤ input.length * 8 + 7 := by
        calc in_idx1.val * 8
            = (iter.start.val + 1) * d.val + bits2.val := hinv'
          _ ≤ out.length * d.val + 7 := by
            have hle : iter.start.val + 1 ≤ out.length := by scalar_tac
            have := Nat.mul_le_mul_right d.val hle
            scalar_tac
          _ = input.length * 8 + 7 := by rw [halign]
      by_contra h_contra
      push Not at h_contra
      have hge1 : in_idx1.val ≥ input.length + 1 := by scalar_tac
      have hge8 : in_idx1.val * 8 ≥ (input.length + 1) * 8 := by scalar_tac
      scalar_tac
    have hs_length : s.length = out.length := by rw [hs_len]; simp
    have hbuf2_inv : ∀ j, j < bits2.val →
        buffer2.bv.getLsbD j = unpackBit input ((iter.start.val + 1) * d.val + j) := by
      intro j hj
      simp only [hbuf2_bv, BitVec.getLsbD_ushiftRight]
      have hj_lt : d.val + j < bits1.val := by scalar_tac
      have h := hbuf1_inv (d.val + j) hj_lt
      rw [hbase1_eq] at h
      rw [show iter.start.val * d.val + (d.val + j) =
            (iter.start.val + 1) * d.val + j from by ring] at h
      exact h
    have hbuf2_clean : ∀ j, bits2.val ≤ j → j < 32 →
        buffer2.bv.getLsbD j = false := by
      intro j hj_lo hj_hi
      simp only [hbuf2_bv, BitVec.getLsbD_ushiftRight]
      by_cases h32 : d.val + j < 32
      · exact hbuf1_clean (d.val + j) (by scalar_tac) h32
      · exact BitVec.getLsbD_of_ge buffer1.bv (d.val + j) (by scalar_tac)
    have hs_val_eq : s.val = out.val.set iter.start.val i3 := by
      rw [hs_len, Slice.set_val_eq]
    have hs_val_len : s.val.length = out.length := by rw [hs_val_eq]; simp
    have hout_inv' : ∀ idx (h_idx : idx < iter.start.val + 1) k (_h_k : k < d.val),
        (s.val[idx]'(by rw [hs_val_len]; scalar_tac)).bv.getLsbD k =
          (decide (k < d.val) &&
            unpackBit input (idx * d.val + (d.val - 1 - k))) := by
      intro idx hidx k hk
      by_cases heq : idx = iter.start.val
      · subst heq
        have hsval : s.val[iter.start.val]'(by rw [hs_val_len]; scalar_tac) = i3 := by
          simp [hs_val_eq, List.getElem_set_self]
        rw [hsval]
        exact hi3_chain k hk
      · have hidx' : idx < iter.start.val := by scalar_tac
        have hsval : s.val[idx]'(by rw [hs_val_len]; scalar_tac) =
            out.val[idx]'(by scalar_tac) := by
          simp [hs_val_eq, Ne.symm heq]
        rw [hsval]
        exact hout_inv idx hidx' k hk
    have hout_bound' : ∀ idx (h_idx : idx < iter.start.val + 1),
        (s.val[idx]'(by rw [hs_val_len]; scalar_tac)).val < 2 ^ d.val := by
      intro idx hidx
      by_cases heq : idx = iter.start.val
      · subst heq
        have hsval : s.val[iter.start.val]'(by rw [hs_val_len]; scalar_tac) = i3 := by
          simp [hs_val_eq, List.getElem_set_self]
        rw [hsval]
        apply val_lt_two_pow_of_high_bits_false
        intro k hk; exact hi3_high k hk
      · have hidx' : idx < iter.start.val := by scalar_tac
        have hsval : s.val[idx]'(by rw [hs_val_len]; scalar_tac) =
            out.val[idx]'(by scalar_tac) := by
          simp [hs_val_eq, Ne.symm heq]
        rw [hsval]
        exact hout_bound idx hidx'
    apply Aeneas.Std.WP.spec_mono
    · exact frodo_unpack_loop0.spec_gen_val iter1 s input d buffer2 bits2 in_idx1
        hd_lo hd_hi (by scalar_tac) (by rw [hend', hend, ← hs_length])
        (by rw [hstart']; exact hinv') hbits' hin_idx'
        (by rw [hs_length]; exact halign)
        (fun j hj => by rw [hstart']; exact hbuf2_inv j hj)
        hbuf2_clean
        (by intro idx hidx k hk
            rw [hstart'] at hidx
            have h := hout_inv' idx hidx k hk
            convert h using 2)
        (by intro idx hidx
            rw [hstart'] at hidx
            have h := hout_bound' idx hidx
            convert h using 2)
    · rintro ⟨ out', bits', in_idx' ⟩ ⟨ hlen_s, hinv_f, hbits_f, hidx_f, hout_f, hbound_f ⟩
      rw [hs_length] at hlen_s hinv_f
      refine ⟨ hlen_s, hinv_f, hbits_f, hidx_f, ?_, ?_ ⟩
      · intro idx hidx k hk
        have h := hout_f idx hidx k hk
        convert h using 2
      · intro idx hidx
        have h := hbound_f idx hidx
        convert h using 2
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only []
    have hinv_eq : in_idx.val * 8 = out.length * d.val + bits.val := by
      have heq : iter.start.val = out.length := by scalar_tac
      rw [heq] at hinv; exact hinv
    refine ⟨ rfl, hinv_eq, hbits, hin_idx, ?_, ?_ ⟩
    · intro idx hidx k hk
      exact hout_inv idx (by scalar_tac) k hk
    · intro idx hidx
      exact hout_bound idx (by scalar_tac)
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

/- **Spec-side characterization of `Unpack`**: the `(i, j)` cell of
`Unpack sl bits h_8` equals the big-endian `D`-bit decode of
`bits[(i*n2+j)*D ..< (i*n2+j+1)*D]`, as a `ZMod q` value.

Two helpers compose to give the wrapper `frodo_unpack.spec`:
* `Unpack_getElem` (below): characterizes `(Unpack sl bits)[i][j]` as
  the cast `ZMod q` of an inner big-endian decode foldl over `D sl` bits.
* `Unpack_cell_eq` (below): bridges `u16ToZq sl out_f[i*n2+j]` (the LHS of
  `toMatrixQ ... = Unpack ...`) to the spec-side cell via a `Fin.rev` sum
  re-indexing. -/

set_option maxHeartbeats 16000000 in
/-- Cell-formula for `Spec.FrodoKEM.Unpack`: cell `(i, j)` of `Unpack sl bytes h_8`
equals the cast `ZMod (q sl)` of the inner big-endian decode foldl over `D sl` bits.

Strict form: indexed reads use `[]'(composite_idx_lt …)` with bound proofs from
`i < n1`, `j < n2`, `k < D sl` — no `[]!`.  Mirrors `Encode_getElem`
(Conversions.lean) via the shared `encode_triple_foldl_get` helper. -/
theorem Unpack_getElem (sl : SecurityLevel) {n1 n2 : ℕ}
    (bytes : 𝔹 (D sl * n1 * n2 / 8)) (h_8 : 8 ∣ D sl * n1 * n2)
    (i j : ℕ) (hi : i < n1) (hj : j < n2) :
    ((Spec.FrodoKEM.Unpack sl bytes h_8)[i]'hi)[j]'hj =
      ((List.foldl
        (fun (b : ℕ) (x_2 : {a // a ∈ List.range' 0 (D sl)}) =>
          b + ((Vector.cast (Nat.mul_div_cancel' h_8)
              (Spec.FrodoKEM.bytesToBitsBE bytes))[(i * n2 + j) * D sl + x_2.val]'(by
                exact Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ hi hj
                  (by have := (List.mem_range'_1.mp x_2.property).2; grind))).toNat
            * 2 ^ (D sl - 1 - x_2.val))
        0 (List.range' 0 (D sl)).attach : ℕ) : ZMod (q sl)) := by
  unfold Spec.FrodoKEM.Unpack
  simp only [_root_.Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range',
             Std.Legacy.Range.size, bind_pure, pure_bind,
             List.forIn'_pure_yield_eq_foldl, Spec.FrodoKEM.MatrixQ.update,
             Nat.div_one, tsub_zero, add_tsub_cancel_right]
  simp only [pure]
  have h_outer_bound : ∀ x ∈ List.range' 0 n1, x < n1 := by
    intro x hx; have := List.mem_range'_1.mp hx; grind
  have h_middle_bound : ∀ x ∈ List.range' 0 n2, x < n2 := by
    intro x hx; have := List.mem_range'_1.mp hx; grind
  have h_i_mem : i ∈ List.range' 0 n1 := by apply List.mem_range'_1.mpr; grind
  have h_j_mem : j ∈ List.range' 0 n2 := by apply List.mem_range'_1.mpr; grind
  rw [encode_triple_foldl_get (n := n1) (m := n2)
        i j hi hj h_outer_bound h_middle_bound h_i_mem h_j_mem
        (g := fun (x : {a // a ∈ List.range' 0 n1})
                  (x_1 : {a // a ∈ List.range' 0 n2}) =>
          ((List.foldl
            (fun (b : ℕ) (x_2 : {a // a ∈ List.range' 0 (D sl)}) => b +
              ((Vector.cast (Nat.mul_div_cancel' h_8)
                  (Spec.FrodoKEM.bytesToBitsBE bytes))[(x.val * n2 + x_1.val) * D sl + x_2.val]'(by
                have hx_lt := h_outer_bound _ x.property
                have hx_1_lt := h_middle_bound _ x_1.property
                exact Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ hx_lt hx_1_lt
                  (by have := (List.mem_range'_1.mp x_2.property).2; grind))).toNat
              * 2 ^ (D sl - 1 - x_2.val)) 0 (List.range' 0 (D sl)).attach : ℕ) : ZMod (q sl)))]

set_option maxHeartbeats 16000000 in
/-- **Spec-side characterization of `Unpack`**: the `(i, j)` cell of
`Unpack sl bits h_8` equals the big-endian `D`-bit decode of
`bits[(i*n2+j)*D ..< (i*n2+j+1)*D]`, as a `ZMod q` value.

When the per-cell bits agree (`out_f[idx].bv.getLsbD k = bits[idx*D + (D-1-k)]` for
`k < D`) and each cell is bounded (`out_f[idx].val < 2^D`), then
`u16ToZq sl out_f[idx]` matches `(Unpack sl bits)[i][j]` exactly. -/
private theorem Unpack_cell_eq
    (sl : SecurityLevel) {n1 n2 : ℕ} (_h_n1_pos : 0 < n1) (_h_n2_pos : 0 < n2)
    (input : Slice Std.U8) (h_input_len : input.length = D sl * n1 * n2 / 8)
    (h_8 : 8 ∣ D sl * n1 * n2)
    (out_f : Slice Std.U16) (h_out_f_len : out_f.length = n1 * n2)
    (h_cell_bits : ∀ idx (h_idx : idx < out_f.length) k (_h_k : k < D sl),
      (out_f.val[idx]'(by show idx < out_f.length; exact h_idx)).bv.getLsbD k =
        unpackBit input (idx * D sl + (D sl - 1 - k)))
    (h_cell_bound : ∀ idx (h_idx : idx < out_f.length),
      (out_f.val[idx]'(by show idx < out_f.length; exact h_idx)).val < 2 ^ D sl) :
    toMatrixQ sl (sliceToMatrixU16 out_f h_out_f_len) =
      Unpack sl ((input.toSpec _ h_input_len).cast (by simp)) h_8 := by
  have h_D_pos : 0 < D sl := by cases sl <;> decide
  have h_D_le_16 : D sl ≤ 16 := by cases sl <;> decide
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  rw [toMatrixQ_getElem, sliceToMatrixU16_getElem]
  have h_idx_lt : i * n2 + j < out_f.length := by
    rw [h_out_f_len]; exact Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ hi hj
  rw [u16ToZq_as_low_bits sl ((out_f.val[i * n2 + j]'h_idx_lt))]
  rw [Unpack_getElem sl ((input.toSpec _ h_input_len).cast (by simp)) h_8 i j hi hj]
  -- Strip the .attach foldl into a Nat-valued Finset sum.
  rw [FoldlHelpers.foldl_attach_bdep_eq_sum (f := fun (k : ℕ) (h_k : k < D sl) =>
    ((Vector.cast (Nat.mul_div_cancel' h_8) (Spec.FrodoKEM.bytesToBitsBE
        (Vector.cast (by simp) (input.toSpec _ h_input_len))))[(i * n2 + j) * D sl + k]'(by
      exact Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ hi hj h_k)).toNat
    * 2 ^ (D sl - 1 - k))]
  -- Push the ZMod cast through the Nat-valued sum.
  push_cast
  -- Re-index the LHS via Fin.rev so summands align with the RHS.
  rw [← Equiv.sum_comp (Fin.revPerm (n := D sl))
        (fun k : Fin (D sl) =>
          (((out_f.val[i * n2 + j]'h_idx_lt).bv.getLsbD k.val).toNat : ZMod (q sl))
            * (2 : ZMod (q sl)) ^ k.val)]
  -- Per-summand equality.
  apply Finset.sum_congr rfl
  intro k _
  have h_k_lt : k.val < D sl := k.isLt
  have h_rev_lt : D sl - 1 - k.val < D sl := by grind
  have h_rev_val : (Fin.revPerm (n := D sl) k).val = D sl - 1 - k.val := by
    simp [Fin.revPerm, Fin.rev]; grind
  have h_inv_idx : D sl - 1 - (D sl - 1 - k.val) = k.val := by grind
  rw [h_rev_val]
  -- LHS at k: (out_f.bv.getLsbD (D-1-k)).toNat * 2^(D-1-k)
  -- RHS at k: ((bytesToBitsBE ...)[base + k]).toNat * 2^(D-1-k)
  -- They share the 2^(D-1-k) factor; reduce to bit equality.
  congr 2
  -- Bridge: out_f.bv.getLsbD (D-1-k) = (bytesToBitsBE bytes)[base + k]
  rw [h_cell_bits (i * n2 + j) h_idx_lt (D sl - 1 - k.val) h_rev_lt]
  rw [h_inv_idx]
  -- Now: unpackBit input ((i*n2+j) * D sl + k.val) = (bytesToBitsBE ...)[base + k.val]
  have h_pos_lt : (i * n2 + j) * D sl + k.val < D sl * n1 * n2 :=
    Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ hi hj h_k_lt
  have h_pos_lt_8 : (i * n2 + j) * D sl + k.val < 8 * (D sl * n1 * n2 / 8) := by
    rw [Nat.mul_div_cancel' h_8]
    grind
  -- Compute (bytesToBitsBE ...)[p] in closed form.
  rw [show (Vector.cast (Nat.mul_div_cancel' h_8) (Spec.FrodoKEM.bytesToBitsBE
        (Vector.cast (by simp) (input.toSpec _ h_input_len))))[(i * n2 + j) * D sl + k.val]'(by
      exact Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ hi hj h_k_lt)
    = (Spec.FrodoKEM.bytesToBitsBE
        (Vector.cast (by simp) (input.toSpec _ h_input_len)))[(i * n2 + j) * D sl + k.val]'h_pos_lt_8
    from by simp [Vector.getElem_cast]]
  rw [bytesToBitsBE_getElem _ _ h_pos_lt_8]
  -- Now: unpackBit input p = ((Vector.cast _ (input.toSpec _))[p/8]).toNat.testBit (7 - p%8)
  unfold unpackBit
  have h_p_div_lt : ((i * n2 + j) * D sl + k.val) / 8 < input.length := by
    rw [h_input_len]
    rw [Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 8)]
    have : 8 * (D sl * n1 * n2 / 8) = D sl * n1 * n2 := Nat.mul_div_cancel' h_8
    grind
  rw [dif_pos h_p_div_lt]
  -- LHS: (input.val[p/8]).bv.getLsbD (7 - p%8)
  -- RHS: ((Vector.cast _ (input.toSpec _))[p/8]).toNat.testBit (7 - p%8)
  -- (Vector.cast _ v)[i] = v[i] for cast-eq indices; toSpec[i] = (val[i]).bv;
  -- BitVec.toNat.testBit = getLsbD.  The U8→ℕ coercion is `bv.toNat`.
  simp only [Aeneas.Std.Slice.toSpec, sliceToSpecBytes,
             Vector.getElem_cast, Vector.getElem_ofFn]
  rfl

/-- **Spec for `frodo_unpack`** — full FC against `Spec.FrodoKEM.Unpack`.

Three call shapes:
* `out.length = n p * nbar` (decapsulate, for unpacking pk_b);
* `out.length = nbar * nbar` (decapsulate, for unpacking ct_2);
* `out.length = n p * nbar` (encapsulate, same as the first).

Postcondition: `toMatrixQ sl out_final = Unpack sl input.toSpec`. -/
@[step]
theorem frodo_unpack.spec
    (p : Spec.FrodoKEM.Params)
    (out : Slice Std.U16) (input : Slice Std.U8)
    (n1 n2 : ℕ) (h_n1 : 0 < n1) (h_n2 : 0 < n2)
    (h_out_len : out.length = n1 * n2)
    (h_input_len : input.length = D p.sl * n1 * n2 / 8)
    (h_8 : 8 ∣ D p.sl * n1 * n2) :
    frodokem.frodo_unpack p.Inst out input
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = n1 * n2),
            toMatrixQ p.sl (sliceToMatrixU16 out' h_out_len') =
              Unpack p.sl ((input.toSpec _ h_input_len).cast (by simp)) h_8 ∧
            ∀ j (hj : j < out'.length), (out'.val[j]'(by agrind)).val < 2 ^ D p.sl ⦄ := by
  unfold frodokem.frodo_unpack
  have h_D_lo : 8 ≤ D p.sl := by cases p.sl <;> decide
  have h_D_hi : D p.sl ≤ 16 := by cases p.sl <;> decide
  have h_D_pos : 0 < D p.sl := by cases p.sl <;> decide
  -- LOGQ
  step as ⟨ logq, h_logq ⟩
  -- cast to U8
  step as ⟨ d, h_d ⟩
  have h_d_val : d.val = D p.sl := by
    rw [h_d, Std.UScalar.cast_val_eq, h_logq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  -- Loop alignment: input.length * 8 = D * n1 * n2 = out.length * D = out.length * d
  have h_align : out.length * d.val = input.length * 8 := by
    rw [h_d_val, h_out_len, h_input_len, Nat.div_mul_cancel h_8]; ring
  -- Invoke the strengthened loop spec.
  have hloop := frodo_unpack_loop0.spec_gen_val
    { start := 0#usize, «end» := out.len } out input d 0#u32 0#u8 0#usize
    (by rw [h_d_val]; exact h_D_lo)
    (by rw [h_d_val]; exact h_D_hi)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    h_align
    (by intro j hj; simp at hj)
    (by intro j _ _; simp [BitVec.getLsbD_zero])
    (by intro idx h_idx; simp at h_idx)
    (by intro idx h_idx; simp at h_idx)
  step with hloop as
    ⟨ out_f, bits_f, in_idx_f, h_len_f, h_inv_f, h_bits_f, h_idx_f, h_cell_bits, h_cell_bound ⟩
  -- Derive bits_f = 0 and in_idx_f = input.len from invariants.
  have h_bits_zero : bits_f.val = 0 := by
    have h1 : out.length * d.val ≤ in_idx_f.val * 8 := by
      have h2 : input.length * 8 = out.length * d.val := h_align.symm
      have h3 : in_idx_f.val * 8 ≤ input.length * 8 :=
        Nat.mul_le_mul_right _ h_idx_f
      scalar_tac
    scalar_tac
  have h_bits_eq : bits_f = 0#u8 := Std.UScalar.eq_of_val_eq (by rw [h_bits_zero]; rfl)
  have h_idx_val : in_idx_f.val = input.length := by
    have h_in_eq : in_idx_f.val * 8 = input.length * 8 := by
      rw [h_inv_f, h_bits_zero, ← h_align]; ring
    exact Nat.eq_of_mul_eq_mul_right (by decide) h_in_eq
  have h_idx_eq : in_idx_f = input.len := by
    apply Std.UScalar.eq_of_val_eq; rw [h_idx_val, Slice.len_val]
  -- Final massertions.
  step
  step
  -- Now show the postcondition.
  have h_out_f_len : out_f.length = n1 * n2 := by rw [h_len_f, h_out_len]
  refine ⟨h_out_f_len, ?_, ?_⟩
  · -- toMatrixQ out_f = Unpack input via the spec-side bridge.
    apply Unpack_cell_eq p.sl h_n1 h_n2 input h_input_len h_8 out_f h_out_f_len
    · intro idx h_idx k h_k
      have := h_cell_bits idx h_idx k (by rw [h_d_val]; exact h_k)
      rw [this]
      simp [h_d_val, h_k]
    · intro idx h_idx
      have hb := h_cell_bound idx h_idx
      rw [← h_d_val]; exact hb
  · -- Per-cell bound.
    intro j h_j
    have hb := h_cell_bound j h_j
    rw [← h_d_val]; exact hb

end Properties.FrodoKEM
