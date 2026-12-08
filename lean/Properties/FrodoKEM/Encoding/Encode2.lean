/-
  Encoding/Encode2.lean — `frodo_encode` (bit string → matrix).

  Rust source: `src/frodokem/mod.rs::frodo_encode` (L537).
  Spec target: `Spec.FrodoKEM.Encode` (Spec.lean L327).

  ## Algorithm

  Encode a `BYTES_LENSEC`-byte bit string as an `nbar × nbar` matrix
  whose entries lie in `ZMod (q sl)`.  Each output cell carries `B sl`
  bits from the input; the cell value is `val * 2^(D sl - B sl)` —
  the `ec` function in the spec.

  The Rust function walks bytes (`BYTES_LENSEC` of them) and, for each
  byte, fills `8 / B` cells per output column.  The exact byte/cell
  mapping is row-major over the matrix; the spec walks (i, j, k)
  with k = which bit within cell.

  ## Decompose plan

  Single nested loop over `nbar × nbar` cells (outer i, inner j); body
  reads `B sl` bits starting at offset `(i*nbar + j) * B sl`.  No fold
  helper needed — the body is short.

  ## FC

  `toMatrixQ sl out_final = Encode sl (sliceToBits in_bits)`.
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

/- ## Inner loop (`frodo_encode_loop0_loop0`) — length + frame -/

/-- Generalised inner-loop spec for `frodo_encode_loop0_loop0`:
preserves length and frames every index `idx < i.val` against an
arbitrary reference slice `out0`.  Indices touched by the loop are
`out[i.val + j]` for `j ∈ [iter.start, iter.«end»)`. -/
private theorem frodo_encode_loop0_loop0.spec_gen
    (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16)
    (b : Std.Usize) (mask : Std.U64) (shift : Std.Usize)
    (i : Std.Usize) (word : Std.U64)
    (n : ℕ) (h_len : out.length = n)
    (h_i_le : i.val ≤ n)
    (h_idx : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j < out.length)
    (h_ovf : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j ≤ Std.Usize.max)
    (h_shift : shift.val < 16) (h_b : b.val < 64)
    (out0 : Slice Std.U16) (h_out0_len : out0.length = n)
    (hframe0 : ∀ idx (h_lt : idx < i.val),
      out.val[idx]'(by grind) =
        out0.val[idx]'(by grind)) :
    frodokem.frodo_encode_loop0_loop0 iter out b mask shift i word
      ⦃ (res : Slice Std.U16) =>
          ∃ (h_res_len : res.length = n),
          ∀ idx (h_lt : idx < i.val),
            res.val[idx]'(by grind) =
              out0.val[idx]'(by grind) ⦄ := by
  unfold frodokem.frodo_encode_loop0_loop0
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _j, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_curr_idx := h_idx iter.start.val (le_refl _) h
    have h_curr_ovf := h_ovf iter.start.val (le_refl _) h
    step as ⟨ i1 ⟩
    step as ⟨ piece ⟩
    step as ⟨ i2, h_i2 ⟩
    step as ⟨ i3 ⟩
    step as ⟨ s, h_s ⟩
    step as ⟨ word1 ⟩
    have h_s_len : s.length = n := by subst h_s; simp_all
    have s_frame : ∀ idx (h_lt : idx < i.val),
        s.val[idx]'(by grind) =
          out0.val[idx]'(by grind) := by
      intro idx hidx
      subst h_s
      have h_idx_lt_len : idx < out.length := by grind
      have h_ne : i2.val ≠ idx := by grind
      rw [show (out.set i2 i3).val[idx]'(by grind) = out.val[idx]'h_idx_lt_len from
            Slice.getElem_Nat_set_ne out i2 idx i3 (by grind) h_ne]
      exact hframe0 idx hidx
    exact frodo_encode_loop0_loop0.spec_gen
      iter1 s b mask shift i word1 n h_s_len h_i_le
      (fun j' hj'_lo hj'_hi => by
        have := h_idx j' (by scalar_tac)
          (by rw [hend'] at hj'_hi; exact hj'_hi)
        subst h_s; simp_all)
      (fun j' hj'_lo hj'_hi =>
        h_ovf j' (by scalar_tac)
          (by rw [hend'] at hj'_hi; exact hj'_hi))
      h_shift h_b out0 h_out0_len s_frame
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    exact ⟨h_len, hframe0⟩
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_encode_loop0_loop0`** — length + frame.

Wraps `spec_gen` with `out` as the reference slice. -/
@[step]
theorem frodo_encode_loop0_loop0.spec
    (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16)
    (b : Std.Usize) (mask : Std.U64) (shift : Std.Usize)
    (i : Std.Usize) (word : Std.U64)
    (n : ℕ) (h_len : out.length = n)
    (h_i_le : i.val ≤ n)
    (h_idx : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j < out.length)
    (h_ovf : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j ≤ Std.Usize.max)
    (h_shift : shift.val < 16) (h_b : b.val < 64) :
    frodokem.frodo_encode_loop0_loop0 iter out b mask shift i word
      ⦃ (res : Slice Std.U16) =>
          ∃ (h_res_len : res.length = n),
          ∀ idx (h_lt : idx < i.val),
            res.val[idx]'(by grind) =
              out.val[idx]'(by grind) ⦄ :=
  frodo_encode_loop0_loop0.spec_gen iter out b mask shift i word n h_len h_i_le
    h_idx h_ovf h_shift h_b out h_len (fun _ _ => rfl)

/- ## Inner loop (`frodo_encode_loop0_loop0`) — value spec -/

/-- Generalised inner-loop value spec: each touched cell
`res[i.val + j]` carries the `j`-th `b`-bit chunk of the pre-loop word
`word0_val`, shifted left by `shift`. Untouched-prefix indices are
framed against `out0` (composable with `spec_gen`). -/
private theorem frodo_encode_loop0_loop0.value_spec_gen
    (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16)
    (b : Std.Usize) (mask : Std.U64) (shift : Std.Usize)
    (i : Std.Usize) (word : Std.U64)
    (n : ℕ) (h_len : out.length = n)
    (h_i_le : i.val ≤ n)
    (h_idx : ∀ j, j < iter.«end».val → i.val + j < n)
    (h_ovf : ∀ j, j < iter.«end».val → i.val + j ≤ Std.Usize.max)
    (h_shift : shift.val < 16) (h_b_lt : b.val < 64) (h_b_pos : 0 < b.val)
    (hmask : mask.val = 2 ^ b.val - 1)
    (h_bound : (mask.val + 1) * 2 ^ shift.val ≤ Std.U16.size)
    (out0 : Slice Std.U16) (h_out0_len : out0.length = n)
    (hframe0 : ∀ idx (h_lt : idx < i.val),
      out.val[idx]'(by grind) = out0.val[idx]'(by grind))
    (word0_val : ℕ)
    (h_word : word.val = word0_val >>> (iter.start.val * b.val))
    (h_done : ∀ j (_h_lo : j < iter.start.val) (h_hi : j < iter.«end».val),
      (out.val[i.val + j]'(by have := h_idx j h_hi; grind)).val =
        (word0_val >>> (j * b.val) &&& mask.val) * 2 ^ shift.val) :
    frodokem.frodo_encode_loop0_loop0 iter out b mask shift i word
      ⦃ (res : Slice Std.U16) =>
          ∃ (h_res_len : res.length = n),
          (∀ idx (h_lt : idx < i.val),
            res.val[idx]'(by grind) = out0.val[idx]'(by grind)) ∧
          (∀ j (h_hi : j < iter.«end».val),
            (res.val[i.val + j]'(by have := h_idx j h_hi; grind)).val =
              (word0_val >>> (j * b.val) &&& mask.val) * 2 ^ shift.val) ⦄ := by
  unfold frodokem.frodo_encode_loop0_loop0
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _j, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_curr_idx := h_idx iter.start.val h
    have h_curr_ovf := h_ovf iter.start.val h
    step as ⟨ i1, hi1_val ⟩
    step as ⟨ piece, hpiece ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ word1, hword1_shift ⟩
    have h_s_len : s.length = n := by subst hs; simp [h_len]
    have s_frame : ∀ idx (hidx : idx < i.val),
        s.val[idx]'(by agrind) =
          out0.val[idx]'(by agrind) := by
      intro idx hidx
      have h_in_set : idx < (out.set i2 i3).val.length := by
        subst hs; agrind
      have h_in_out : idx < out.val.length := by agrind
      have h_step1 :
          (out.set i2 i3).val[idx]'h_in_set = out.val[idx]'h_in_out := by
        have := Slice.getElem_Nat_set_ne out i2 idx i3 h_in_set
          (by have := hi2; agrind)
        exact this
      subst hs
      rw [h_step1]
      exact hframe0 idx hidx
    have h_word1 : word1.val =
        word0_val >>> ((iter.start.val + 1) * b.val) := by
      rw [hword1_shift, h_word]
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← Nat.pow_add]
      fcongr 1; ring
    have h_lt : (word.val &&& mask.val) * 2 ^ shift.val < Std.U16.size := by
      calc (word.val &&& mask.val) * 2 ^ shift.val
          ≤ mask.val * 2 ^ shift.val :=
            Nat.mul_le_mul_right _ Nat.and_le_right
        _ < (mask.val + 1) * 2 ^ shift.val := by
            have : 0 < 2 ^ shift.val := Nat.pos_of_ne_zero (by positivity)
            exact Nat.mul_lt_mul_of_pos_right (by agrind) this
        _ ≤ Std.U16.size := h_bound
    have h_curr_val :
        (s.val[i.val + iter.start.val]'(by agrind)).val =
        (word0_val >>> (iter.start.val * b.val) &&& mask.val) *
          2 ^ shift.val := by
      have h_in_set : i.val + iter.start.val < (out.set i2 i3).val.length := by
        subst hs; agrind
      have h_step1 :
          (out.set i2 i3).val[i.val + iter.start.val]'h_in_set = i3 := by
        have := Slice.getElem_Nat_set_eq out i2 (i.val + iter.start.val) i3
          h_in_set (by rw [hi2])
        exact this
      subst hs
      rw [h_step1]
      simp only [hi3]
      have h_piece_val : piece.val = word.val &&& mask.val := by
        simp only [hpiece, UScalar.cast_val_eq, hi1_val, UScalar.val_and]
        apply Nat.mod_eq_of_lt
        show word.val &&& mask.val < 2 ^ 16
        have h4 : mask.val + 1 ≤ Std.U16.size := by
          calc mask.val + 1
              ≤ (mask.val + 1) * 2 ^ shift.val :=
                Nat.le_mul_of_pos_right _ (by positivity)
            _ ≤ Std.U16.size := h_bound
        have h6 : word.val &&& mask.val ≤ mask.val := Nat.and_le_right
        have h7 : Std.U16.size = 2 ^ 16 := by
          simp [Std.U16.size, Std.U16.numBits]
        agrind
      rw [h_piece_val, h_word, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by rw [h_word] at h_lt; exact h_lt)
    have h_done' : ∀ j (hj : j < iter.start.val + 1) (hj_end : j < iter.«end».val),
        (s.val[i.val + j]'(by have := h_idx j hj_end; agrind)).val =
          (word0_val >>> (j * b.val) &&& mask.val) * 2 ^ shift.val := by
      intro j hj hj_end
      by_cases hjc : j = iter.start.val
      · subst hjc; exact h_curr_val
      · have hjlt : j < iter.start.val := by agrind
        have h_in_set : i.val + j < (out.set i2 i3).val.length := by
          subst hs; have := h_idx j hj_end; agrind
        have h_in_out : i.val + j < out.val.length := by
          have := h_idx j hj_end; agrind
        have h_step1 :
            (out.set i2 i3).val[i.val + j]'h_in_set = out.val[i.val + j]'h_in_out := by
          have := Slice.getElem_Nat_set_ne out i2 (i.val + j) i3 h_in_set
            (by rw [hi2]; agrind)
          exact this
        subst hs
        rw [h_step1]
        exact h_done j hjlt hj_end
    apply WP.spec_mono
    · exact frodo_encode_loop0_loop0.value_spec_gen
        iter1 s b mask shift i word1 n h_s_len h_i_le
        (fun j' hj'_hi => by
          have := h_idx j' (by rw [hend'] at hj'_hi; exact hj'_hi)
          subst hs; simp_all)
        (fun j' hj'_hi =>
          h_ovf j' (by rw [hend'] at hj'_hi; exact hj'_hi))
        h_shift h_b_lt h_b_pos hmask h_bound
        out0 h_out0_len s_frame
        word0_val (by rw [hstart']; exact h_word1)
        (fun j hjlt hj_end => h_done' j (by agrind)
          (by have := hend'; agrind))
    · rintro res ⟨hres_len, hres_frame, hres_vals⟩
      refine ⟨hres_len, hres_frame, fun j hj => hres_vals j ?_⟩
      have := hend'; agrind
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨h_len, hframe0, fun j hj => ?_⟩
    -- iterator was empty: j < iter.start.val is vacuous if start ≥ end
    -- but we have h : ¬ iter.start.val < iter.«end».val
    -- and hj : j < iter.«end».val
    -- So j < iter.start.val: agrind
    apply h_done j _ hj
    agrind
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

/-- **Spec for `frodo_encode_loop0_loop0`** — value spec at entry
(`iter.start = 0`, `word0_val = word.val`). -/
@[local step]
theorem frodo_encode_loop0_loop0.value.spec
    (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16)
    (b : Std.Usize) (mask : Std.U64) (shift : Std.Usize)
    (i : Std.Usize) (word : Std.U64)
    (n : ℕ) (h_len : out.length = n)
    (h_i_le : i.val ≤ n)
    (h_idx : ∀ j, j < iter.«end».val → i.val + j < n)
    (h_ovf : ∀ j, j < iter.«end».val → i.val + j ≤ Std.Usize.max)
    (h_shift : shift.val < 16) (h_b_lt : b.val < 64) (h_b_pos : 0 < b.val)
    (hmask : mask.val = 2 ^ b.val - 1)
    (h_start_zero : iter.start.val = 0)
    (h_bound : (mask.val + 1) * 2 ^ shift.val ≤ Std.U16.size) :
    frodokem.frodo_encode_loop0_loop0 iter out b mask shift i word
      ⦃ (res : Slice Std.U16) =>
          ∃ (h_res_len : res.length = n),
          (∀ idx (h_lt : idx < i.val),
            res.val[idx]'(by grind) = out.val[idx]'(by grind)) ∧
          (∀ j (h_hi : j < iter.«end».val),
            (res.val[i.val + j]'(by have := h_idx j h_hi; grind)).val =
              (word.val >>> (j * b.val) &&& mask.val) *
                2 ^ shift.val) ⦄ :=
  frodo_encode_loop0_loop0.value_spec_gen
    iter out b mask shift i word n h_len h_i_le
    h_idx h_ovf h_shift h_b_lt h_b_pos hmask h_bound
    out h_len (fun _ _ => rfl)
    word.val (by rw [h_start_zero]; simp)
    (fun j hj _ => by rw [h_start_zero] at hj; exact absurd hj (Nat.not_lt_zero j))

/-- **Spec for `frodo_encode_loop0`** — structural (length preservation).

Carries the preconditions needed for the StepBy iterator chain: divisibility,
bound on `in_index + 2b*tiles`, alignment of `2b ≤ 8`, etc. -/
@[step]
theorem frodo_encode_loop0.spec
    (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (out : Slice Std.U16) (in_bits : Slice Std.U8) (b : Std.Usize)
    (mask : Std.U64) (shift : Std.Usize) (in_index : Std.Usize)
    (n : ℕ) (h_out_len : out.length = n) (h_n : n = nbar * nbar)
    (h_end : iter.iter.«end».val = n)
    (h_step : iter.step_by.val = 16)
    (h_shift : shift.val < 16)
    (h_b_lt : b.val < 64) (h_b_pos : 0 < b.val)
    (h_2b_le_8 : 2 * b.val ≤ 8)
    (h_div : 16 ∣ (iter.iter.«end».val - iter.iter.start.val))
    (h_in_len : in_index.val + 2 * b.val *
                ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
                ≤ in_bits.length)
    (h_in_ovf : in_index.val + 2 * b.val *
                ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
                ≤ Std.Usize.max)
    (h_start_le : iter.iter.start.val ≤ iter.iter.«end».val) :
    frodokem.frodo_encode_loop0 iter out in_bits b mask shift in_index
      ⦃ (res : Slice Std.U16) => res.length = n ⦄ := by
  rw [frodokem.frodo_encode_loop0.eq_def]
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · have h_gap : iter.iter.«end».val - iter.iter.start.val ≥ 16 := by
      obtain ⟨k, hk⟩ := h_div; agrind
    have h_bound_some : iter.iter.start.val + 16 ≤ n := by agrind
    have h_remain :
        1 ≤ (iter.iter.«end».val - iter.iter.start.val + 15) / 16 := by
      agrind
    have h_2b_max : 2 * b.val ≤ Std.Usize.max := by agrind
    have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      rw [h_step]; agrind
    let* ⟨ _o, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [hsome]; simp only []
    step as ⟨ i1, hi1 ⟩
    step as ⟨ ret_arr, idx_back, _h_view, h_ret_len, h_back_eq ⟩
    have h_mul_le :
        2 * b.val ≤ 2 * b.val *
          ((iter.iter.«end».val - iter.iter.start.val + 15) / 16) :=
      Nat.le_mul_of_pos_right _ (by agrind)
    step as ⟨ i2, hi2 ⟩
    step as ⟨ s1, _, hs1_len ⟩
    have h_copy_len : ret_arr.length = s1.length := by
      rw [h_ret_len, hs1_len, hi2]; agrind
    step as ⟨ s2 ⟩
    step
    step as ⟨ in_index1, hin1 ⟩
    step with frodo_encode_loop0_loop0.spec as ⟨ out1, hout1_len, _ ⟩
    have hend_eq : iter1.iter.«end».val = iter.iter.«end».val :=
      congrArg Std.UScalar.val hend'
    have hstep_eq : iter1.step_by = iter.step_by := hstep'
    have h_new_start : iter1.iter.start.val = iter.iter.start.val + 16 := by
      rw [hstart', h_step]
    have h_idx_eq : in_index1.val = in_index.val + 2 * b.val := by agrind
    obtain ⟨k, hk⟩ := h_div
    have hk1 : k ≥ 1 := by agrind
    have h_quot :
        (iter.iter.«end».val - iter.iter.start.val + 15) / 16 = k := by
      agrind
    have h_quot' :
        (iter.iter.«end».val - (iter.iter.start.val + 16) + 15) / 16
          = k - 1 := by agrind
    apply Aeneas.Std.WP.spec_mono
    · have h_mul_split :
          2 * b.val * k = 2 * b.val + 2 * b.val * (k - 1) := by
        calc 2 * b.val * k
            = 2 * b.val * ((k - 1) + 1) := by
                rw [Nat.sub_add_cancel hk1]
          _ = 2 * b.val * (k - 1) + 2 * b.val := by
                rw [Nat.mul_add, Nat.mul_one]
          _ = 2 * b.val + 2 * b.val * (k - 1) := by ring
      exact frodo_encode_loop0.spec iter1 out1 in_bits b mask shift in_index1
        n (hout1_len.trans h_end) h_n
        (hend_eq.trans h_end)
        ((congrArg (·.val) hstep_eq).trans h_step)
        h_shift h_b_lt h_b_pos h_2b_le_8
        (by rw [hend_eq, h_new_start]; exact ⟨k - 1, by agrind⟩)
        (by rw [hend_eq, h_new_start, h_quot', h_idx_eq]
            rw [h_quot, h_mul_split] at h_in_len; agrind)
        (by rw [hend_eq, h_new_start, h_quot', h_idx_eq]
            rw [h_quot, h_mul_split] at h_in_ovf; agrind)
        (by rw [hend_eq, h_new_start]; agrind)
    · intro out' h_out'; exact h_out'
  · push Not at hlt
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only []
    exact h_out_len
  termination_by iter.iter.«end».val - iter.iter.start.val
  decreasing_by
    rw [hend', hstart', h_step]; agrind

/- ## Arithmetic helpers for the outer-loop value spec

These three lemmas (`bit_sum_lt_pow`, `shift_mask_eq_sum_testBit`,
`ZMod_bit_sum_val`) are pure arithmetic, ported in shape from Son's
`Properties/EncodeDecode.lean` (L385-424).  Their proofs are
self-contained. -/

private lemma bit_sum_lt_pow (n : ℕ) (f : Fin n → Bool) :
    (∑ k : Fin n, Bool.toNat (f k) * 2 ^ k.val) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have := ih (fun k => f k.castSucc)
    have h1 : Bool.toNat (f (Fin.last n)) * 2 ^ n ≤ 2 ^ n := by
      cases f (Fin.last n) <;> simp
    rw [pow_succ]; omega

private lemma testBit_sum_bool_pow (n : ℕ) (f : Fin n → Bool) (k : ℕ) :
    Nat.testBit (∑ i : Fin n, Bool.toNat (f i) * 2 ^ i.val) k =
      (if h : k < n then f ⟨k, h⟩ else false) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h_lt := bit_sum_lt_pow n (fun i => f i.castSucc)
    rw [show (∑ x : Fin n, Bool.toNat (f x.castSucc) * 2 ^ x.val) +
         Bool.toNat (f (Fin.last n)) * 2 ^ n =
         2 ^ n * Bool.toNat (f (Fin.last n)) +
         (∑ x : Fin n, Bool.toNat (f x.castSucc) * 2 ^ x.val) from by ring]
    rw [Nat.testBit_two_pow_mul_add _ h_lt]
    by_cases hkn : k < n
    · rw [if_pos hkn, ih (f := fun i => f i.castSucc) (k := k)]
      have hksn : k < n + 1 := by omega
      rw [dif_pos hkn, dif_pos hksn]; rfl
    · rw [if_neg hkn]
      by_cases hkeq : k = n
      · subst hkeq
        have hksk : k < k + 1 := Nat.lt_succ_self _
        rw [Nat.sub_self, dif_pos hksk]
        show (Bool.toNat (f ⟨k, _⟩)).testBit 0 = f _
        cases f ⟨k, hksk⟩ <;> simp
      · have hkgt : n < k := lt_of_le_of_ne (Nat.not_lt.mp hkn) (Ne.symm hkeq)
        have hk_n1 : ¬ k < n + 1 := by omega
        rw [dif_neg hk_n1]
        rw [show k - n = (k - n - 1) + 1 from by omega]
        cases f (Fin.last n) <;> simp [Nat.testBit_succ]

private lemma shift_mask_eq_sum_testBit (x m n : ℕ) :
    x >>> m &&& (2 ^ n - 1) =
      ∑ k : Fin n, Bool.toNat (Nat.testBit x (m + k.val)) * 2 ^ k.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  rw [testBit_sum_bool_pow n (fun i => Nat.testBit x (m + i.val)) k]
  by_cases hkn : k < n
  · simp [hkn]
  · simp [hkn]

private lemma ZMod_bit_sum_val (n : ℕ) (f : Fin n → Bool) :
    (∑ k : Fin n, (↑(Bool.toNat (f k)) : ZMod (2^n)) * 2 ^ k.val).val =
      ∑ k : Fin n, Bool.toNat (f k) * 2 ^ k.val := by
  have h_cast : (∑ k : Fin n, (↑(Bool.toNat (f k)) : ZMod (2^n)) *
                  (2 : ZMod (2^n)) ^ k.val) =
      (↑(∑ k : Fin n, Bool.toNat (f k) * 2 ^ k.val) : ZMod (2^n)) := by
    push_cast; ring
  rw [h_cast, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (bit_sum_lt_pow n f)

/-- Bridge: convert the `List.foldl`-form bit-sum used by `Encode_getElem` to
the `Finset.sum` form used by `shift_mask_eq_sum_testBit`. -/
private lemma foldl_bit_sum_eq_finset (n : ℕ) (g : ℕ → ℕ) :
    (List.range' 0 n).attach.foldl
      (fun acc x => acc + g x.val * 2 ^ x.val) 0
    = ∑ k : Fin n, g k.val * 2 ^ k.val := by
  rw [List.foldl_attach (l := List.range' 0 n)
        (f := fun acc x => acc + g x * 2 ^ x) (b := 0)]
  rw [show ∑ k : Fin n, g k.val * 2 ^ k.val =
        ∑ k ∈ Finset.range n, g k * 2 ^ k from
      (Finset.sum_range fun k => g k * 2 ^ k).symm]
  induction n with
  | zero => simp [List.range']
  | succ n ih =>
    have hr : List.range' 0 (n + 1) = List.range' 0 n ++ [n] := by
      have := @List.range'_concat 1 0 n
      simpa using this
    rw [hr, List.foldl_append, ih, Finset.sum_range_succ]
    simp

/-- Strict-form bridge for the Subtype-bound `[]'` shape produced by the new
`Encode_getElem`: collapse the `List.foldl` over an attached range into a
`Finset.sum` over `Fin n`, preserving the dependent bound proof on each cell
read.  No `[]!` anywhere — the loose `foldl_bit_sum_eq_finset` is reused via
an indicator-style `g : ℕ → ℕ` that returns `0` outside the valid range. -/
private lemma foldl_bit_sum_strict_eq_finset {N : ℕ} (n : ℕ)
    (b : Vector Bool N) (offset : ℕ)
    (hbnd : ∀ {k : ℕ}, k < n → offset + k < N) :
    (List.range' 0 n).attach.foldl
      (fun acc x_2 => acc + (b[offset + x_2.val]'(hbnd (by
          have := (List.mem_range'_1.mp x_2.property).2; grind))).toNat
          * 2 ^ x_2.val) 0
    = ∑ k : Fin n, (b[offset + k.val]'(hbnd k.isLt)).toNat * 2 ^ k.val := by
  let g : ℕ → ℕ :=
    fun k => if h : k < n then (b[offset + k]'(hbnd h)).toNat else 0
  -- Rewrite LHS body via proof-irrelevant rewrite to the `g k.val` shape.
  have hLHS :
      (List.range' 0 n).attach.foldl
        (fun acc x_2 => acc + (b[offset + x_2.val]'(hbnd (by
            have := (List.mem_range'_1.mp x_2.property).2; grind))).toNat
            * 2 ^ x_2.val) 0
      = (List.range' 0 n).attach.foldl
          (fun acc x => acc + g x.val * 2 ^ x.val) 0 := by
    refine List.foldl_ext _ _ _ ?_
    intro acc x hx
    have hxlt : x.val < n := by
      have := (List.mem_range'_1.mp x.property).2; grind
    have hg_eq : g x.val = (b[offset + x.val]'(hbnd hxlt)).toNat := by
      show (if h : x.val < n then (b[offset + x.val]'(hbnd h)).toNat else 0) = _
      rw [dif_pos hxlt]
    rw [hg_eq]
  rw [hLHS, foldl_bit_sum_eq_finset n g]
  apply Finset.sum_congr rfl
  intro k _
  have hg_eq : g k.val = (b[offset + k.val]'(hbnd k.isLt)).toNat := by
    show (if h : k.val < n then (b[offset + k.val]'(hbnd h)).toNat else 0) = _
    rw [dif_pos k.isLt]
  rw [hg_eq]

/- ## Strengthened outer-loop spec — value-level FC -/

/-- Generalised outer-loop value spec: every cell at index `pos < iter.start`
holds the correctly Encoded coefficient.  Ports Son's
`encode2_loop0_full_spec_gen` (EncodeDecode.lean L454-709). -/
private theorem frodo_encode_loop0.value_spec_gen
    (sl : Spec.FrodoKEM.SecurityLevel)
    (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (out : Slice Std.U16) (in_bits : Slice Std.U8)
    (b : Std.Usize) (mask : Std.U64) (shift : Std.Usize) (in_index : Std.Usize)
    (h_in_len : in_bits.length = lensec sl / 8)
    (h_out_len : out.length = nbar * nbar)
    (h_end : iter.iter.«end».val = nbar * nbar)
    (h_step : iter.step_by.val = 16)
    (h_start_le : iter.iter.start.val ≤ iter.iter.«end».val)
    (hb : b.val = B sl)
    (hmask : mask.val = 2 ^ B sl - 1)
    (hshift : shift.val = D sl - B sl)
    (h_div : 16 ∣ (iter.iter.«end».val - iter.iter.start.val))
    (h_16_div_start : 16 ∣ iter.iter.start.val)
    (h_in_index : in_index.val = iter.iter.start.val / 16 * (2 * B sl))
    (h_in_index_len : in_index.val + 2 * b.val *
      ((iter.iter.«end».val - iter.iter.start.val + 15) / 16) ≤ in_bits.length)
    (h_in_index_ovf : in_index.val + 2 * b.val *
      ((iter.iter.«end».val - iter.iter.start.val + 15) / 16) ≤ Std.Usize.max)
    (hdone : ∀ (fi fj : Fin nbar)
      (h_lt : fi.val * nbar + fj.val < iter.iter.start.val),
      u16ToZq sl (out.val[fi.val * nbar + fj.val]'(by
        have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ fi.isLt fj.isLt
        grind)) =
        ((Encode sl ((Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast
            (by cases sl <;> rfl)))[fi]'fi.isLt)[fj]'fj.isLt) :
    frodokem.frodo_encode_loop0 iter out in_bits b mask shift in_index
      ⦃ (res : Slice Std.U16) =>
          ∃ (hlen : res.length = nbar * nbar),
          ∀ (fi fj : Fin nbar),
            u16ToZq sl (res.val[fi.val * nbar + fj.val]'(by
              have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ fi.isLt fj.isLt
              grind)) =
              ((Encode sl ((Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast
                  (by cases sl <;> rfl)))[fi]'fi.isLt)[fj]'fj.isLt ⦄ := by
  -- Encoding-specific parameter bounds
  have h_shift_lt : shift.val < 16 := by
    rw [hshift]; cases sl <;> decide
  have h_b_lt : b.val < 64 := by rw [hb]; cases sl <;> decide
  have h_b_pos : 0 < b.val := by rw [hb]; cases sl <;> decide
  have h_2b_le_8 : 2 * b.val ≤ 8 := by rw [hb]; cases sl <;> decide
  have h_nbar_idx : ∀ (fi fj : Fin nbar),
      fi.val * nbar + fj.val < nbar * nbar := by
    intro fi fj; have := fi.isLt; have := fj.isLt; agrind
  rw [frodokem.frodo_encode_loop0.eq_def]
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · -- Process one stripe of 16 cells
    have h_gap : iter.iter.«end».val - iter.iter.start.val ≥ 16 := by
      obtain ⟨k, hk⟩ := h_div; agrind
    have h_bound_some : iter.iter.start.val + 16 ≤ nbar * nbar := by
      rw [← h_end]; agrind
    have h_remain :
        1 ≤ (iter.iter.«end».val - iter.iter.start.val + 15) / 16 := by agrind
    have h_2b_max : 2 * b.val ≤ Std.Usize.max := by agrind
    have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      rw [h_step]; agrind
    let* ⟨ _o, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [hsome]; simp only []
    step as ⟨ i1, hi1 ⟩
    step as ⟨ ret_arr, idx_back, h_view, h_ret_len, h_back_eq ⟩
    have h_mul_le :
        2 * b.val ≤ 2 * b.val *
          ((iter.iter.«end».val - iter.iter.start.val + 15) / 16) :=
      Nat.le_mul_of_pos_right _ (by agrind)
    step as ⟨ i2, hi2 ⟩
    step as ⟨ s1, _, hs1_len ⟩
    have h_copy_len : ret_arr.length = s1.length := by
      rw [h_ret_len, hs1_len, hi2]; agrind
    step as ⟨ s2 ⟩
    step as ⟨ word, hword_bv ⟩
    step as ⟨ in_index1, hin1 ⟩
    -- Bounds for inner value spec
    have h_bound_u16 : (mask.val + 1) * 2 ^ shift.val ≤ Std.U16.size := by
      rw [hmask, hshift]; cases sl <;> native_decide
    -- Apply inner-loop value spec
    step with frodo_encode_loop0_loop0.value.spec
      as ⟨ out1, hout1_len, hout1_frame, hout1_vals ⟩
    -- Frame: cells with index < iter.start are unchanged (strict form)
    have h_vals_old : ∀ (fi fj : Fin nbar)
        (hlt' : fi.val * nbar + fj.val < iter.iter.start.val),
        out1.val[fi.val * nbar + fj.val]'(by
          have := h_nbar_idx fi fj; agrind) =
          out.val[fi.val * nbar + fj.val]'(by
            have := h_nbar_idx fi fj; agrind) := by
      intro fi fj hlt'
      exact hout1_frame (fi.val * nbar + fj.val) hlt'
    -- Value spec for cells in the current stripe (strict form)
    have h_vals_new : ∀ (fi fj : Fin nbar)
        (hge : iter.iter.start.val ≤ fi.val * nbar + fj.val)
        (hlt' : fi.val * nbar + fj.val < iter.iter.start.val + 16),
        u16ToZq sl (out1.val[fi.val * nbar + fj.val]'(by
          have := h_nbar_idx fi fj; agrind)) =
          ((Encode sl ((Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast
              (by cases sl <;> rfl)))[fi]'fi.isLt)[fj]'fj.isLt := by
      intro fi fj hge hlt'
      set pos := fi.val * nbar + fj.val with hpos_def
      set j := pos - iter.iter.start.val with hj_def
      have hj_lt : j < 16 := by agrind
      have hoff : iter.iter.start.val + j = pos := by agrind
      have hval0 := hout1_vals j hj_lt
      -- hval0 : (out1.val[iter.iter.start.val + j]'_).val = ...
      -- Reindex via convert (bound proofs propositionally equal):
      have hval : (out1.val[pos]'(by have := h_nbar_idx fi fj; agrind)).val =
          (word.val >>> (j * b.val) &&& mask.val) * 2 ^ shift.val := by
        have h_idx_eq : out1.val[pos]'(by have := h_nbar_idx fi fj; agrind) =
            out1.val[iter.iter.start.val + j]'(by
              rw [hoff]; have := h_nbar_idx fi fj; agrind) := by
          congr 1; exact hoff.symm
        rw [h_idx_eq]; exact hval0
      show u16ToZq sl (out1.val[pos]'(by have := h_nbar_idx fi fj; agrind)) =
        ((Encode sl _)[fi.val]'fi.isLt)[fj.val]'fj.isLt
      rw [Encode_getElem sl _ fi.val fj.val fi.isLt fj.isLt]
      simp only [ec]
      rw [hmask, hb, hshift] at hval
      rw [shift_mask_eq_sum_testBit] at hval
      -- Bind the cast expression so the cast target is `B sl * nbar * nbar`,
      -- matching the strict-form shape produced by `Encode_getElem`.
      have hcast_dim : 8 * (lensec sl / 8) = B sl * nbar * nbar := by
        cases sl <;> decide
      let bits : Vector Bool (B sl * nbar * nbar) :=
        (Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast hcast_dim
      have h_pos_lt : pos < nbar * nbar := h_nbar_idx fi fj
      have h_bnd : ∀ {k : ℕ}, k < B sl → pos * B sl + k < B sl * nbar * nbar := by
        intro k hk
        have h1 : (pos + 1) * B sl ≤ nbar * nbar * B sl :=
          Nat.mul_le_mul_right (B sl) h_pos_lt
        have h2 : pos * B sl + B sl = (pos + 1) * B sl := by ring
        have h3 : nbar * nbar * B sl = B sl * nbar * nbar := by ring
        agrind
      rw [show
        (List.range' 0 (B sl)).attach.foldl
          (fun acc x_2 =>
            acc +
              ((Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast
                  (by cases sl <;> decide))[pos * B sl + x_2.val].toNat *
                2 ^ x_2.val) 0
        =
        (List.range' 0 (B sl)).attach.foldl
          (fun acc x_2 =>
            acc + (bits[pos * B sl + x_2.val]'(h_bnd
                (by have := (List.mem_range'_1.mp x_2.property).2; grind))).toNat
              * 2 ^ x_2.val) 0 from rfl]
      rw [foldl_bit_sum_strict_eq_finset (B sl) bits (pos * B sl) (hbnd := @h_bnd)]
      -- Bit-bridge: testBit word.val (j*B+k) = bytesToBits in_bits [pos*B+k]
      have h_bit_eq : ∀ k : Fin (B sl),
          Nat.testBit word.val (j * B sl + k.val) =
          bits[pos * B sl + k.val]'(h_bnd k.isLt) := by
        intro k
        have h_kBnbar : pos * B sl + k.val < B sl * nbar * nbar := h_bnd k.isLt
        have hk_lt : k.val < B sl := k.isLt
        have h_2B_le_8 : 2 * B sl ≤ 8 := by rw [← hb]; exact h_2b_le_8
        have h_B_le_4 : B sl ≤ 4 := by agrind
        have h_jBk_lt_64 : j * B sl + k.val < 64 := by
          have h1 : j * B sl + k.val < j * B sl + B sl := by agrind
          have h2 : j * B sl + B sl = (j + 1) * B sl := by ring
          have h3 : (j + 1) * B sl ≤ 16 * 4 :=
            Nat.mul_le_mul (by agrind) h_B_le_4
          agrind
        -- LHS chain: word.val → word.bv.toNat → testBit (strict form)
        show Nat.testBit (word.bv.toNat) _ =
          (Vector.cast hcast_dim
            (Spec.bytesToBits (in_bits.toSpec _ h_in_len)))[pos * B sl + k.val]'h_kBnbar
        rw [← BitVec.getElem_eq_testBit_toNat _ _ h_jBk_lt_64]
        rw [hword_bv]
        rw [BitVec.getElem_cast]
        -- After cast, the BV index goal is over `BitVec.fromLEBytes`
        have h_idx_back_len : (idx_back s2 : List Std.U8).length = 8 := by
          rw [h_back_eq s2, List.length_setSlice!]
          simp [Aeneas.Std.Array.repeat]
        have h_map_len :
            (List.map Std.U8.bv (idx_back s2 : List Std.U8)).length = 8 := by
          rw [List.length_map]; exact h_idx_back_len
        have h_jBk_lt_8mul : j * B sl + k.val
            < 8 * (List.map Std.U8.bv (idx_back s2 : List Std.U8)).length := by
          rw [h_map_len]; exact h_jBk_lt_64
        rw [BitVec.fromLEBytes_getElem _ _ h_jBk_lt_8mul]
        rw [Vector.getElem_cast]
        unfold Spec.bytesToBits
        rw [Vector.getElem_ofFn]
        unfold Aeneas.Std.Slice.toSpec sliceToSpecBytes
        simp only [Vector.getElem_ofFn, Byte.testBit]
        -- Arithmetic bridges: pos*B = start*B + j*B; start*B = 8*in_index
        have h_pos_j : pos = iter.iter.start.val + j := by agrind
        have h_startB_eq : iter.iter.start.val * B sl = 8 * in_index.val := by
          obtain ⟨m, hm⟩ := h_16_div_start
          rw [h_in_index, hm, Nat.mul_div_cancel_left _ (by agrind : (0 : ℕ) < 16)]
          ring
        have h_pos_split : pos * B sl + k.val =
            8 * in_index.val + (j * B sl + k.val) := by
          rw [h_pos_j, ← h_startB_eq]; ring
        have h_mod_eq : (pos * B sl + k.val) % 8 =
            (j * B sl + k.val) % 8 := by
          rw [h_pos_split]; agrind
        have h_div_eq : (pos * B sl + k.val) / 8 =
            in_index.val + (j * B sl + k.val) / 8 := by
          rw [h_pos_split]; agrind
        -- Rewrite RHS indices
        conv_rhs => rw [show (pos * B sl + k.val) % 8 =
                       (j * B sl + k.val) % 8 from h_mod_eq]
        simp only [show (pos * B sl + k.val) / 8 =
                       in_index.val + (j * B sl + k.val) / 8 from h_div_eq]
        -- Need to show byte at LHS index = byte at RHS index (strict throughout)
        have h_s2_val : (s2 : List Std.U8) =
            List.slice in_index.val i2.val in_bits.val := by
          have h_s2_eq : s2 = s1 := by assumption
          have h_s1_slice : (s1 : List Std.U8) =
              List.slice in_index.val i2.val in_bits.val := by assumption
          rw [h_s2_eq]; exact h_s1_slice
        have h_back := h_back_eq s2
        rw [h_s2_val] at h_back
        congr 1
        -- Goal: byte values are equal (use simp_only to handle dependent indexing)
        simp only [h_back]
        -- Compute bounds for the chain
        set idx := (j * B sl + k.val) / 8 with h_idx_def
        have h_jBk_lt : j * B sl + k.val < 16 * B sl := by
          have h1 : j * B sl + k.val < j * B sl + B sl := by agrind
          have h2 : j * B sl + B sl = (j + 1) * B sl := by ring
          have h3 : (j + 1) * B sl ≤ 16 * B sl :=
            Nat.mul_le_mul_right (B sl) (by agrind)
          agrind
        have h_idx_lt_2B : idx < 2 * B sl := by
          apply Nat.div_lt_of_lt_mul
          calc j * B sl + k.val < 16 * B sl := h_jBk_lt
            _ = 8 * (2 * B sl) := by ring
        have h_zeros_len :
            (↑(Aeneas.Std.Array.repeat 8#usize (0#u8 : Std.U8)) : List Std.U8).length = 8 := by
          simp [Aeneas.Std.Array.repeat]
        have h_idx_lt_8 : idx < 8 := by agrind
        have h_slice_len :
            (List.slice in_index.val i2.val (in_bits.val : List Std.U8)).length = 2 * B sl := by
          rw [List.slice_length]; agrind
        have h_i2_le : i2.val ≤ in_bits.length := by agrind
        have h_in_idx_lt : in_index.val + idx < i2.val := by
          rw [hi2, hi1]; agrind
        have h_in_idx_lt_len : in_index.val + idx < in_bits.val.length := by
          have := h_in_idx_lt
          have := h_i2_le
          simp only [Aeneas.Std.Slice.length] at *
          agrind
        have h_setSlice_len :
            ((↑(Aeneas.Std.Array.repeat 8#usize (0#u8 : Std.U8)) : List Std.U8).setSlice! 0
              (List.slice in_index.val i2.val in_bits.val)).length = 8 := by
          rw [List.length_setSlice!]; exact h_zeros_len
        have h_map_setSlice_len :
            (List.map Std.U8.bv
              ((↑(Aeneas.Std.Array.repeat 8#usize (0#u8 : Std.U8)) : List Std.U8).setSlice! 0
                (List.slice in_index.val i2.val in_bits.val))).length = 8 := by
          rw [List.length_map]; exact h_setSlice_len
        -- LHS map peel (strict)
        rw [List.getElem_map (h := by rw [h_map_setSlice_len]; exact h_idx_lt_8)]
        -- setSlice middle bridge (strict)
        rw [List.getElem_setSlice!_middle _ _ _ _
              ⟨Nat.zero_le _, by rw [Nat.sub_zero, h_slice_len]; exact h_idx_lt_2B,
               by rw [h_zeros_len]; exact h_idx_lt_8⟩]
        simp only [Nat.sub_zero]
        -- slice index bridge (strict)
        rw [List.getElem_slice in_index.val i2.val idx (in_bits.val : List Std.U8)
              ⟨by simp only [Aeneas.Std.Slice.length] at *; agrind, h_in_idx_lt⟩]
      -- Apply the bit equality and reduce to ZMod
      simp only [h_bit_eq] at hval
      -- Now hval matches the Nat sum on the RHS modulo casts
      have hzmod := congrArg (fun n : ℕ => (n : ZMod (q sl))) hval
      try simp only at hzmod
      -- Goal: u16ToZq sl (out1.val[pos]'_) = ↑sum_r * 2^(D-B)
      -- hzmod: ↑(out1.val[pos]'_).val = ↑(sum_r * 2^(D-B))   (in ZMod (q sl))
      -- u16ToZq sl x = ((x.val : ZMod 2^16) : ZMod (q sl)) = ↑x.val (since q sl ∣ 2^16)
      unfold u16ToZq
      have hdvd : (q sl : ℕ) ∣ UInt16.size := by cases sl <;> decide
      set cell := out1.val[pos]'(by have := h_nbar_idx fi fj; agrind) with hcell_def
      rw [show ZMod.cast (n := UInt16.size) ((cell.val : ZMod UInt16.size))
          = ((cell.val : ℕ) : ZMod (q sl)) from
        ZMod.cast_natCast hdvd cell.val]
      push_cast at hzmod ⊢
      exact hzmod
    -- Combine: hdone' holds for cells with index < start + 16 (strict form)
    have hdone' : ∀ (fi fj : Fin nbar)
        (hlt' : fi.val * nbar + fj.val < iter.iter.start.val + 16),
        u16ToZq sl (out1.val[fi.val * nbar + fj.val]'(by
          have := h_nbar_idx fi fj; agrind)) =
          ((Encode sl ((Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast
              (by cases sl <;> rfl)))[fi]'fi.isLt)[fj]'fj.isLt := by
      intro fi fj hlt'
      by_cases hold : fi.val * nbar + fj.val < iter.iter.start.val
      · rw [h_vals_old fi fj hold]; exact hdone fi fj hold
      · exact h_vals_new fi fj (by agrind) hlt'
    -- Prepare for the recursive call
    have hend_eq : iter1.iter.«end».val = iter.iter.«end».val :=
      congrArg Std.UScalar.val hend'
    have hstep_eq : iter1.step_by = iter.step_by := hstep'
    have h_new_start : iter1.iter.start.val = iter.iter.start.val + 16 := by
      rw [hstart', h_step]
    have h_idx_eq : in_index1.val = in_index.val + 2 * b.val := by agrind
    obtain ⟨k, hk⟩ := h_div
    have hk1 : k ≥ 1 := by agrind
    have h_quot :
        (iter.iter.«end».val - iter.iter.start.val + 15) / 16 = k := by
      agrind
    have h_quot' :
        (iter.iter.«end».val - (iter.iter.start.val + 16) + 15) / 16
          = k - 1 := by agrind
    have h_mul_split :
        2 * b.val * k = 2 * b.val + 2 * b.val * (k - 1) := by
      calc 2 * b.val * k
          = 2 * b.val * ((k - 1) + 1) := by
              rw [Nat.sub_add_cancel hk1]
        _ = 2 * b.val * (k - 1) + 2 * b.val := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = 2 * b.val + 2 * b.val * (k - 1) := by ring
    -- Recursive call
    have hout1_nbar : out1.length = nbar * nbar := hout1_len.trans h_end
    exact frodo_encode_loop0.value_spec_gen sl iter1 out1 in_bits b mask shift
      in_index1
      h_in_len hout1_nbar
      (hend_eq.trans h_end)
      ((congrArg (·.val) hstep_eq).trans h_step)
      (by rw [hend_eq, h_new_start]; agrind)
      hb hmask hshift
      (by rw [hend_eq, h_new_start]; exact ⟨k - 1, by agrind⟩)
      (by rw [h_new_start]; exact Dvd.dvd.add h_16_div_start ⟨1, by agrind⟩)
      (by rw [h_new_start, h_idx_eq, h_in_index, hb]
          have h_16_pos : (0 : ℕ) < 16 := by agrind
          rw [Nat.add_div_right _ h_16_pos]; agrind)
      (by rw [hend_eq, h_new_start, h_quot', h_idx_eq]
          rw [h_quot, h_mul_split] at h_in_index_len; agrind)
      (by rw [hend_eq, h_new_start, h_quot', h_idx_eq]
          rw [h_quot, h_mul_split] at h_in_index_ovf; agrind)
      (by intro fi fj hlt'; rw [h_new_start] at hlt'; exact hdone' fi fj hlt')
  · -- Iterator exhausted: nothing to do
    push Not at hlt
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨h_out_len, fun fi fj => hdone fi fj ?_⟩
    have := h_nbar_idx fi fj; agrind
  termination_by iter.iter.«end».val - iter.iter.start.val
  decreasing_by
    rw [hend', hstart', h_step]; agrind

/-- Wrapper for `frodo_encode_loop0.value_spec_gen` at `iter.start = 0`. -/
private theorem frodo_encode_loop0.value.spec
    (sl : Spec.FrodoKEM.SecurityLevel)
    (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (out : Slice Std.U16) (in_bits : Slice Std.U8)
    (b : Std.Usize) (mask : Std.U64) (shift : Std.Usize)
    (h_in_len : in_bits.length = lensec sl / 8)
    (h_out_len : out.length = nbar * nbar)
    (h_end : iter.iter.«end».val = nbar * nbar)
    (h_step : iter.step_by.val = 16)
    (h_start_zero : iter.iter.start.val = 0)
    (hb : b.val = B sl)
    (hmask : mask.val = 2 ^ B sl - 1)
    (hshift : shift.val = D sl - B sl) :
    frodokem.frodo_encode_loop0 iter out in_bits b mask shift 0#usize
      ⦃ (res : Slice Std.U16) =>
          ∃ (hlen : res.length = nbar * nbar),
          ∀ (fi fj : Fin nbar),
            u16ToZq sl (res.val[fi.val * nbar + fj.val]'(by
              have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ fi.isLt fj.isLt
              grind)) =
              ((Encode sl ((Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast
                  (by cases sl <;> rfl)))[fi]'fi.isLt)[fj]'fj.isLt ⦄ := by
  have h_div_zero : 16 ∣ iter.iter.start.val := by rw [h_start_zero]; exact ⟨0, rfl⟩
  have h_div_end : 16 ∣ (iter.iter.«end».val - iter.iter.start.val) := by
    rw [h_start_zero, Nat.sub_zero, h_end]; cases sl <;> decide
  have h_in_index_eq : (0#usize : Std.Usize).val =
      iter.iter.start.val / 16 * (2 * B sl) := by
    show 0 = _; rw [h_start_zero]; simp
  have h_in_len_bound :
      (0#usize : Std.Usize).val + 2 * b.val *
        ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
      ≤ in_bits.length := by
    show 0 + _ ≤ _
    rw [Nat.zero_add, h_start_zero, Nat.sub_zero, h_end, hb, h_in_len]
    cases sl <;> decide
  have h_in_ovf_bound :
      (0#usize : Std.Usize).val + 2 * b.val *
        ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
      ≤ Std.Usize.max := by
    show 0 + _ ≤ _
    rw [Nat.zero_add, h_start_zero, Nat.sub_zero, h_end, hb]
    cases sl <;> (simp [Spec.FrodoKEM.B, Spec.FrodoKEM.nbar]; agrind)
  exact frodo_encode_loop0.value_spec_gen sl iter out in_bits b mask shift
    0#usize h_in_len h_out_len h_end h_step (by rw [h_start_zero]; agrind)
    hb hmask hshift h_div_end h_div_zero h_in_index_eq
    h_in_len_bound h_in_ovf_bound
    (fun fi fj h => absurd h (by rw [h_start_zero]; exact Nat.not_lt_zero _))

/-- **Spec for `frodo_encode`** — full FC against `Spec.FrodoKEM.Encode`. -/
@[step]
theorem frodo_encode.spec
    (p : Spec.FrodoKEM.Params)
    (out : Slice Std.U16) (in_bits : Slice Std.U8)
    (h_out_len : out.length = nbar * nbar)
    (h_in_len : in_bits.length = lensec p.sl / 8) :
    frodokem.frodo_encode p.Inst out in_bits
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = nbar * nbar),
            toMatrixQ p.sl (sliceToMatrixU16 out' h_out_len') =
              Encode p.sl ((Spec.bytesToBits (in_bits.toSpec _ h_in_len)).cast
                            (by cases h : p.sl <;> rfl)) ⦄ := by
  unfold frodokem.frodo_encode
  -- BYTES_LENSEC
  step as ⟨bytes_lensec, h_bl⟩
  -- Pre-stage facts that scalar_tac needs to discharge the masserts and bounds.
  have h_bl_eq_in : in_bits.len = bytes_lensec := by scalar_tac
  have h_bl_le : bytes_lensec.val ≤ 32 := by rw [h_bl]; cases p.sl <;> decide
  have h_bl_ge : bytes_lensec.val ≥ 16 := by rw [h_bl]; cases p.sl <;> decide
  -- massert: in_bits.length = bytes_lensec
  step
  -- NBAR * NBAR
  step as ⟨nbar_sq, h_nbar_sq⟩
  -- wrapping_mul NBAR NBAR
  step as ⟨wrap_res, h_wrap⟩
  have h_wrap_eq : wrap_res.val = 64 := by
    have : wrap_res = frodokem.NBAR.wrapping_mul frodokem.NBAR := h_wrap
    subst this; native_decide
  have h_nbar_sq_eq : nbar_sq.val = 64 := by
    rw [h_nbar_sq]; native_decide
  -- massert: out.length = wrap_res
  step
  -- 8 * bytes_lensec
  step as ⟨i1, h_i1⟩
  have h_i1_le : i1.val ≤ 256 := by rw [h_i1]; scalar_tac
  -- b = i1 / nbar_sq
  step as ⟨b, h_b⟩
  have h_b_eq : b.val = B p.sl := by
    rw [h_b, h_i1, h_bl, h_nbar_sq_eq]
    cases p.sl <;> decide
  have h_b_le : b.val ≤ 4 := by rw [h_b_eq]; cases p.sl <;> simp [Spec.FrodoKEM.B]
  have h_b_ge : 1 ≤ b.val := by rw [h_b_eq]; cases p.sl <;> simp [Spec.FrodoKEM.B]
  -- i2 = 1 <<< b  (shift bound: b.val < 64 — auto-discharged)
  step as ⟨i2, h_i2_val, _⟩
  have h_i2_eq : i2.val = 2 ^ B p.sl := by
    rw [h_i2_val, h_b_eq]
    cases p.sl <;> (simp [Spec.FrodoKEM.B]; native_decide)
  have h_i2_ge : 1 ≤ i2.val := by
    rw [h_i2_eq]
    cases p.sl <;> simp [Spec.FrodoKEM.B]
  -- mask = i2 - 1
  step as ⟨mask, h_mask⟩
  have h_mask_eq : mask.val = 2 ^ B p.sl - 1 := by
    rw [h_mask, h_i2_eq]
  -- LOGQ
  step as ⟨logq, h_logq⟩
  have h_logq_eq : logq.val = Spec.FrodoKEM.D p.sl := h_logq
  -- shift = logq - b  (underflow precondition: b ≤ logq)
  step as ⟨shift, h_shift⟩
  · rw [h_b_eq, h_logq_eq]; cases p.sl <;> simp [Spec.FrodoKEM.B, Spec.FrodoKEM.D]
  have h_shift_eq : shift.val = Spec.FrodoKEM.D p.sl - Spec.FrodoKEM.B p.sl := by
    rw [h_shift, h_logq_eq, h_b_eq]
  -- step_by iterator
  step as ⟨iter, h_iter_iter, h_iter_step_by⟩
  -- Derive iter shape from h_iter
  have h_iter_start : iter.iter.start.val = 0 := by rw [h_iter_iter]; rfl
  have h_iter_end : iter.iter.«end».val = nbar * nbar := by
    rw [h_iter_iter, h_nbar_sq_eq]; rfl
  have h_iter_step : iter.step_by.val = 16 := by rw [h_iter_step_by]; rfl
  -- Apply the strengthened outer loop spec for value-level FC
  have hval := frodo_encode_loop0.value.spec p.sl iter out in_bits b mask shift
    h_in_len h_out_len h_iter_end h_iter_step h_iter_start h_b_eq h_mask_eq h_shift_eq
  apply Std.WP.spec_mono hval
  rintro res ⟨hlen, hvals⟩
  refine ⟨hlen, ?_⟩
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  rw [toMatrixQ_getElem]
  rw [sliceToMatrixU16_getElem]
  have hk := hvals ⟨i, hi⟩ ⟨j, hj⟩
  convert hk using 2; try rfl

end Properties.FrodoKEM
