/-
  Matrix/MulAddAsPlusE/Inner.lean — inner @[step] specs for
  `frodo_mul_add_as_plus_e`.

  Split out of `Matrix/MulAddAsPlusE.lean` so the bridges + wrapper file
  can iterate without re-elaborating the 7 cascade specs below.  These
  cascade specs only depend on the foundation modules listed in the
  import block below; nothing here imports the wrapper.

  Contents (in cascade order):

  | Phase | Aeneas-generated name | Depth | Lines |
  |---|---|---|---|
  | 1 (gen)   | `..._loop0_loop0_loop0_loop0` | 4 | innermost |
  | 1 (gen)   | `..._loop0_loop0_loop0`       | 3 | middle |
  | 1 (gen)   | `..._loop0_loop0`             | 2 | outer |
  | 2 (accum) | `..._loop0_loop1_loop0_loop0` | 4 | innermost |
  | 2 (accum) | `..._loop0_loop1_loop0`       | 3 | middle |
  | 2 (accum) | `..._loop0_loop1`             | 2 | outer |
  | both      | `..._loop0`                   | 1 | composes Phase 1 + Phase 2 |

  The wrapper proof + matrix-side bridges live in `MulAddAsPlusE.lean`
  (sibling file).  See that file for the full FC postcondition and the
  algorithm-level docstring. -/
import Properties.FrodoKEM.Basic
import Properties.Iterators
import Axioms.Aes

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

/-! ## Innermost gen loop (Phase 1, depth 3): 8 U16s per AES block

Iterates `k ∈ [iter.start, STRIPE = 8)`; per `k`, packs `block[2k]` /
`block[2k+1]` into a `U16` and writes to `a_row[r*i + j + k]`.

FC post (full):
* `a_row'.length = a_row.length` (length frame)
* For each `kk ∈ [iter.start, 8)`, the entry at `r*i + j + kk` equals
  the little-endian U16 cell from bytes `block[2kk], block[2kk+1]`.
* Entries outside `[r*i + j + iter.start, r*i + j + 8)` are unchanged.
-/
@[step]
theorem frodo_mul_add_as_plus_e_loop0_loop0_loop0_loop0.spec
    (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (a_row : alloc.vec.Vec Std.U16) (r j : Std.Usize)
    (block : Array Std.U8 16#usize)
    (h_iter_end : iter.«end».val = frodokem.frodo_mul_add_as_plus_e.STRIPE.val)
    (h_iter_start : iter.start.val ≤ iter.«end».val)
    (h_bound : r.val * i.val + j.val + frodokem.frodo_mul_add_as_plus_e.STRIPE.val
               ≤ a_row.val.length) :
    frodokem.frodo_mul_add_as_plus_e_loop0_loop0_loop0_loop0 i iter a_row r j block
    ⦃ a_row' =>
        ∃ (hlen : a_row'.val.length = a_row.val.length),
        (∀ kk : ℕ, iter.start.val ≤ kk → ∀ (hkk_lt : kk < iter.«end».val),
           a_row'.val[r.val * i.val + j.val + kk]'(by
             rw [hlen]; have := h_iter_end; have := h_bound; agrind)
             = aesU16Cell block kk) ∧
        (∀ p : ℕ, ∀ (h_p : p < a_row.val.length),
           (p < r.val * i.val + j.val + iter.start.val ∨
            r.val * i.val + j.val + iter.«end».val ≤ p) →
           a_row'.val[p]'(by rw [hlen]; exact h_p) = a_row.val[p]'h_p) ⦄ := by
  rw [frodokem.frodo_mul_add_as_plus_e_loop0_loop0_loop0_loop0.eq_def]
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ k, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    step*
    · -- h_bound for recursive call: index_mut_back preserves length
      have hlen : (index_mut_back i5).val.length = a_row.val.length := by
        simp [__post2, alloc.vec.Vec.set_val_eq, List.length_set]
      agrind
    -- Main goal: combine length frame, middle (per-kk), and unchanged-outside
    -- step* already names a_row'_post1, a_row'_post2, a_row'_post3 for ∃+∧+∧
    have hSTRIPE : frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 8 := by
      unfold frodokem.frodo_mul_add_as_plus_e.STRIPE; rfl
    have hiter_start_lt : iter.start.val < 8 := by agrind
    have hi1_lt : i1.val < 16 := by simp [i1_post]; agrind
    have hi3_lt : i3.val < 16 := by simp [i3_post, i1_post]; agrind
    have hi8_val : i8.val = r.val * i.val + j.val + iter.start.val := by
      simp only [i8_post, i7_post, i6_post]
    have hi8_lt : i8.val < a_row.val.length := by
      rw [hi8_val]; agrind
    have h_set_val : (index_mut_back i5).val = a_row.val.set i8.val i5 := by
      simp [__post2, alloc.vec.Vec.set_val_eq]
    have h_set_length : (index_mut_back i5).val.length = a_row.val.length := by
      rw [h_set_val, List.length_set]
    -- Bridge: i5 = aesU16Cell block iter.start.val
    have hi2_eq : i2 = block.val[2 * iter.start.val]'(by simp []; agrind) := by
      rw [i2_post]; simp [i1_post]
    have hi4_eq : i4 = block.val[2 * iter.start.val + 1]'(by
        simp []; agrind) := by
      rw [i4_post]; simp [i3_post, i1_post]
    have hi5_cell : i5 = aesU16Cell block iter.start.val := by
      apply Std.U16.bv_eq_imp_eq
      have hi2_bv : i2.bv = (block.val[2 * iter.start.val]'(by
          simp []; agrind)).bv := by rw [hi2_eq]
      have hi4_bv : i4.bv = (block.val[2 * iter.start.val + 1]'(by
          simp []; agrind)).bv := by rw [hi4_eq]
      simp only [i5_post, aesU16Cell, Std.Array.make, List.map_cons, List.map_nil]
      rw [getElem!_pos block.val (2 * iter.start.val)
            (by simp []; agrind)]
      rw [getElem!_pos block.val (2 * iter.start.val + 1)
            (by simp []; agrind)]
      rw [hi2_bv, hi4_bv]
    refine ⟨?_, ?_, ?_⟩
    · -- Length frame
      rw [a_row'_post1, h_set_length]
    · -- Middle: per-kk equation, kk ∈ [iter.start, iter.end)
      intro kk hkk_ge hkk_lt
      by_cases hkk_eq : kk = iter.start.val
      · -- kk = iter.start: write at i8, use a_row'_post3 to access it
        subst hkk_eq
        have hdisj : (r.val * i.val + j.val + iter.start.val : ℕ) <
                     r.val * i.val + j.val + iter1.start.val ∨
                     r.val * i.val + j.val + iter.«end».val ≤
                     r.val * i.val + j.val + iter.start.val := by
          left; rw [hstart']; agrind
        have hp_a_row_lt :
            r.val * i.val + j.val + iter.start.val < a_row.val.length := by
          have := h_iter_end; agrind
        have hpost3 := a_row'_post3 (r.val * i.val + j.val + iter.start.val)
                        (by rw [h_set_length]; exact hp_a_row_lt)
                        (by rw [hend']; exact hdisj)
        -- hpost3 : a_row'.val[..]'_ = (index_mut_back i5).val[..]'_
        rw [hpost3]
        -- Goal: (index_mut_back i5).val[..]'_ = aesU16Cell block iter.start
        have h_val_set : (index_mut_back i5).val[r.val * i.val + j.val + iter.start.val]'(by
            rw [h_set_length]; exact hp_a_row_lt)
            = (a_row.val.set i8.val i5)[r.val * i.val + j.val + iter.start.val]'(by
            rw [List.length_set]; exact hp_a_row_lt) := by
          congr 1
        rw [h_val_set]
        calc (a_row.val.set i8.val i5)[r.val * i.val + j.val + iter.start.val]'(by
                rw [List.length_set]; exact hp_a_row_lt)
            = (a_row.val.set i8.val i5)[i8.val]'(by
                rw [List.length_set]; exact hi8_lt) := by
              congr 1; exact hi8_val.symm
          _ = i5 := List.getElem_set_self _
          _ = aesU16Cell block iter.start.val := hi5_cell
      · -- kk > iter.start: use IH (a_row'_post2)
        have hkk_ge' : iter1.start.val ≤ kk := by rw [hstart']; agrind
        have hkk_lt' : kk < iter1.«end».val := by rw [hend']; exact hkk_lt
        exact a_row'_post2 kk hkk_ge' hkk_lt'
    · -- Unchanged outside: p < a_row.length, p < r*i+j+iter.start ∨ r*i+j+iter.end ≤ p
      intro p hp_lt hp_disj
      have hp_disj' : p < r.val * i.val + j.val + iter1.start.val ∨
                      r.val * i.val + j.val + iter1.«end».val ≤ p := by
        rcases hp_disj with h | h
        · left; rw [hstart']; agrind
        · right; rw [hend']; exact h
      rw [a_row'_post3 p (by rw [h_set_length]; exact hp_lt) hp_disj']
      -- Goal: (index_mut_back i5).val[p]'_ = a_row.val[p]'hp_lt
      have h_val_set : (index_mut_back i5).val[p]'(by
          rw [h_set_length]; exact hp_lt)
          = (a_row.val.set i8.val i5)[p]'(by
          rw [List.length_set]; exact hp_lt) := by
        congr 1
      rw [h_val_set]
      have hp_ne : i8.val ≠ p := by
        rw [hi8_val]; rcases hp_disj with h | h
        · agrind
        · agrind
      rw [List.getElem_set_ne hp_ne]
  · have hge : iter.start.val ≥ iter.«end».val := by scalar_tac
    let* ⟨ o, iter1, hnone, hiter_eq ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨trivial, ?_, ?_⟩
    · intro kk hkk_ge hkk_lt
      exact absurd (Nat.lt_of_le_of_lt hkk_ge hkk_lt) (Nat.not_lt.mpr hge)
    · intro p _ _; trivial
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-! ## Middle gen loop (Phase 1, depth 2): STRIPE-strided over N

Iterates `j ∈ [0, i) step STRIPE`; per `j`, builds a 16-byte AES block
encoding `(i1+r, j)`, encrypts it, then dispatches into the depth-3
loop which writes 8 U16s into `a_row[r*i + j ..]`.

Structural post: `a_row.length` preserved.

Uses the AES boundary axiom `cipher_encrypt_block.spec`,
which requires a ghost `k_spec : AES.Key` and a
`validAesExpandedKey cipher k_spec` precondition.  The caller
threads these from the `aes128.new` validity hypothesis. -/
@[step]
theorem frodo_mul_add_as_plus_e_loop0_loop0_loop0.spec
    {k_spec : Spec.AES.Key Spec.AES.Params.aes128}
    (i : Std.Usize)
    (iter : core.iter.adapters.step_by.StepBy
              (core.ops.range.Range Std.Usize))
    (cipher : aes.AesExpandedKey 16#usize)
    (a_row : alloc.vec.Vec Std.U16) (i1 r : Std.Usize)
    (h_iter_end : iter.iter.«end».val = i.val)
    (h_iter_start : iter.iter.start.val ≤ iter.iter.«end».val)
    (h_iter_step : iter.step_by.val =
      frodokem.frodo_mul_add_as_plus_e.STRIPE.val)
    (h_iter_start_mod : iter.iter.start.val %
      frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 0)
    (h_n_mod : i.val %
      frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 0)
    (h_bound : r.val * i.val + i.val ≤ a_row.val.length)
    (h_i_le : i.val ≤ Std.U16.max)
    (h_i1r_le : i1.val + r.val ≤ Std.U16.max)
    (h_aes : validAesExpandedKey cipher k_spec) :
    frodokem.frodo_mul_add_as_plus_e_loop0_loop0_loop0 i iter cipher a_row i1 r
    ⦃ a_row' =>
        ∃ (hlen : a_row'.val.length = a_row.val.length),
        (∀ j_cell : ℕ, iter.iter.start.val ≤ j_cell →
           ∀ (hj_hi : j_cell < iter.iter.«end».val),
           a_row'.val[r.val * i.val + j_cell]'(by
             rw [hlen]; have := h_iter_end; have := h_bound; agrind) =
             aesRowU16 k_spec (i1.val + r.val) j_cell) ∧
        (∀ p : ℕ, ∀ (h_p : p < a_row.val.length),
           (p < r.val * i.val + iter.iter.start.val ∨
            r.val * i.val + iter.iter.«end».val ≤ p) →
           a_row'.val[p]'(by rw [hlen]; exact h_p) = a_row.val[p]'h_p) ⦄ := by
  rw [frodokem.frodo_mul_add_as_plus_e_loop0_loop0_loop0.eq_def]
  have h_step_pos : iter.step_by.val > 0 := by rw [h_iter_step]; scalar_tac
  have h_stripe_pos :
      frodokem.frodo_mul_add_as_plus_e.STRIPE.val > 0 := by scalar_tac
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      rw [h_iter_step]
      have h_align :
          iter.iter.start.val +
          frodokem.frodo_mul_add_as_plus_e.STRIPE.val ≤ i.val := by
        scalar_tac
      have h_i_le_usize : i.val ≤ Std.Usize.max := by scalar_tac
      agrind
    let* ⟨ jo, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [hsome]; simp only []
    have h_a_max : a_row.val.length ≤ Std.Usize.max := by
      have := a_row.property; scalar_tac
    have h_j_lt_i : iter.iter.start.val < i.val := by rw [← h_iter_end]; agrind
    have h_j_le_u16 : iter.iter.start.val ≤ Std.U16.max := by agrind
    have h_align :
        iter.iter.start.val +
        frodokem.frodo_mul_add_as_plus_e.STRIPE.val ≤ i.val := by
      scalar_tac
    have h_inner_bound :
        r.val * i.val + iter.iter.start.val +
        frodokem.frodo_mul_add_as_plus_e.STRIPE.val ≤ a_row.val.length := by
      agrind
    have h_iter1_end : iter1.iter.«end».val = i.val := by
      rw [hend']; exact h_iter_end
    have h_iter1_start : iter1.iter.start.val ≤ iter1.iter.«end».val := by
      rw [hstart', hend', h_iter_end, h_iter_step]; agrind
    have h_iter1_step : iter1.step_by.val =
        frodokem.frodo_mul_add_as_plus_e.STRIPE.val := by
      rw [hstep']; exact h_iter_step
    have h_iter1_mod : iter1.iter.start.val %
        frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 0 := by
      rw [hstart', h_iter_step, Nat.add_mod, h_iter_start_mod, Nat.mod_self]
      rfl
    step*
    -- Compose IH (a_row'_post*) with inner-loop spec (a_row1_post*).
    -- Key sub-lemma: block5 = aesEncryptedBlock k_spec (i1+r) iter.start
    have h_stripe_eq : frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 8 := by
      unfold frodokem.frodo_mul_add_as_plus_e.STRIPE; rfl
    have h_block4 : block4 = aesCounterBlock (i1.val + r.val) iter.iter.start.val := by
      have h_i2_le : i2.val ≤ Std.U16.max := by rw [i2_post]; scalar_tac
      have h_i2_eq : i2.val = i1.val + r.val := i2_post
      have h_row_bytes_eq : row_bytes.val =
          [⟨BitVec.ofNat 8 ((i1.val + r.val) % 256)⟩,
           ⟨BitVec.ofNat 8 ((i1.val + r.val) / 256)⟩] := by
        rw [row_bytes_post, i3_post]
        rw [usize_cast_U16_toLEBytes i2 h_i2_le, h_i2_eq]
        simp []
      have h_j_bytes_eq : j_bytes.val =
          [⟨BitVec.ofNat 8 (iter.iter.start.val % 256)⟩,
           ⟨BitVec.ofNat 8 (iter.iter.start.val / 256)⟩] := by
        rw [j_bytes_post, i4_post]
        rw [usize_cast_U16_toLEBytes iter.iter.start h_j_le_u16]
        simp []
      subst block4_post block3_post block2_post block1_post
      subst i5_post i6_post i7_post i8_post
      unfold aesCounterBlock
      simp [Std.Array.set, Array.repeat, h_row_bytes_eq, h_j_bytes_eq]
    have h_block5 :
        block5 = aesEncryptedBlock k_spec (i1.val + r.val) iter.iter.start.val :=
      aesEncryptedBlock_of_post k_spec block4 block5
        (i1.val + r.val) iter.iter.start.val block5_post h_block4
    refine ⟨?_, ?_, ?_⟩
    · -- length: a_row'.length = a_row1.length = a_row.length
      agrind
    · -- per-cell FC on [iter.start, iter.end)
      intro j_cell hj_lo hj_hi
      by_cases hj_split : j_cell < iter1.iter.start.val
      · -- j_cell ∈ [iter.start, iter.start + STRIPE): use this iteration's inner-loop write
        have h_kk_lt : j_cell - iter.iter.start.val <
            frodokem.frodo_mul_add_as_plus_e.STRIPE.val := by
          rw [hstart', h_iter_step] at hj_split; agrind
        have h_p_lt : r.val * i.val + j_cell < r.val * i.val + iter1.iter.start.val := by
          agrind
        have h_p_bound : r.val * i.val + j_cell < a_row.val.length := by
          have := h_iter_end; agrind
        have h_p_bound1 : r.val * i.val + j_cell < a_row1.val.length := by
          rw [a_row1_post1]; exact h_p_bound
        -- a_row'[r*i+j_cell]'_ = a_row1[r*i+j_cell]'_
        have hframe := a_row'_post3 (r.val * i.val + j_cell) h_p_bound1 (Or.inl h_p_lt)
        -- hframe: a_row'.val[r*i+j_cell]'_ = a_row1.val[r*i+j_cell]'_
        rw [hframe]
        -- Now: a_row1.val[r*i+j_cell]'_ = aesRowU16 k_spec (i1+r) j_cell
        -- Use a_row1_post2 at index (j_cell - iter.start) which gives strict access
        have h_post2 := a_row1_post2 (j_cell - iter.iter.start.val)
                          (Nat.zero_le _) h_kk_lt
        -- h_post2: a_row1.val[r*i+iter.start+(j_cell-iter.start)]'_ = aesU16Cell block5 _
        -- Bridge indices via congr
        have h_idx_eq : r.val * i.val + j_cell =
            r.val * i.val + iter.iter.start.val + (j_cell - iter.iter.start.val) := by
          agrind
        have h_a_row1_idx : a_row1.val[r.val * i.val + j_cell]'(by
            have := a_row1_post1; agrind)
            = a_row1.val[r.val * i.val + iter.iter.start.val +
                         (j_cell - iter.iter.start.val)]'(by
            have := a_row1_post1; agrind) := by
          congr 1
        rw [h_a_row1_idx, h_post2, h_block5]
        rw [← aesRowU16_aligned k_spec (i1.val + r.val) iter.iter.start.val
              (j_cell - iter.iter.start.val) (by rw [← h_stripe_eq]; exact h_iter_start_mod)
              (by rw [← h_stripe_eq]; exact h_kk_lt)]
        congr 1
        agrind
      · -- j_cell ∈ [iter1.start, iter1.end): use the IH directly
        have h_iter1_hi : j_cell < iter1.iter.«end».val := by
          rw [h_iter1_end, ← h_iter_end]; exact hj_hi
        exact a_row'_post2 j_cell (by agrind) h_iter1_hi
    · -- frame outside [r*i + iter.start, r*i + iter.end)
      intro p hp_lt hp_outside
      -- a_row'[p]'_ = a_row1[p]'_ (frame from IH)
      have h_iter1_outside :
          p < r.val * i.val + iter1.iter.start.val ∨
          r.val * i.val + iter1.iter.«end».val ≤ p := by
        cases hp_outside with
        | inl h_lo => left; rw [hstart', h_iter_step]; agrind
        | inr h_hi => right; rw [h_iter1_end]; rw [h_iter_end] at h_hi; exact h_hi
      rw [a_row'_post3 p (by rw [a_row1_post1]; exact hp_lt) h_iter1_outside]
      -- a_row1[p]'_ = a_row[p]'_ (frame from inner loop)
      have h_inner_outside :
          p < r.val * i.val + iter.iter.start.val + 0 ∨
          r.val * i.val + iter.iter.start.val +
            frodokem.frodo_mul_add_as_plus_e.STRIPE.val ≤ p := by
        cases hp_outside with
        | inl h_lo => left; agrind
        | inr h_hi => right; agrind
      exact a_row1_post3 p hp_lt h_inner_outside
  · have hge : iter.iter.start.val ≥ iter.iter.«end».val := by scalar_tac
    let* ⟨ o, iter1, hnone, hiter_eq ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨trivial, ?_, ?_⟩
    · intro j_cell h1 h2
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.not_lt.mpr hge)
    · intro p _ _; trivial
termination_by iter.iter.«end».val - iter.iter.start.val
decreasing_by agrind

/-! ## Phase 1 outer loop (depth 1): per-tile-row r ∈ [0, ROWS) -/
@[step]
theorem frodo_mul_add_as_plus_e_loop0_loop0.spec
    {k_spec : Spec.AES.Key Spec.AES.Params.aes128}
    (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (cipher : aes.AesExpandedKey 16#usize)
    (a_row : alloc.vec.Vec Std.U16) (i1 : Std.Usize)
    (h_n_mod : i.val %
      frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 0)
    (h_a_row_len : a_row.val.length =
      frodokem.frodo_mul_add_as_plus_e.ROWS.val * i.val)
    (h_iter_end : iter.«end».val =
      frodokem.frodo_mul_add_as_plus_e.ROWS.val)
    (h_iter_start : iter.start.val ≤ iter.«end».val)
    (h_i_le : i.val ≤ Std.U16.max)
    (h_i1_le : i1.val + frodokem.frodo_mul_add_as_plus_e.ROWS.val ≤ Std.U16.max)
    (h_aes : validAesExpandedKey cipher k_spec) :
    frodokem.frodo_mul_add_as_plus_e_loop0_loop0 i iter cipher a_row i1
      ⦃ a_row' =>
          ∃ (hlen : a_row'.val.length = a_row.val.length),
          (∀ r : ℕ, iter.start.val ≤ r → ∀ (hr_hi : r < iter.«end».val),
            ∀ j : ℕ, ∀ (hj : j < i.val),
              a_row'.val[r * i.val + j]'(by
                rw [hlen, h_a_row_len]
                have := h_iter_end
                have h1 : r + 1 ≤ frodokem.frodo_mul_add_as_plus_e.ROWS.val := by agrind
                calc r * i.val + j
                    < r * i.val + i.val := by agrind
                  _ = (r + 1) * i.val := by ring
                  _ ≤ frodokem.frodo_mul_add_as_plus_e.ROWS.val * i.val :=
                    Nat.mul_le_mul_right _ h1) =
                aesRowU16 k_spec (i1.val + r) j) ∧
          (∀ p : ℕ, ∀ (h_p : p < a_row.val.length),
            (p < iter.start.val * i.val ∨ iter.«end».val * i.val ≤ p) →
            a_row'.val[p]'(by rw [hlen]; exact h_p) = a_row.val[p]'h_p) ⦄ := by
  rw [frodokem.frodo_mul_add_as_plus_e_loop0_loop0.eq_def]
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ ro, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have h_r_lt : iter.start.val < frodokem.frodo_mul_add_as_plus_e.ROWS.val := by
      rw [← h_iter_end]; exact hlt
    have h_bound_c2 :
        iter.start.val * i.val + i.val ≤ a_row.val.length := by
      rw [h_a_row_len]
      have h_le : iter.start.val + 1 ≤ frodokem.frodo_mul_add_as_plus_e.ROWS.val := by
        agrind
      calc iter.start.val * i.val + i.val
          = (iter.start.val + 1) * i.val := by ring
        _ ≤ frodokem.frodo_mul_add_as_plus_e.ROWS.val * i.val :=
          Nat.mul_le_mul_right _ h_le
    have h_i1r_le : i1.val + iter.start.val ≤ Std.U16.max := by agrind
    step*
    -- After step*: a_row1_post* (from cascade-2 with r := iter.start),
    --              a_row'_post* (from IH on iter1 with iter1.start = iter.start+1)
    have h_iter2_start : iter2.iter.start.val = 0 := by rw [iter2_post1]; rfl
    have h_iter2_end : iter2.iter.«end».val = i.val := by rw [iter2_post1]
    have h_iter1_eq : iter1.start.val = iter.start.val + 1 := hstart'
    have h_iter1_end_eq : iter1.«end» = iter.«end» := hend'
    have h_iter1_end_val : iter1.«end».val = iter.«end».val := by rw [h_iter1_end_eq]
    refine ⟨?_, ?_, ?_⟩
    · -- length
      have := a_row1_post1; agrind
    · -- per-row FC
      intro r' hr'_lo hr'_hi j hj
      by_cases h_split : r' = iter.start.val
      · subst h_split
        have h_p_bound_a_row : iter.start.val * i.val + j < a_row.val.length := by
          calc iter.start.val * i.val + j
              < iter.start.val * i.val + i.val := by agrind
            _ ≤ _ := h_bound_c2
        have h_p_bound_a_row1 :
            iter.start.val * i.val + j < a_row1.val.length := by
          rw [a_row1_post1]; exact h_p_bound_a_row
        have h_p_lt_iter1 :
            iter.start.val * i.val + j < iter1.start.val * i.val := by
          rw [h_iter1_eq]
          calc iter.start.val * i.val + j
              < iter.start.val * i.val + i.val := by agrind
            _ = (iter.start.val + 1) * i.val := by ring
        rw [a_row'_post3 _ h_p_bound_a_row1 (Or.inl h_p_lt_iter1)]
        have h_j_lo : iter2.iter.start.val ≤ j := by rw [h_iter2_start]; agrind
        have h_j_hi : j < iter2.iter.«end».val := by rw [h_iter2_end]; exact hj
        exact a_row1_post2 j h_j_lo h_j_hi
      · have hr'_lo' : iter1.start.val ≤ r' := by rw [h_iter1_eq]; agrind
        have hr'_hi' : r' < iter1.«end».val := by rw [h_iter1_end_val]; exact hr'_hi
        exact a_row'_post2 r' hr'_lo' hr'_hi' j hj
    · -- frame outside [iter.start * i, iter.end * i)
      intro p hp_lt hp_out
      have h_p_a_row1 : p < a_row1.val.length := by rw [a_row1_post1]; exact hp_lt
      have h_iter1_out :
          p < iter1.start.val * i.val ∨ iter1.«end».val * i.val ≤ p := by
        cases hp_out with
        | inl h_lo =>
          left
          rw [h_iter1_eq]
          calc p < iter.start.val * i.val := h_lo
            _ ≤ (iter.start.val + 1) * i.val := Nat.mul_le_mul_right _ (by agrind)
        | inr h_hi =>
          right; rw [h_iter1_end_val]; exact h_hi
      rw [a_row'_post3 p h_p_a_row1 h_iter1_out]
      have h_c2_out :
          p < iter.start.val * i.val + iter2.iter.start.val ∨
          iter.start.val * i.val + iter2.iter.«end».val ≤ p := by
        rw [h_iter2_start, h_iter2_end]
        cases hp_out with
        | inl h_lo => left; agrind
        | inr h_hi =>
          right
          have : (iter.start.val + 1) * i.val ≤ iter.«end».val * i.val :=
            Nat.mul_le_mul_right _ (by agrind)
          calc iter.start.val * i.val + i.val
              = (iter.start.val + 1) * i.val := by ring
            _ ≤ iter.«end».val * i.val := this
            _ ≤ p := h_hi
      exact a_row1_post3 p hp_lt h_c2_out
  · have hge : iter.start.val ≥ iter.«end».val := by scalar_tac
    let* ⟨ o, iter1, hnone, hiter_eq ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨trivial, ?_, ?_⟩
    · intro r hr_lo hr_hi j _
      exact absurd (Nat.lt_of_le_of_lt hr_lo hr_hi) (Nat.not_lt.mpr hge)
    · intro p _ _; trivial
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-! ## Innermost accumulate loop (Phase 2, depth 2): j ∈ [0, N)

The autovectorised kernel processes the `ROWS = 4` tile rows as four
separate contiguous slices `r0..r3` and accumulates their dot-products
with the secret column `s_k` in four scalar registers `a0..a3`; the
per-column write into `out` happens once, in the enclosing `k`-loop.

Post (value-level, wrapping `U16`): each output register equals the
partial fold `accDot rᵣ s_k aᵣ iter.start N`, seeded with the incoming
accumulator `aᵣ`. -/

/-- Pure wrapping-`U16` dot-product accumulator over the row slice `u` and
column slice `v`, from `j_start` to `j_end`, seeded with `init`. -/
private def accDot (u v : List Std.U16) (init : Std.U16) (j_start j_end : ℕ) : Std.U16 :=
  (List.range' j_start (j_end - j_start)).foldl
    (fun acc j => core.num.U16.wrapping_add acc (core.num.U16.wrapping_mul u[j]! v[j]!))
    init

private theorem accDot_self (u v : List Std.U16) (init : Std.U16) (j : ℕ) :
    accDot u v init j j = init := by
  unfold accDot; simp

private theorem accDot_succ (u v : List Std.U16) (init : Std.U16) (j_start j_end : ℕ)
    (h : j_start < j_end) :
    accDot u v init j_start j_end =
      accDot u v
        (core.num.U16.wrapping_add init (core.num.U16.wrapping_mul u[j_start]! v[j_start]!))
        (j_start + 1) j_end := by
  unfold accDot
  have h_cons : List.range' j_start (j_end - j_start) =
      j_start :: List.range' (j_start + 1) (j_end - (j_start + 1)) := by
    rcases h_len : (j_end - j_start) with _ | m
    · omega
    · simp [List.range']; omega
  rw [h_cons, List.foldl_cons]

/-- j-accumulator leaf: four parallel wrapping-`U16` dot-products. -/
@[step]
theorem frodo_mul_add_as_plus_e_loop0_loop1_loop0.spec
    (iter : core.ops.range.Range Std.Usize)
    (r0 r1 r2 r3 s_k : Slice Std.U16)
    (a0 a1 a2 a3 : Std.U16) (N : ℕ)
    (h_end : iter.«end».val = N)
    (h_start : iter.start.val ≤ N)
    (h_r0 : r0.length = N) (h_r1 : r1.length = N) (h_r2 : r2.length = N)
    (h_r3 : r3.length = N) (h_sk : s_k.length = N) :
    frodokem.frodo_mul_add_as_plus_e_loop0_loop1_loop0 iter r0 r1 r2 r3 s_k a0 a1 a2 a3
    ⦃ (b0 : Std.U16) (b1 : Std.U16) (b2 : Std.U16) (b3 : Std.U16) =>
        b0 = accDot r0.val s_k.val a0 iter.start.val N ∧
        b1 = accDot r1.val s_k.val a1 iter.start.val N ∧
        b2 = accDot r2.val s_k.val a2 iter.start.val N ∧
        b3 = accDot r3.val s_k.val a3 iter.start.val N ⦄ := by
  rw [frodokem.frodo_mul_add_as_plus_e_loop0_loop1_loop0.eq_def]
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ j, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have h_j_lt : iter.start.val < N := by rw [← h_end]; exact hlt
    step*
    have h_r0b : r0.val[iter.start.val]! = i := by
      rw [i_post, getElem!_pos r0.val iter.start.val (by scalar_tac)]
    have h_r1b : r1.val[iter.start.val]! = i2 := by
      rw [i2_post, getElem!_pos r1.val iter.start.val (by scalar_tac)]
    have h_r2b : r2.val[iter.start.val]! = i4 := by
      rw [i4_post, getElem!_pos r2.val iter.start.val (by scalar_tac)]
    have h_r3b : r3.val[iter.start.val]! = i6 := by
      rw [i6_post, getElem!_pos r3.val iter.start.val (by scalar_tac)]
    have h_sb : s_k.val[iter.start.val]! = sj := by
      rw [sj_post, getElem!_pos s_k.val iter.start.val (by scalar_tac)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [accDot_succ r0.val s_k.val a0 iter.start.val N h_j_lt, h_r0b, h_sb,
          ← i1_post, ← a01_post, b0_post1, hstart']
    · rw [accDot_succ r1.val s_k.val a1 iter.start.val N h_j_lt, h_r1b, h_sb,
          ← i3_post, ← a11_post, b0_post2, hstart']
    · rw [accDot_succ r2.val s_k.val a2 iter.start.val N h_j_lt, h_r2b, h_sb,
          ← i5_post, ← a21_post, b0_post3, hstart']
    · rw [accDot_succ r3.val s_k.val a3 iter.start.val N h_j_lt, h_r3b, h_sb,
          ← i7_post, ← a31_post, b0_post4, hstart']
  · have hge : iter.start.val ≥ iter.«end».val := by scalar_tac
    have h_eq : iter.start.val = N := by omega
    let* ⟨ o, iter1, hnone, hiter_eq ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    rw [h_eq, accDot_self, accDot_self, accDot_self, accDot_self]
    exact ⟨rfl, rfl, rfl, rfl⟩
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

/-! ## Phase 2 helper: accumulate the tile into `out` -/

/-- **accDot → macSum bridge (U16 level).**  When the leaf's row slice `rr`
and column slice `s_k` project cellwise to `a_row[r*i+·]` and `s[k*i+·]`
(so their products agree), the `out`-cell plus the seeded-`0` dot product
`accDot rr s_k 0 0 j_end` equals the `macSum` fold seeded at the `out` cell. -/
private theorem macSum_eq_out_add_accDot (out a_row s s_k rr : List Std.U16)
    (i NBAR i1 k r : ℕ) :
    ∀ j_end, (∀ j, j < j_end →
        core.num.U16.wrapping_mul a_row[r * i + j]! s[k * i + j]! =
          core.num.U16.wrapping_mul rr[j]! s_k[j]!) →
      macSum out a_row s i NBAR i1 k r 0 j_end =
        core.num.U16.wrapping_add out[(i1 + r) * NBAR + k]!
          (accDot rr s_k 0#u16 0 j_end) := by
  intro j_end
  induction j_end with
  | zero => intro _; rw [macSum_self, accDot_self]; symm; bv_tac 16
  | succ n ih =>
    intro h_prod
    have h_range : List.range' 0 (n + 1 - 0) = List.range' 0 n ++ [n] := by
      simp [List.range'_concat]
    have h_ms : macSum out a_row s i NBAR i1 k r 0 (n + 1) =
        core.num.U16.wrapping_add (macSum out a_row s i NBAR i1 k r 0 n)
          (core.num.U16.wrapping_mul a_row[r * i + n]! s[k * i + n]!) := by
      unfold macSum; rw [h_range]; simp [List.foldl_append]
    have h_ad : accDot rr s_k 0#u16 0 (n + 1) =
        core.num.U16.wrapping_add (accDot rr s_k 0#u16 0 n)
          (core.num.U16.wrapping_mul rr[n]! s_k[n]!) := by
      unfold accDot; rw [h_range]; simp [List.foldl_append]
    rw [h_ms, ih (fun j hj => h_prod j (Nat.lt_succ_of_lt hj)), h_ad,
        h_prod n (Nat.lt_succ_self n)]
    bv_tac 16

/- Fold the 32-op four-cell write block out of the middle loop's body, so the
loop spec's `step*` only sees `leaf; write4; recurse`. -/
#decompose frodokem.frodo_mul_add_as_plus_e_loop0_loop1
    frodo_mul_add_as_plus_e_loop0_loop1.fold
  letAt 1 (branch 1 (letRange 5 32)) => mac_write4

set_option maxHeartbeats 800000 in
/-- **Spec for `mac_write4`** — the four `out[(i1+r)*NBAR+k] += aᵣ` increments
(one per tile row `r ∈ [0, 4)`), plus the frame outside those four cells. -/
@[step]
theorem mac_write4.spec
    (out : Slice Std.U16) (i1 k : Std.Usize) (a0 a1 a2 a3 : Std.U16) (i : ℕ)
    (h_out_len : out.length = i * frodokem.NBAR.val)
    (h_i1_bound : i1.val + frodokem.frodo_mul_add_as_plus_e.ROWS.val ≤ i)
    (h_k : k.val < frodokem.NBAR.val)
    (h_overflow : i * frodokem.NBAR.val ≤ Std.Usize.max) :
    mac_write4 out i1 k a0 a1 a2 a3
    ⦃ out' =>
          out'.length = out.length ∧
          out'.val[(i1.val + 0) * frodokem.NBAR.val + k.val]! =
            core.num.U16.wrapping_add out.val[(i1.val + 0) * frodokem.NBAR.val + k.val]! a0 ∧
          out'.val[(i1.val + 1) * frodokem.NBAR.val + k.val]! =
            core.num.U16.wrapping_add out.val[(i1.val + 1) * frodokem.NBAR.val + k.val]! a1 ∧
          out'.val[(i1.val + 2) * frodokem.NBAR.val + k.val]! =
            core.num.U16.wrapping_add out.val[(i1.val + 2) * frodokem.NBAR.val + k.val]! a2 ∧
          out'.val[(i1.val + 3) * frodokem.NBAR.val + k.val]! =
            core.num.U16.wrapping_add out.val[(i1.val + 3) * frodokem.NBAR.val + k.val]! a3 ∧
          (∀ p, (∀ r, r < 4 → p ≠ (i1.val + r) * frodokem.NBAR.val + k.val) →
            out'.val[p]! = out.val[p]!) ⦄ := by
  unfold mac_write4
  have hNB : frodokem.NBAR.val = 8 := NBAR_val
  have hROWS : frodokem.frodo_mul_add_as_plus_e.ROWS.val = 4 := frodo_mul_add_as_plus_e_ROWS_val
  have hcell : ∀ r : ℕ, r < 4 → (i1.val + r) * frodokem.NBAR.val + k.val < out.length := by
    intro r hr
    rw [h_out_len]
    calc (i1.val + r) * frodokem.NBAR.val + k.val
        < (i1.val + r) * frodokem.NBAR.val + frodokem.NBAR.val := by omega
      _ = (i1.val + r + 1) * frodokem.NBAR.val := by ring
      _ ≤ i * frodokem.NBAR.val := Nat.mul_le_mul_right _ (by omega)
  step*
  have e11 : i11.val = (i1.val + 0) * frodokem.NBAR.val + k.val := by rw [i11_post, i10_post, i5_post]
  have e18 : i18.val = (i1.val + 1) * frodokem.NBAR.val + k.val := by rw [i18_post, i17_post, i12_post]
  have e25 : i25.val = (i1.val + 2) * frodokem.NBAR.val + k.val := by rw [i25_post, i24_post, i19_post]
  have e32 : i32.val = (i1.val + 3) * frodokem.NBAR.val + k.val := by rw [i32_post, i31_post, i26_post]
  have h7 : i7.val = i11.val := by rw [i7_post, i11_post, i6_post, i10_post]
  have h14 : i14.val = i18.val := by rw [i14_post, i18_post, i13_post, i17_post]
  have h21 : i21.val = i25.val := by rw [i21_post, i25_post, i20_post, i24_post]
  have h28 : i28.val = i32.val := by rw [i28_post, i32_post, i27_post, i31_post]
  have hb0 : i11.val < out.val.length := by
    rw [show out.val.length = out.length from rfl, e11]; exact hcell 0 (by omega)
  have hb1 : i18.val < out.val.length := by
    rw [show out.val.length = out.length from rfl, e18]; exact hcell 1 (by omega)
  have hb2 : i25.val < out.val.length := by
    rw [show out.val.length = out.length from rfl, e25]; exact hcell 2 (by omega)
  have hb3 : i32.val < out.val.length := by
    rw [show out.val.length = out.length from rfl, e32]; exact hcell 3 (by omega)
  have ne_14_11 : i14.val ≠ i11.val := by rw [h14, e18, e11, hNB]; omega
  have ne_21_18 : i21.val ≠ i18.val := by rw [h21, e25, e18, hNB]; omega
  have ne_21_11 : i21.val ≠ i11.val := by rw [h21, e25, e11, hNB]; omega
  have ne_28_25 : i28.val ≠ i25.val := by rw [h28, e32, e25, hNB]; omega
  have ne_28_18 : i28.val ≠ i18.val := by rw [h28, e32, e18, hNB]; omega
  have ne_28_11 : i28.val ≠ i11.val := by rw [h28, e32, e11, hNB]; omega
  have v0 : i9 = core.num.U16.wrapping_add out.val[i11.val]! a0 := by
    rw [i9_post, i8_post, getElem!_pos out.val i11.val hb0]; simp only [h7]
  have v1 : i16 = core.num.U16.wrapping_add out.val[i18.val]! a1 := by
    rw [i16_post, i15_post]; simp only [out1_post, Slice.set_val_eq]
    rw [getElem!_pos out.val i18.val hb1]; simp_lists [ne_14_11, h14]
  have v2 : i23 = core.num.U16.wrapping_add out.val[i25.val]! a2 := by
    rw [i23_post, i22_post]; simp only [out2_post, out1_post, Slice.set_val_eq]
    rw [getElem!_pos out.val i25.val hb2]; simp_lists [ne_21_18, ne_21_11, h21]
  have v3 : i30 = core.num.U16.wrapping_add out.val[i32.val]! a3 := by
    rw [i30_post, i29_post]; simp only [out3_post, out2_post, out1_post, Slice.set_val_eq]
    rw [getElem!_pos out.val i32.val hb3]; simp_lists [ne_28_25, ne_28_18, ne_28_11, h28]
  have hval : out'.val =
      ((((out.val.set i11.val i9).set i18.val i16).set i25.val i23).set i32.val i30) := by
    rw [out'_post, Slice.set_val_eq, out3_post, Slice.set_val_eq, out2_post,
        Slice.set_val_eq, out1_post, Slice.set_val_eq]
  have hlen : out'.length = out.length := by
    rw [out'_post, out3_post, out2_post, out1_post]; simp only [Slice.set_length]
  have c10 : i11.val ≠ i18.val := by rw [e11, e18, hNB]; omega
  have c20 : i11.val ≠ i25.val := by rw [e11, e25, hNB]; omega
  have c21 : i18.val ≠ i25.val := by rw [e18, e25, hNB]; omega
  have c30 : i11.val ≠ i32.val := by rw [e11, e32, hNB]; omega
  have c31 : i18.val ≠ i32.val := by rw [e18, e32, hNB]; omega
  have c32 : i25.val ≠ i32.val := by rw [e25, e32, hNB]; omega
  have c01 : i18.val ≠ i11.val := c10.symm
  have c02 : i25.val ≠ i11.val := c20.symm
  have c12 : i25.val ≠ i18.val := c21.symm
  have c03 : i32.val ≠ i11.val := c30.symm
  have c13 : i32.val ≠ i18.val := c31.symm
  have c23 : i32.val ≠ i25.val := c32.symm
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e11, hval]; simp_lists [c10, c20, c30]
    rw [← getElem!_pos out.val i11.val hb0]; exact v0
  · rw [← e18, hval]; simp_lists [c01, c21, c31]
    rw [← getElem!_pos out.val i18.val hb1]; exact v1
  · rw [← e25, hval]; simp_lists [c02, c12, c32]
    rw [← getElem!_pos out.val i25.val hb2]; exact v2
  · rw [← e32, hval]; simp_lists [c03, c13, c23]
    rw [← getElem!_pos out.val i32.val hb3]; exact v3
  · intro p hp_out
    have hp11 : p ≠ i11.val := by rw [e11]; exact hp_out 0 (by omega)
    have hp18 : p ≠ i18.val := by rw [e18]; exact hp_out 1 (by omega)
    have hp25 : p ≠ i25.val := by rw [e25]; exact hp_out 2 (by omega)
    have hp32 : p ≠ i32.val := by rw [e32]; exact hp_out 3 (by omega)
    rw [hval]; simp_lists [hp11, hp18, hp25, hp32]

/-! ## Phase 2 helper: middle loop -/
/-- Middle loop over `k ∈ [0, NBAR)`.  For each `k` the leaf computes the four
dot products of the tile rows with column `s_k = s[k*N .. (k+1)*N]`, then the
four cells `out[(i1+r)*NBAR + k]` are incremented once.  `a_row` is a ghost
parameter tying the row slices `r0..r3` back to the flat AES-row buffer so the
post can be stated with `macSum`. -/
@[step]
theorem frodo_mul_add_as_plus_e_loop0_loop1.spec
    (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (out s : Slice Std.U16) (i1 : Std.Usize)
    (r0 r1 r2 r3 : Slice Std.U16) (a_row : alloc.vec.Vec Std.U16)
    (h_iter_end : iter.«end».val = frodokem.NBAR.val)
    (h_iter_start : iter.start.val ≤ iter.«end».val)
    (h_a_row_len : a_row.val.length =
      frodokem.frodo_mul_add_as_plus_e.ROWS.val * i.val)
    (h_s_len : s.length = frodokem.NBAR.val * i.val)
    (h_out_len : out.length = i.val * frodokem.NBAR.val)
    (h_i1_bound : i1.val + frodokem.frodo_mul_add_as_plus_e.ROWS.val ≤ i.val)
    (h_overflow : i.val * frodokem.NBAR.val ≤ Std.Usize.max)
    (h_r0_len : r0.length = i.val) (h_r1_len : r1.length = i.val)
    (h_r2_len : r2.length = i.val) (h_r3_len : r3.length = i.val)
    (h_r0_rel : ∀ j, j < i.val → r0.val[j]! = a_row.val[0 * i.val + j]!)
    (h_r1_rel : ∀ j, j < i.val → r1.val[j]! = a_row.val[1 * i.val + j]!)
    (h_r2_rel : ∀ j, j < i.val → r2.val[j]! = a_row.val[2 * i.val + j]!)
    (h_r3_rel : ∀ j, j < i.val → r3.val[j]! = a_row.val[3 * i.val + j]!) :
    frodokem.frodo_mul_add_as_plus_e_loop0_loop1 i iter out s i1 r0 r1 r2 r3
    ⦃ out' =>
        out'.length = out.length ∧
        (∀ r', r' < frodokem.frodo_mul_add_as_plus_e.ROWS.val →
         ∀ k', iter.start.val ≤ k' → k' < iter.«end».val →
          out'.val[(i1.val + r') * frodokem.NBAR.val + k']! =
            macSum out.val a_row.val s.val i.val frodokem.NBAR.val i1.val k' r' 0 i.val) ∧
        (∀ p, (∀ r', r' < frodokem.frodo_mul_add_as_plus_e.ROWS.val →
            ∀ k', iter.start.val ≤ k' → k' < iter.«end».val →
             p ≠ (i1.val + r') * frodokem.NBAR.val + k') →
          out'.val[p]! = out.val[p]!) ⦄ := by
  rw [frodo_mul_add_as_plus_e_loop0_loop1.fold]
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _k, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have hNB : frodokem.NBAR.val = 8 := NBAR_val
    have hROWS : frodokem.frodo_mul_add_as_plus_e.ROWS.val = 4 := frodo_mul_add_as_plus_e_ROWS_val
    have h_k_lt : iter.start.val < frodokem.NBAR.val := by rw [← h_iter_end]; exact hlt
    have h_ki_max : iter.start.val * i.val ≤ Std.Usize.max := by
      calc iter.start.val * i.val ≤ frodokem.NBAR.val * i.val :=
             Nat.mul_le_mul_right _ (le_of_lt h_k_lt)
        _ = i.val * frodokem.NBAR.val := by ring
        _ ≤ _ := h_overflow
    have h_k1i_max : (iter.start.val + 1) * i.val ≤ Std.Usize.max := by
      calc (iter.start.val + 1) * i.val ≤ frodokem.NBAR.val * i.val :=
             Nat.mul_le_mul_right _ h_k_lt
        _ = i.val * frodokem.NBAR.val := by ring
        _ ≤ _ := h_overflow
    have h_k1i_slen : (iter.start.val + 1) * i.val ≤ s.length := by
      rw [h_s_len]
      calc (iter.start.val + 1) * i.val ≤ frodokem.NBAR.val * i.val :=
             Nat.mul_le_mul_right _ h_k_lt
        _ = frodokem.NBAR.val * i.val := rfl
    have h_iter1_end : iter1.«end».val = frodokem.NBAR.val := by rw [hend']; exact h_iter_end
    step*
    · simp only [i4_post, i3_post, i2_post, Nat.add_mul, Nat.one_mul]; omega
    · simp only [i4_post, i3_post, i2_post, h_r0_len, Nat.add_mul, Nat.one_mul]; omega
    · simp only [i4_post, i3_post, i2_post, h_r1_len, Nat.add_mul, Nat.one_mul]; omega
    · simp only [i4_post, i3_post, i2_post, h_r2_len, Nat.add_mul, Nat.one_mul]; omega
    · simp only [i4_post, i3_post, i2_post, h_r3_len, Nat.add_mul, Nat.one_mul]; omega
    · -- combine: leaf accDot + write4 cells + recursion
      have hi4i2 : i4.val - i2.val = i.val := by
        rw [i4_post, i3_post, i2_post, Nat.add_mul, Nat.one_mul]; omega
      have hsk : ∀ j, j < i.val → s_k.val[j]! = s.val[iter.start.val * i.val + j]! := by
        intro j hj
        have hb : iter.start.val * i.val + j < s.val.length := by
          rw [show s.val.length = s.length from rfl, h_s_len]
          calc iter.start.val * i.val + j < iter.start.val * i.val + i.val := by omega
            _ = (iter.start.val + 1) * i.val := by ring
            _ ≤ frodokem.NBAR.val * i.val := Nat.mul_le_mul_right _ h_k_lt
        rw [s_k_post1, ← i2_post]
        have hjb : j < i4.val - i2.val := by rw [hi4i2]; exact hj
        have hb' : i2.val + j < s.val.length := by rw [i2_post]; exact hb
        simp only [List.slice]; simp_lists
      have hmac : ∀ (r' : ℕ) (rr : Slice Std.U16) (ar : Std.U16),
          (∀ j, j < i.val → rr.val[j]! = a_row.val[r' * i.val + j]!) →
          ar = accDot rr.val s_k.val 0#u16 0 (i4.val - i2.val) →
          core.num.U16.wrapping_add out.val[(i1.val + r') * frodokem.NBAR.val + iter.start.val]! ar =
            macSum out.val a_row.val s.val i.val frodokem.NBAR.val i1.val iter.start.val r' 0 i.val := by
        intro r' rr ar hrel har
        rw [har, hi4i2, ← macSum_eq_out_add_accDot out.val a_row.val s.val s_k.val rr.val
              i.val frodokem.NBAR.val i1.val iter.start.val r' i.val
              (fun j hj => by rw [hrel j hj, hsk j hj])]
      refine ⟨by rw [out'_post1, s1_post1], ?_, ?_⟩
      · -- FC
        intro r' hr' k' hk'_lo hk'_hi
        by_cases hk'eq : k' = iter.start.val
        · subst hk'eq
          rw [out'_post3 _ (by
            intro r'' hr'' k'' hk''_lo hk''_hi
            rw [hstart'] at hk''_lo
            have hk''8 : k'' < 8 := hNB ▸ (show k'' < frodokem.NBAR.val by rw [← h_iter1_end]; exact hk''_hi)
            have hks : iter.start.val < 8 := hNB ▸ h_k_lt
            rw [hNB]; omega)]
          have hr'4 : r' < 4 := by omega
          interval_cases r'
          · rw [s1_post2]; exact hmac 0 r0 a0 h_r0_rel a0_post1
          · rw [s1_post3]; exact hmac 1 r1 a1 h_r1_rel a0_post2
          · rw [s1_post4]; exact hmac 2 r2 a2 h_r2_rel a0_post3
          · rw [s1_post5]; exact hmac 3 r3 a3 h_r3_rel a0_post4
        · have hk'1_lo : iter1.start.val ≤ k' := by rw [hstart']; omega
          have hk'1_hi : k' < iter1.«end».val := by rw [hend']; exact hk'_hi
          rw [out'_post2 r' hr' k' hk'1_lo hk'1_hi]
          apply macSum_congr_init
          apply s1_post6
          intro r'' hr''
          have hknb : k' < 8 := hNB ▸ (show k' < frodokem.NBAR.val by rw [← h_iter_end]; exact hk'_hi)
          have hks : iter.start.val < 8 := hNB ▸ h_k_lt
          rw [hNB]; omega
      · -- frame
        intro p hp_out
        rw [out'_post3 p (fun r'' hr'' k'' hk''_lo hk''_hi =>
              hp_out r'' hr'' k'' (by rw [hstart'] at hk''_lo; omega) (by rw [← hend']; exact hk''_hi))]
        apply s1_post6
        intro r'' hr''
        exact hp_out r'' (by omega) iter.start.val (le_refl _) hlt
  · have hge : iter.«end».val ≤ iter.start.val := by omega
    let* ⟨ o, iter1, hnone, hiter_eq ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨trivial, ?_, ?_⟩
    · intro r' hr' k' hk'_lo hk'_hi; exfalso; omega
    · intro p _; trivial

/-! ## Outer loop (recursive over StepBy iterator) -/

/-- `(List.slice a b l)[j]! = l[a+j]!` when the window and index are in range. -/
private theorem slice_get! (l : List Std.U16) (a b j : ℕ)
    (h1 : a + j < b) (h2 : a + j < l.length) :
    (List.slice a b l)[j]! = l[a + j]! := by
  unfold List.slice; simp_lists
@[step]
theorem frodo_mul_add_as_plus_e_loop0.spec
    {k_spec : Spec.AES.Key Spec.AES.Params.aes128}
    (sl : SecurityLevel)
    (i : Std.Usize)
    (iter : core.iter.adapters.step_by.StepBy
              (core.ops.range.Range Std.Usize))
    (out s : Slice Std.U16)
    (cipher : aes.AesExpandedKey 16#usize)
    (a_row : alloc.vec.Vec Std.U16)
    (h_n_mod : i.val %
      frodokem.frodo_mul_add_as_plus_e.STRIPE.val = 0)
    (h_rows_mod : i.val %
      frodokem.frodo_mul_add_as_plus_e.ROWS.val = 0)
    (h_a_row_len : a_row.val.length =
      frodokem.frodo_mul_add_as_plus_e.ROWS.val * i.val)
    (h_s_len : s.length = frodokem.NBAR.val * i.val)
    (h_out_len : out.length = i.val * frodokem.NBAR.val)
    (h_iter_end : iter.iter.«end».val = i.val)
    (h_iter_start : iter.iter.start.val ≤ iter.iter.«end».val)
    (h_iter_step : iter.step_by.val =
      frodokem.frodo_mul_add_as_plus_e.ROWS.val)
    (h_iter_start_mod : iter.iter.start.val %
      frodokem.frodo_mul_add_as_plus_e.ROWS.val = 0)
    (h_i_le : i.val ≤ Std.U16.max)
    (h_overflow : i.val * frodokem.NBAR.val ≤ Std.Usize.max)
    (h_aes : validAesExpandedKey cipher k_spec) :
    frodokem.frodo_mul_add_as_plus_e_loop0 i iter out s cipher a_row
    ⦃ out' =>
        out'.length = out.length ∧
        (∀ R k : ℕ, iter.iter.start.val ≤ R → R < iter.iter.«end».val →
          k < frodokem.NBAR.val →
          ∃ (h_lt : R * frodokem.NBAR.val + k < out.length)
            (h_lt' : R * frodokem.NBAR.val + k < out'.length),
            u16ToZq sl (out'.val[R * frodokem.NBAR.val + k]'h_lt') =
              u16ToZq sl (out.val[R * frodokem.NBAR.val + k]'h_lt) +
                dotZqAesPartial sl k_spec s.val i.val k R i.val) ∧
        (∀ p : ℕ, ∀ (h_p : p < out.length),
          (∀ R, iter.iter.start.val ≤ R → R < iter.iter.«end».val →
            ∀ k, k < frodokem.NBAR.val →
              p ≠ R * frodokem.NBAR.val + k) →
          ∃ (h_p' : p < out'.length),
            out'.val[p]'h_p' = out.val[p]'h_p) ⦄ := by
  rw [frodokem.frodo_mul_add_as_plus_e_loop0.eq_def]
  have hNB : frodokem.NBAR.val = 8 := NBAR_val
  have hROWS : frodokem.frodo_mul_add_as_plus_e.ROWS.val = 4 := frodo_mul_add_as_plus_e_ROWS_val
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · have h_step_pos : iter.step_by.val > 0 := by rw [h_iter_step, hROWS]; omega
    have h_no_overflow : iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      have h1 : iter.iter.start.val < i.val := by rw [← h_iter_end]; exact hlt
      have h2 : i.val ≤ Std.U16.max := h_i_le
      rw [h_iter_step, hROWS]
      scalar_tac
    let* ⟨ o, iter1, ho, hiter1_start, hiter1_end, hiter1_step ⟩ ←
      core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [ho]; simp only []
    let* ⟨ a_row1, a_row1_post1, a_row1_post2, a_row1_post3 ⟩ ← frodo_mul_add_as_plus_e_loop0_loop0.spec
    let* ⟨ i2, i2_post ⟩ ← Usize.mul_spec
    let* ⟨ i3, i3_post ⟩ ← Usize.mul_spec
    let* ⟨ r0, r0_post1, r0_post2 ⟩ ← alloc.vec.Vec.index_Range_spec
    let* ⟨ i4, i4_post ⟩ ← Usize.mul_spec
    let* ⟨ i5, i5_post ⟩ ← Usize.mul_spec
    let* ⟨ r1, r1_post1, r1_post2 ⟩ ← alloc.vec.Vec.index_Range_spec
    let* ⟨ i6, i6_post ⟩ ← Usize.mul_spec
    let* ⟨ i7, i7_post ⟩ ← Usize.mul_spec
    let* ⟨ r2, r2_post1, r2_post2 ⟩ ← alloc.vec.Vec.index_Range_spec
    let* ⟨ i8, i8_post ⟩ ← Usize.mul_spec
    let* ⟨ i9, i9_post ⟩ ← Usize.mul_spec
    let* ⟨ r3, r3_post1, r3_post2 ⟩ ← alloc.vec.Vec.index_Range_spec
    let* ⟨ out1, out1_post1, out1_post2, out1_post3 ⟩ ←
      frodo_mul_add_as_plus_e_loop0_loop1.spec (a_row := a_row1)
    · rw [r0_post2, i3_post, i2_post]; omega
    · rw [r1_post2, i5_post, i4_post]; omega
    · rw [r2_post2, i7_post, i6_post]; omega
    · rw [r3_post2, i9_post, i8_post]; omega
    · intro j hj
      have hb : i2.val + j < a_row1.val.length := by
        rw [a_row1_post1, h_a_row_len, i2_post, hROWS]; omega
      rw [r0_post1, slice_get! _ i2.val i3.val j (by rw [i3_post, i2_post]; omega) hb, i2_post]
    · intro j hj
      have hb : i4.val + j < a_row1.val.length := by
        rw [a_row1_post1, h_a_row_len, i4_post, hROWS]; omega
      rw [r1_post1, slice_get! _ i4.val i5.val j (by rw [i5_post, i4_post]; omega) hb, i4_post]
    · intro j hj
      have hb : i6.val + j < a_row1.val.length := by
        rw [a_row1_post1, h_a_row_len, i6_post, hROWS]; omega
      rw [r2_post1, slice_get! _ i6.val i7.val j (by rw [i7_post, i6_post]; omega) hb, i6_post]
    · intro j hj
      have hb : i8.val + j < a_row1.val.length := by
        rw [a_row1_post1, h_a_row_len, i8_post, hROWS]; omega
      rw [r3_post1, slice_get! _ i8.val i9.val j (by rw [i9_post, i8_post]; omega) hb, i8_post]
    let* ⟨ out', out'_post1, out'_post2, out'_post3 ⟩ ←
      frodo_mul_add_as_plus_e_loop0.spec (sl := sl)
    · -- combine: current tile (via macSum→dotZqAesPartial bridge) + recursion (IH)
      have h1s : iter1.iter.start.val =
          iter.iter.start.val + frodokem.frodo_mul_add_as_plus_e.ROWS.val := by
        rw [hiter1_start, h_iter_step]
      have h1e : iter1.iter.«end».val = i.val := by rw [hiter1_end, h_iter_end]
      have hlen : out'.length = out.length := by rw [out'_post1, out1_post1]
      have hbnd : ∀ R k : ℕ, R < i.val → k < frodokem.NBAR.val →
          R * frodokem.NBAR.val + k < out.length := by
        intro R k hR hk
        rw [h_out_len]
        calc R * frodokem.NBAR.val + k < R * frodokem.NBAR.val + frodokem.NBAR.val := by omega
          _ = (R + 1) * frodokem.NBAR.val := by ring
          _ ≤ i.val * frodokem.NBAR.val := Nat.mul_le_mul_right _ (by omega)
      refine ⟨hlen, ?_, ?_⟩
      · intro R k hR_lo hR_hi k_hi
        rw [h_iter_end] at hR_hi
        have h_lt : R * frodokem.NBAR.val + k < out.length := hbnd R k hR_hi k_hi
        have h_lt' : R * frodokem.NBAR.val + k < out'.length := by rw [hlen]; exact h_lt
        refine ⟨h_lt, h_lt', ?_⟩
        rw [← getElem!_pos out'.val _ h_lt', ← getElem!_pos out.val _ h_lt]
        by_cases hRtile : R < iter.iter.start.val + frodokem.frodo_mul_add_as_plus_e.ROWS.val
        · -- current tile: R = iter.iter.start + r'
          have hr'lt : R - iter.iter.start.val < frodokem.frodo_mul_add_as_plus_e.ROWS.val := by omega
          have hReq : iter.iter.start.val + (R - iter.iter.start.val) = R := by omega
          have hb1 : R * frodokem.NBAR.val + k < out1.length :=
            Nat.lt_of_lt_of_eq h_lt out1_post1.symm
          obtain ⟨h_p', heq⟩ := out'_post3 (R * frodokem.NBAR.val + k) hb1
            (by intro R'' hR''_lo hR''_hi k'' hk''_hi
                rw [h1s] at hR''_lo
                have : k < 8 := by rw [← hNB]; exact k_hi
                have : k'' < 8 := by rw [← hNB]; exact hk''_hi
                rw [hNB]; omega)
          rw [← getElem!_pos out'.val _ h_p', ← getElem!_pos out1.val _ hb1] at heq
          rw [heq]
          rw [show R * frodokem.NBAR.val + k
                 = (iter.iter.start.val + (R - iter.iter.start.val)) * frodokem.NBAR.val + k from by rw [hReq]]
          have ha_row : ∀ j, j < i.val →
              a_row1.val[(R - iter.iter.start.val) * i.val + j]! =
              aesRowU16 k_spec (iter.iter.start.val + (R - iter.iter.start.val)) j := by
            intro j hj
            have hb : (R - iter.iter.start.val) * i.val + j < a_row1.val.length := by
              rw [a_row1_post1, h_a_row_len, hROWS]
              calc (R - iter.iter.start.val) * i.val + j
                  < (R - iter.iter.start.val) * i.val + i.val := by omega
                _ = ((R - iter.iter.start.val) + 1) * i.val := by ring
                _ ≤ 4 * i.val := Nat.mul_le_mul_right _ (by omega)
            rw [getElem!_pos a_row1.val _ hb]
            exact a_row1_post2 (R - iter.iter.start.val) (Nat.zero_le _) hr'lt j hj
          rw [out1_post2 (R - iter.iter.start.val) hr'lt k (Nat.zero_le k) k_hi,
              u16ToZq_macSum_eq_dotZqAesPartial sl k_spec out.val a_row1.val s.val i.val
                frodokem.NBAR.val iter.iter.start.val k (R - iter.iter.start.val) i.val ha_row]
          rw [hReq]
        · -- recursion tile: R ∈ [iter1.start, i)
          have hR1_lo : iter1.iter.start.val ≤ R := by rw [h1s]; omega
          have hR1_hi : R < iter1.iter.«end».val := by rw [h1e]; exact hR_hi
          obtain ⟨h_lt1, h_lt1', heq⟩ := out'_post2 R k hR1_lo hR1_hi k_hi
          rw [← getElem!_pos out'.val _ h_lt1', ← getElem!_pos out1.val _ h_lt1] at heq
          have ho1 : out1.val[R * frodokem.NBAR.val + k]! = out.val[R * frodokem.NBAR.val + k]! := by
            apply out1_post3
            intro r' hr' k'' hk''_lo hk''_hi
            have : k'' < 8 := by rw [← hNB]; exact hk''_hi
            have : k < 8 := by rw [← hNB]; exact k_hi
            rw [hNB]; omega
          rw [ho1] at heq
          exact heq
      · -- frame
        intro p h_p hp_out
        have hb1 : p < out1.length := Nat.lt_of_lt_of_eq h_p out1_post1.symm
        obtain ⟨h_p', heq⟩ := out'_post3 p hb1
          (by intro R hR_lo hR_hi k hk_hi
              exact hp_out R (by rw [h1s] at hR_lo; omega)
                (by rw [h_iter_end, ← h1e]; exact hR_hi) k hk_hi)
        refine ⟨Nat.lt_of_lt_of_eq h_p hlen.symm, ?_⟩
        rw [← getElem!_pos out'.val _ h_p', ← getElem!_pos out1.val _ hb1] at heq
        rw [← getElem!_pos out'.val _ (Nat.lt_of_lt_of_eq h_p hlen.symm),
            ← getElem!_pos out.val _ h_p]
        rw [heq]
        apply out1_post3
        intro r' hr' k'' hk''_lo hk''_hi
        have hs4 : iter.iter.start.val % 4 = 0 := by rw [← hROWS]; exact h_iter_start_mod
        have hi4 : i.val % 4 = 0 := by rw [← hROWS]; exact h_rows_mod
        have hr4 : r' < 4 := by rw [← hROWS]; exact hr'
        have hsi : iter.iter.start.val < i.val := by rw [← h_iter_end]; exact hlt
        exact hp_out (iter.iter.start.val + r') (by omega) (by rw [h_iter_end]; omega) k'' hk''_hi
  · have hge : iter.iter.«end».val ≤ iter.iter.start.val := by omega
    have h_step_pos : iter.step_by.val > 0 := by rw [h_iter_step, hROWS]; omega
    let* ⟨ o, iter1, ho, hiter_eq ⟩ ← core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [ho]; simp only [WP.spec_ok]
    refine ⟨trivial, ?_, ?_⟩
    · intro R k hR_lo hR_hi k_hi; exfalso; omega
    · intro p h_p _; exact ⟨h_p, trivial⟩
  termination_by iter.iter.«end».val - iter.iter.start.val
  decreasing_by agrind

/-! ## Leaf wrapper — full FC

Postcondition: `toMatrixQ sl out_final = (GenAES sl seedA) * sᵀ +
out_initial`, where `s : NBAR × N` row-major (= `ST = Sᵀ` in memory,
see file header) so `sᵀ : N × NBAR` is the mathematical `S`, and the
result `: N × NBAR`.

Proof structure:
1. `unfold frodo_mul_add_as_plus_e`; discharge length asserts and
   `i % ROWS = 0` (assumption: `N % ROWS = 0` — true for all three
   security levels: 640/976/1344 mod 4 = 0).
2. `step` into `try_from` (16-byte slice-to-array) and
   `aes.aes128.new` (one AES key expansion).  The latter gives
   `cipher = aes128.expand(seedA)`.
3. `step` into `_loop0` with `iter = StepBy(Range 0 N, ROWS)`.  Per
   its `@[step]` spec, the result is `toMatrixQ sl out' = (GenAES
   sl seedA) * sᵀ + out_initial` — exactly the FC.

-/


end Properties.FrodoKEM
