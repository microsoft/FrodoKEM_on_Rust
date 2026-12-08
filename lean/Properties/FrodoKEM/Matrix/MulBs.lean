/-
  Matrix/MulBs.lean — `frodo_mul_bs` (matrix multiply B·S, no error addition).

  Rust source: `src/frodokem/mod.rs::frodo_mul_bs` (L363).
  Spec: `MatrixQ.mul` from `Spec.FrodoKEM` (Spec.lean L271).

  ## Algorithm

  `out = B · S` where:
  * `B : NBAR × N` (read as `nbar × n p`);
  * `S : NBAR × N` (transposed read: `s[j*N + k]` is `S[j][k]`);
  * `out : NBAR × NBAR`.

  Triple-nested loop: for each `(i, j)` in `[0, NBAR)²`, compute
  `acc = Σ_k B[i*N+k] * S[j*N+k]` using wrapping `i32` arithmetic
  (note the `as i32 / as i16` casts — `s[j*N+k]` is interpreted as
  signed!), then mask to `QMASK` to get the `u16` output.

  The signed reinterpretation is critical: the secret matrix `S` has
  entries sampled from a signed distribution (centred around 0); the
  Rust code computes the inner product in `i32` to avoid overflow,
  then casts back to `u16` and masks.  At the spec level both `B`
  and `S` live in `ZMod (q sl)` (where `q = 2^D sl`), so the signed
  interpretation modulo `q` agrees with the unsigned wrapping
  arithmetic.

  ## FC

  `toMatrixQ sl out_final = (toMatrixQ sl B) * (toMatrixQ sl S).transpose`.

  The transpose comes from the indexing convention: `s[j*N+k]` is
  `S[j][k]` not `S[k][j]`.

  Bridge: `i32_wrapping_mul_eq_zmod_mul` (TBD).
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

/-! ## Inner accumulator loop

The innermost loop walks `k ∈ [iter.start, iter.end)` accumulating
`acc +=ʷ I32.cast(b[i1*i+k]) * I32.cast(I16.cast(s[j*i+k]))` in `I32`
wrapping arithmetic.  At the spec level, projecting through
`u16ToZq sl ∘ IScalar.hcast .U16` gives the partial Zq dot product
`dotZqPartial sl B S i1 j iter.start.val` (where `B = sliceToMatrixU16 b`,
`S = sliceToMatrixU16 s`).

The signed reinterpretation of `s[j*i+k]` (via `I16` then `I32`) is
benign mod `2^16`: the bridge `u16ToZq_hcast_step` (in
`Basic/Conversions.lean`) shows the I32 wrapping arithmetic projects
exactly to U16 wrapping arithmetic under `IScalar.hcast .U16`, and
`u16ToZq` distributes over `core.num.U16.wrapping_{add,mul}`.

`spec_gen` carries the invariant `u16ToZq sl (hcast U16 acc) =
dotZqPartial sl B S i1 j iter.start.val`; the `@[step]` specialisation
fixes `iter.start = 0` and `acc = 0` to extract the full
`dotZqFull sl B S i1 j` at iterator exhaustion. -/

private theorem frodo_mul_bs_loop0_loop0_loop0.spec_gen
    (sl : SecurityLevel)
    (b s : Slice Std.U16)
    (h_b : b.length = nbar * n sl)
    (h_s : s.length = nbar * n sl)
    (i : Std.Usize) (h_i_eq : i.val = n sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = n sl)
    (i1 j : Std.Usize) (h_i1 : i1.val < nbar) (h_j : j.val < nbar)
    (acc : Std.I32)
    (h_acc : u16ToZq sl (IScalar.hcast .U16 acc) =
      dotZqPartial sl (sliceToMatrixU16 b h_b) (sliceToMatrixU16 s h_s)
        ⟨i1.val, h_i1⟩ ⟨j.val, h_j⟩ iter.start.val (by scalar_tac)) :
    frodokem.frodo_mul_bs_loop0_loop0_loop0 i iter b s i1 j acc
      ⦃ acc' =>
          u16ToZq sl (IScalar.hcast .U16 acc') =
            dotZqFull sl (sliceToMatrixU16 b h_b) (sliceToMatrixU16 s h_s)
              ⟨i1.val, h_i1⟩ ⟨j.val, h_j⟩ ⦄ := by
  unfold frodokem.frodo_mul_bs_loop0_loop0_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _k, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    -- numeric bounds we'll need across `step`s
    have hi_n : i.val = n sl := h_i_eq
    have h_i1_n_lt : i1.val * n sl + iter.start.val < b.length := by
      rw [h_b]
      calc i1.val * n sl + iter.start.val
          < i1.val * n sl + n sl := by scalar_tac
        _ = (i1.val + 1) * n sl := by ring
        _ ≤ nbar * n sl := Nat.mul_le_mul_right _ (by scalar_tac)
    have h_j_n_lt : j.val * n sl + iter.start.val < s.length := by
      rw [h_s]
      calc j.val * n sl + iter.start.val
          < j.val * n sl + n sl := by scalar_tac
        _ = (j.val + 1) * n sl := by ring
        _ ≤ nbar * n sl := Nat.mul_le_mul_right _ (by scalar_tac)
    step as ⟨ i2, hi2 ⟩       -- i1 * i
    step as ⟨ i3, hi3 ⟩       -- i2 + k
    step as ⟨ i4, hi4 ⟩       -- index b
    step as ⟨ b_ik, hbik ⟩    -- hcast I32
    step as ⟨ i5, hi5 ⟩       -- j * i
    step as ⟨ i6, hi6 ⟩       -- i5 + k
    step as ⟨ i7, hi7 ⟩       -- index s
    step as ⟨ i8, hi8 ⟩       -- hcast I16
    step as ⟨ s_jk, hsjk ⟩    -- cast I32
    step as ⟨ i9, hi9 ⟩       -- wrapping_mul
    step as ⟨ acc1, hacc1 ⟩   -- wrapping_add
    -- index identities
    have hi3_eq : i3.val = i1.val * n sl + iter.start.val := by
      simp [hi3, hi2, hi_n]
    have hi6_eq : i6.val = j.val * n sl + iter.start.val := by
      simp [hi6, hi5, hi_n]
    have hi4_eq : i4 = b.val[i1.val * n sl + iter.start.val]'(by
        have := h_b; agrind) := by
      rw [hi4]; congr 1
    have hi7_eq : i7 = s.val[j.val * n sl + iter.start.val]'(by
        have := h_s; agrind) := by
      rw [hi7]; congr 1
    -- accumulator step (uses u16ToZq_hcast_step)
    have h_acc1 : u16ToZq sl (IScalar.hcast .U16 acc1) =
        dotZqPartial sl (sliceToMatrixU16 b h_b) (sliceToMatrixU16 s h_s)
          ⟨i1.val, h_i1⟩ ⟨j.val, h_j⟩ (iter.start.val + 1) (by scalar_tac) := by
      rw [dotZqPartial_succ sl _ _ _ _ iter.start.val (by scalar_tac), ← h_acc]
      simp only [hacc1, hi9, hsjk, hi8, hbik, hi4_eq, hi7_eq]
      rw [u16ToZq_hcast_step, toMatrixQ_getElem, toMatrixQ_getElem,
          sliceToMatrixU16_getElem, sliceToMatrixU16_getElem]
    -- recurse
    have h_iter1_lo : iter1.start.val ≤ iter1.«end».val := by
      have h_end_eq : iter1.«end».val = iter.«end».val :=
        congr_arg UScalar.val hend'
      rw [h_end_eq]; scalar_tac
    have h_iter1_end : iter1.«end».val = n sl := by
      rw [show iter1.«end».val = iter.«end».val from congr_arg UScalar.val hend']
      exact h_iter_end
    have h_iter1_start : iter1.start.val = iter.start.val + 1 := by
      simp [hstart']
    have h_acc1' : u16ToZq sl (IScalar.hcast .U16 acc1) =
        dotZqPartial sl (sliceToMatrixU16 b h_b) (sliceToMatrixU16 s h_s)
          ⟨i1.val, h_i1⟩ ⟨j.val, h_j⟩ iter1.start.val
            (by rw [h_iter1_start]; scalar_tac) := by
      rw [h_acc1]; simp only [h_iter1_start]
    exact frodo_mul_bs_loop0_loop0_loop0.spec_gen sl b s h_b h_s i h_i_eq
      iter1 h_iter1_lo h_iter1_end i1 j h_i1 h_j acc1 h_acc1'
  · let* ⟨ _o, iter1, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    rw [h_acc]
    have h_start_eq_n : iter.start.val = n sl := by scalar_tac
    simp only [h_start_eq_n]
    exact dotZqPartial_full sl _ _ _ _
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_mul_bs_loop0_loop0_loop0`** — inner-most
accumulator loop, full FC.

Specialises `spec_gen` to entry iterator `[0, n sl)` and `acc = 0`. -/
@[step]
theorem frodo_mul_bs_loop0_loop0_loop0.spec
    (sl : SecurityLevel)
    (b s : Slice Std.U16)
    (h_b : b.length = nbar * n sl)
    (h_s : s.length = nbar * n sl)
    (i : Std.Usize) (h_i_eq : i.val = n sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_start : iter.start.val = 0)
    (h_iter_end : iter.«end».val = n sl)
    (i1 j : Std.Usize) (h_i1 : i1.val < nbar) (h_j : j.val < nbar) :
    frodokem.frodo_mul_bs_loop0_loop0_loop0 i iter b s i1 j 0#i32
      ⦃ acc' =>
          u16ToZq sl (IScalar.hcast .U16 acc') =
            dotZqFull sl (sliceToMatrixU16 b h_b) (sliceToMatrixU16 s h_s)
              ⟨i1.val, h_i1⟩ ⟨j.val, h_j⟩ ⦄ := by
  apply frodo_mul_bs_loop0_loop0_loop0.spec_gen sl b s h_b h_s i h_i_eq
    iter (by scalar_tac) h_iter_end i1 j h_i1 h_j 0#i32
  show u16ToZq sl (IScalar.hcast .U16 (0#i32 : Std.I32)) = _
  have h0 : IScalar.hcast .U16 (0#i32 : Std.I32) = 0#u16 := by
    simp only [IScalar.hcast]; decide
  rw [h0, u16ToZq_zero]
  simp only [h_iter_start]
  unfold dotZqPartial
  simp

/-! ## Middle loop (j-column accumulator + write-back) -/

/-- Per-cell predicate for the mul_bs middle loop:
the cell at flat index `i1*nbar + j` carries the full Zq dot product. -/
private abbrev mulBsCell (sl : SecurityLevel)
    (b s : Slice Std.U16) (h_b : b.length = nbar * n sl)
    (h_s : s.length = nbar * n sl)
    (i1 : ℕ) (h_i1 : i1 < nbar) (j : ℕ) (h_j : j < nbar)
    (x : Std.U16) : Prop :=
  u16ToZq sl x =
    dotZqFull sl (sliceToMatrixU16 b h_b) (sliceToMatrixU16 s h_s)
      ⟨i1, h_i1⟩ ⟨j, h_j⟩

/-- Generalized middle-loop spec: at iterator position `iter.start = v`,
columns `[0, v)` of row `i1` have been written with the full dot
product; columns `[v, nbar)` and all other rows are unchanged from `out0`. -/
private theorem frodo_mul_bs_loop0_loop0.spec_gen
    (p : Spec.FrodoKEM.Params)
    (out out0 b s : Slice Std.U16)
    (h_out : out.length = nbar * nbar) (h_out0 : out.length = out0.length)
    (h_b : b.length = nbar * n p.sl) (h_s : s.length = nbar * n p.sl)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = nbar)
    (i1 : Std.Usize) (h_i1 : i1.val < nbar)
    (h_done : ∀ j, ∀ hj : j < iter.start.val,
       mulBsCell p.sl b s h_b h_s i1.val h_i1 j (by scalar_tac)
         (out[i1.val * nbar + j]'(by
            have : j < nbar := by scalar_tac
            have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ h_i1 this
            agrind)))
    (h_rest : ∀ k, ∀ hk : k < out.length,
       (k < i1.val * nbar ∨ i1.val * nbar + iter.start.val ≤ k) →
         out[k]'hk = out0[k]'(by agrind)) :
    frodokem.frodo_mul_bs_loop0_loop0 i iter out b s i1
      ⦃ out' =>
          ∃ _h_len : out'.length = out0.length,
          (∀ j (hj : j < nbar),
             mulBsCell p.sl b s h_b h_s i1.val h_i1 j hj
               (out'[i1.val * nbar + j]'(by
                  have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ h_i1 hj
                  have : out'.length = out0.length := ‹_›
                  agrind))) ∧
          (∀ k, ∀ hk : k < out'.length,
             (k < i1.val * nbar ∨ i1.val * nbar + nbar ≤ k) →
               out'[k]'hk = out0[k]'(by agrind)) ⦄ := by
  unfold frodokem.frodo_mul_bs_loop0_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_j_lt_nbar : iter.start.val < nbar := by scalar_tac
    have h_idx_bound : i1.val * nbar + iter.start.val < nbar * nbar :=
      Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ h_i1 h_j_lt_nbar
    have h_idx_lt_out : i1.val * nbar + iter.start.val < out.length := by grind
    -- Inner loop: `hacc : u16ToZq (hcast acc) = dotZqFull`.
    step as ⟨ acc, hacc ⟩
    -- Deferred mod-q: index computed first, then the raw (unmasked) value is written.
    step as ⟨ i2, hi2 ⟩        -- i2 = i1 * NBAR
    step as ⟨ i3, hi3 ⟩        -- i3 = i2 + j  (flat index)
    step as ⟨ i4, hi4 ⟩        -- i4 = hcast acc  (value, no mask)
    step as ⟨ out1, hout1 ⟩    -- out1 = out.set i3 i4
    have h_nbar_val : (frodokem.NBAR : Std.Usize).val = nbar := by native_decide
    have hi3_eq : i3.val = i1.val * nbar + iter.start.val := by
      simp [hi3, hi2, h_nbar_val]
    have h_i4_dot : mulBsCell p.sl b s h_b h_s i1.val h_i1
        iter.start.val h_j_lt_nbar i4 := by
      show u16ToZq p.sl i4 = _
      rw [hi4]; exact hacc
    have h_iter1_lo : iter1.start.val ≤ iter1.«end».val := by
      have : iter1.«end».val = iter.«end».val := by rw [hend']
      grind
    have h_iter1_end : iter1.«end».val = nbar := by
      rw [show iter1.«end».val = iter.«end».val from by rw [hend']]
      exact h_iter_end
    have h_iter1_start : iter1.start.val = iter.start.val + 1 := by simp [hstart']
    have h_out1_len : out1.length = out.length := by
      simp [hout1, Std.Slice.set_val_eq]
    -- Substitute out1 := out.set i3 i4 throughout to avoid GetElem motive issues.
    have h_done' : ∀ j, ∀ hj : j < iter1.start.val,
        mulBsCell p.sl b s h_b h_s i1.val h_i1 j (by
            rw [h_iter1_start] at hj; scalar_tac)
          (out1[i1.val * nbar + j]'(by
            have hjn : j < nbar := by rw [h_iter1_start] at hj; scalar_tac
            have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ h_i1 hjn
            have := h_out1_len; grind)) := by
      intro j hj
      rw [h_iter1_start] at hj
      have hjn : j < nbar := by scalar_tac
      have h_bd_out : i1.val * nbar + j < out.length := by
        have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ h_i1 hjn; grind
      by_cases hji : j = iter.start.val
      · subst hji
        show u16ToZq p.sl _ = _
        have h_idx_eq : i1.val * nbar + iter.start.val = i3.val := hi3_eq.symm
        have h_val : out1[i1.val * nbar + iter.start.val]'(by
            have := h_out1_len; grind) = i4 := by
          have := hout1; have := h_idx_eq; have := h_out1_len
          grind [Std.Slice.set_val_eq]
        rw [h_val]
        exact h_i4_dot
      · have hj' : j < iter.start.val := by scalar_tac
        have h_ne : (i1.val * nbar + j : ℕ) ≠ i3.val := by
          intro h; rw [hi3_eq] at h
          have : j = iter.start.val := by scalar_tac
          exact hji this
        show u16ToZq p.sl _ = _
        have h_val : out1[i1.val * nbar + j]'(by have := h_out1_len; grind) =
            out[i1.val * nbar + j]'h_bd_out := by
          have := hout1; have := h_ne; have := h_out1_len
          grind [Std.Slice.set_val_eq]
        rw [h_val]
        exact h_done j hj'
    have h_rest' : ∀ k, ∀ hk : k < out1.length,
        (k < i1.val * nbar ∨ i1.val * nbar + iter1.start.val ≤ k) →
          out1[k]'hk = out0[k]'(by have := h_out1_len; grind) := by
      intro k hk hcase
      have hk_out : k < out.length := by have := h_out1_len; grind
      by_cases h_eq : k = i3.val
      · exfalso
        rw [hi3_eq] at h_eq
        rcases hcase with hlt' | hge
        · scalar_tac
        · rw [h_iter1_start] at hge; scalar_tac
      · have h_val : out1[k]'hk = out[k]'hk_out := by
          have := hout1; have := h_eq; have := h_out1_len
          grind [Std.Slice.set_val_eq]
        rw [h_val]
        apply h_rest k hk_out
        rcases hcase with hlt' | hge
        · left; exact hlt'
        · right; rw [h_iter1_start] at hge; scalar_tac
    exact frodo_mul_bs_loop0_loop0.spec_gen p out1 out0 b s
      (by have := h_out1_len; grind) (by have := h_out1_len; grind)
      h_b h_s i h_i_eq iter1 h_iter1_lo h_iter1_end i1 h_i1
      h_done' h_rest'
  · let* ⟨ _o, _iter1, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    have h_start_eq_nbar : iter.start.val = nbar := by scalar_tac
    refine ⟨h_out0, ?_, ?_⟩
    · intro j hj
      have := h_done j (by rw [h_start_eq_nbar]; exact hj)
      exact this
    · intro k hk hcase
      apply h_rest k hk
      rcases hcase with hlt' | hge
      · left; exact hlt'
      · right; rw [h_start_eq_nbar]; exact hge
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_mul_bs_loop0_loop0`** — full FC for the middle (j) loop.

Specialises `spec_gen` to entry iterator `[0, nbar)` and `out0 = out`. -/
@[step]
theorem frodo_mul_bs_loop0_loop0.spec
    (p : Spec.FrodoKEM.Params)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_start : iter.start.val = 0)
    (h_iter_end : iter.«end».val = nbar)
    (out b s : Slice Std.U16)
    (h_out : out.length = nbar * nbar)
    (h_b : b.length = nbar * n p.sl)
    (h_s : s.length = nbar * n p.sl)
    (i1 : Std.Usize) (h_i1 : i1.val < nbar) :
    frodokem.frodo_mul_bs_loop0_loop0 i iter out b s i1
      ⦃ out' =>
          ∃ _h_len : out'.length = out.length,
          (∀ j (hj : j < nbar),
             mulBsCell p.sl b s h_b h_s i1.val h_i1 j hj
               (out'[i1.val * nbar + j]'(by
                  have := Spec.FrodoKEM.Bounds.idx_mul_add_lt _ _ _ _ h_i1 hj
                  have : out'.length = out.length := ‹_›
                  agrind))) ∧
          (∀ k, ∀ hk : k < out'.length,
             (k < i1.val * nbar ∨ i1.val * nbar + nbar ≤ k) →
               out'[k]'hk = out[k]'(by agrind)) ⦄ := by
  apply frodo_mul_bs_loop0_loop0.spec_gen p out out b s
    h_out rfl h_b h_s i h_i_eq iter (by scalar_tac) h_iter_end i1 h_i1
  · intro j hj; rw [h_iter_start] at hj; exact (Nat.not_lt_zero _ hj).elim
  · intro k hk _hcase; rfl


/-! ## Outer loop (loop 0): iterate over rows i1

For each row `i1 ∈ iter`, the middle loop fills column `[0, nbar)` of
row `i1`. We use a **flat-index invariant** (à la Son): cells before
`iter.start.val * nbar` carry `mulBsCell` at `(k / nbar, k % nbar)`. -/

private lemma nbar_pos : 0 < nbar := by native_decide

private lemma div_lt_nbar {k : ℕ} (h : k < nbar * nbar) : k / nbar < nbar := by
  rw [Nat.div_lt_iff_lt_mul nbar_pos]; rwa [Nat.mul_comm]

private lemma mod_lt_nbar (k : ℕ) : k % nbar < nbar := Nat.mod_lt _ nbar_pos

private lemma row_col_decomp (k : ℕ) : (k / nbar) * nbar + k % nbar = k := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod k nbar

/-- Generalized outer-loop spec: at iterator position `iter.start = r`,
flat cells `[0, r*nbar)` carry the full `mulBsCell` value, while cells
`[r*nbar, nbar*nbar)` remain at their initial `out0` value. -/
private theorem frodo_mul_bs_loop0.spec_gen
    (p : Spec.FrodoKEM.Params)
    (out out0 b s : Slice Std.U16)
    (h_out : out.length = nbar * nbar) (h_out0 : out.length = out0.length)
    (h_b : b.length = nbar * n p.sl) (h_s : s.length = nbar * n p.sl)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = nbar)
    (h_done : ∀ k (hk : k < iter.start.val * nbar),
       mulBsCell p.sl b s h_b h_s (k / nbar)
         (div_lt_nbar (by
            have : iter.start.val ≤ nbar := h_iter_lo.trans (Nat.le_of_eq h_iter_end)
            have : iter.start.val * nbar ≤ nbar * nbar := Nat.mul_le_mul_right nbar this
            grind))
         (k % nbar) (mod_lt_nbar k)
         (out[k]'(by
            have : iter.start.val ≤ nbar := h_iter_lo.trans (Nat.le_of_eq h_iter_end)
            have : iter.start.val * nbar ≤ nbar * nbar := Nat.mul_le_mul_right nbar this
            grind)))
    (h_rest : ∀ k (hk : k < out.length),
       iter.start.val * nbar ≤ k → out[k]'hk = out0[k]'(by agrind)) :
    frodokem.frodo_mul_bs_loop0 i iter out b s
      ⦃ out' =>
          ∃ _h_len : out'.length = out0.length,
          ∀ k (hk : k < nbar * nbar),
            mulBsCell p.sl b s h_b h_s (k / nbar) (div_lt_nbar hk)
              (k % nbar) (mod_lt_nbar k)
              (out'[k]'(by
                have : out'.length = out0.length := ‹_›
                grind)) ⦄ := by
  unfold frodokem.frodo_mul_bs_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_i1_lt : iter.start.val < nbar := by scalar_tac
    have h_le_nn : iter.start.val * nbar ≤ nbar * nbar :=
      Nat.mul_le_mul_right nbar (h_iter_lo.trans (Nat.le_of_eq h_iter_end))
    -- Middle loop call: process row iter.start
    step with frodo_mul_bs_loop0_loop0.spec (p := p)
      as ⟨ out1, h_out1_len, h_out1_done, h_out1_rest ⟩
    have h_iter1_lo : iter1.start.val ≤ iter1.«end».val := by
      have : iter1.«end».val = iter.«end».val := by rw [hend']
      grind
    have h_iter1_end : iter1.«end».val = nbar := by
      rw [show iter1.«end».val = iter.«end».val from by rw [hend']]
      exact h_iter_end
    have h_iter1_start : iter1.start.val = iter.start.val + 1 := by simp [hstart']
    have h_le_nn' : iter1.start.val * nbar ≤ nbar * nbar :=
      Nat.mul_le_mul_right nbar (h_iter1_lo.trans (Nat.le_of_eq h_iter1_end))
    -- h_done' for recursive call: cells [0, iter1.start*nbar) done
    have h_done' : ∀ k (hk : k < iter1.start.val * nbar),
        mulBsCell p.sl b s h_b h_s (k / nbar)
          (div_lt_nbar (by grind))
          (k % nbar) (mod_lt_nbar k)
          (out1[k]'(by grind)) := by
      intro k hk
      have h_k_total : k < nbar * nbar := by grind
      have h_k_out : k < out.length := by grind
      have h_k_out1 : k < out1.length := by grind
      have h_row : k / nbar < nbar := div_lt_nbar h_k_total
      have h_col : k % nbar < nbar := mod_lt_nbar k
      have h_decomp : (k / nbar) * nbar + k % nbar = k := row_col_decomp k
      have h_k_step_bound : k < iter.start.val * nbar + nbar := by
        rw [h_iter1_start] at hk; grind
      by_cases h_lt : k < iter.start.val * nbar
      · -- Old row: middle preserved this cell (k / nbar < iter.start.val)
        have h_row_lt : k / nbar < iter.start.val := by
          rw [Nat.div_lt_iff_lt_mul nbar_pos]; exact h_lt
        have h_eq_out : out1[k]'h_k_out1 = out[k]'h_k_out := by
          apply h_out1_rest k h_k_out1
          left
          have h_mul := Nat.mul_le_mul_right nbar h_row_lt
          have h_mod := mod_lt_nbar k
          have h_dec := h_decomp
          grind
        rw [h_eq_out]
        exact h_done k h_lt
      · -- New row: k = iter.start * nbar + j with j = k % nbar < nbar
        push Not at h_lt
        have h_row_eq : k / nbar = iter.start.val := by
          have h1 : iter.start.val ≤ k / nbar := by
            rw [Nat.le_div_iff_mul_le nbar_pos]; exact h_lt
          have h2 : k / nbar < iter.start.val + 1 := by
            rw [Nat.div_lt_iff_lt_mul nbar_pos, Nat.add_mul, Nat.one_mul]
            exact h_k_step_bound
          grind
        have h_idx : iter.start.val * nbar + k % nbar = k := by
          conv_rhs => rw [← row_col_decomp k]
          rw [h_row_eq]
        have h_mid := h_out1_done (k % nbar) h_col
        -- h_mid : mulBsCell p.sl b s h_b h_s iter.start.val h_i1_lt (k % nbar) h_col
        --           (out1[iter.start.val * nbar + (k % nbar)])
        -- Goal  : mulBsCell p.sl b s h_b h_s (k / nbar)        ...             (out1[k])
        -- Bridge value via h_idx; bridge Fin via h_row_eq.
        have h_val_eq : out1[iter.start.val * nbar + (k % nbar)]'(by rw [h_idx]; exact h_k_out1)
                      = out1[k]'h_k_out1 := by
          simp only [h_idx]
        rw [h_val_eq] at h_mid
        unfold mulBsCell at h_mid ⊢
        have h_fin : (⟨iter.start.val, h_i1_lt⟩ : Fin nbar)
                   = ⟨k / nbar, div_lt_nbar h_k_total⟩ :=
          Fin.eq_of_val_eq h_row_eq.symm
        rw [h_fin] at h_mid
        exact h_mid
    -- h_rest' for recursive call: cells [iter1.start*nbar, length) unchanged from out0
    have h_rest' : ∀ k (hk : k < out1.length),
        iter1.start.val * nbar ≤ k → out1[k]'hk = out0[k]'(by grind) := by
      intro k hk h_ge
      have h_k_out : k < out.length := by grind
      have h_eq_out : out1[k]'hk = out[k]'h_k_out := by
        apply h_out1_rest k hk
        right
        -- iter1.start * nbar = (iter.start+1) * nbar = iter.start*nbar + nbar
        rw [h_iter1_start, Nat.add_mul, Nat.one_mul] at h_ge
        grind
      rw [h_eq_out]
      apply h_rest k h_k_out
      have : iter.start.val * nbar ≤ iter1.start.val * nbar := by
        have : iter.start.val ≤ iter1.start.val := by grind
        exact Nat.mul_le_mul_right nbar this
      grind
    -- Recursive call
    have h_recurse := frodo_mul_bs_loop0.spec_gen p
      out1 out0 b s (by grind) (by grind) h_b h_s i h_i_eq iter1
      h_iter1_lo h_iter1_end h_done' h_rest'
    exact h_recurse
  · let* ⟨ _o, _iter1, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    have h_start_eq_end : iter.start.val = iter.«end».val := by scalar_tac
    have h_start_eq : iter.start.val * nbar = nbar * nbar := by
      rw [h_start_eq_end, h_iter_end]
    refine ⟨h_out0, ?_⟩
    intro k hk
    have h_k_total : k < iter.start.val * nbar := by grind
    have h_done_k := h_done k h_k_total
    exact h_done_k
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_mul_bs_loop0`** — full FC for the outer (row) loop.

Specialises `spec_gen` to entry iterator `[0, nbar)` and `out0 = out`. -/
@[step]
theorem frodo_mul_bs_loop0.spec
    (p : Spec.FrodoKEM.Params)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_start : iter.start.val = 0)
    (h_iter_end : iter.«end».val = nbar)
    (out b s : Slice Std.U16)
    (h_out : out.length = nbar * nbar)
    (h_b : b.length = nbar * n p.sl)
    (h_s : s.length = nbar * n p.sl) :
    frodokem.frodo_mul_bs_loop0 i iter out b s
      ⦃ out' =>
          ∃ _h_len : out'.length = out.length,
          ∀ k (hk : k < nbar * nbar),
            mulBsCell p.sl b s h_b h_s (k / nbar) (div_lt_nbar hk)
              (k % nbar) (mod_lt_nbar k)
              (out'[k]'(by
                have : out'.length = out.length := ‹_›
                grind)) ⦄ := by
  apply frodo_mul_bs_loop0.spec_gen p out out b s
    h_out rfl h_b h_s i h_i_eq iter (by scalar_tac) h_iter_end
  · intro k hk; rw [h_iter_start, Nat.zero_mul] at hk
    exact (Nat.not_lt_zero _ hk).elim
  · intro k hk _hge; rfl

/-! ## Leaf wrapper: `frodo_mul_bs`

Asserts input length constraints then dispatches to outer loop. The
post is the flat per-cell `mulBsCell` for every cell. -/

@[step]
theorem frodo_mul_bs.spec
    (p : Spec.FrodoKEM.Params)
    (out b s : Slice Std.U16)
    (h_out : out.length = nbar * nbar)
    (h_b : b.length = nbar * n p.sl)
    (h_s : s.length = nbar * n p.sl) :
    frodokem.frodo_mul_bs p.Inst out b s
      ⦃ out' =>
          ∃ _h_len : out'.length = nbar * nbar,
          ∀ k (hk : k < nbar * nbar),
            mulBsCell p.sl b s h_b h_s (k / nbar) (div_lt_nbar hk)
              (k % nbar) (mod_lt_nbar k)
              (out'[k]'(by have : out'.length = nbar * nbar := ‹_›; grind)) ⦄ := by
  have hn := n_le_1344 p
  unfold frodokem.frodo_mul_bs
  step as ⟨ _, _ ⟩
  step as ⟨ right_val0, h_right_val0 ⟩
  step
  · apply Std.UScalar.eq_of_val_eq
    simp_all [Std.Usize.wrapping_mul_val_eq, nbar_eq_8,
              Std.UScalar.size_UScalarTyUsize]
    rw [Nat.mod_eq_of_lt (by scalar_tac +nonLin)]
  step with Inst_N.spec_p (p := p) as ⟨ i, hi_eq ⟩
  step as ⟨ _, _ ⟩
  step as ⟨ right_val1, h_right_val1 ⟩
  step
  · apply Std.UScalar.eq_of_val_eq
    simp_all [Std.Usize.wrapping_mul_val_eq, nbar_eq_8,
              Std.UScalar.size_UScalarTyUsize]
    rw [Nat.mod_eq_of_lt (by scalar_tac +nonLin)]
  step as ⟨ _, _ ⟩
  step as ⟨ right_val2, h_right_val2 ⟩
  step
  apply Std.WP.spec_mono (frodo_mul_bs_loop0.spec p i hi_eq
    { start := 0#usize, «end» := frodokem.NBAR } rfl
    (by simp [NBAR_val, nbar_eq_8]) out b s h_out h_b h_s)
  rintro out' ⟨h_len, h_all⟩
  exact ⟨by rw [h_len, h_out], h_all⟩

end Properties.FrodoKEM
