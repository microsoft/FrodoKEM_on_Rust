/-
  Matrix/MulAddSbPlusE.lean — `frodo_mul_add_sb_plus_e` (V += S·B, then mask).

  Rust source: `src/frodokem/mod.rs::frodo_mul_add_sb_plus_e`.

  ## Algorithm

  In-place: `out[k][i] = (S[k] · B[*][i] + out_initial[k][i]) & QMASK`,
  for `k ∈ [0, NBAR)` and `i ∈ [0, NBAR)`.  Inner product over
  `j ∈ [0, N)` of `s[k*N + j] * b[j*NBAR + i]` (unsigned wrapping
  U16 arithmetic, accumulated directly into `out[k*NBAR + i]`,
  then AND-mask to reduce mod `q`).

  Indexing convention: `S` is row-major `NBAR × N`; `B` is row-major
  `N × NBAR`.

  ## FC

  `toMatrixQ sl out_final = S * B + out_initial`, where
  `S : NBAR × N` and `B : N × NBAR`.

  ## Three-layer proof structure

  * **Inner** (`loop0_loop0_loop0`, over `j ∈ [0, n sl)`) — accumulates
    `s[k*N+j] *ʷ b[j*NBAR+i1]` into `out[idx]` (idx = `k*NBAR + i1`).
    Spec carries a ghost `z₀ : ZMod q` (the cell value before the
    accumulator started); post says `u16ToZq sl out'[idx] =
    z₀ + dotZqSBPartial ... iter.end.val` and other cells unchanged.
  * **Middle** (`loop0_loop0`, over `i1 ∈ [0, NBAR)`) — runs the inner
    accumulator from `out[k*NBAR+i1]`'s current value, then applies
    `&&& QMASK` to that cell.  Post: cells `[k*NBAR, k*NBAR + iter)`
    carry `u16ToZq + dotZqSB`; cells outside row `k` unchanged.
  * **Outer** (`loop0`, over `k ∈ [0, NBAR)`) — runs middle per row.
    Post: rows `[0, iter)` carry the full FC; other rows unchanged.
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

/-- List index transport: if `i = j`, then `l[i] = l[j]` (with appropriate bounds). -/
private theorem arr_getElem_idx_eq {α : Type*} (a : List α) {i j : ℕ} (hij : i = j)
    (hi : i < a.length) : a[i] = a[j]'(hij ▸ hi) := by subst hij; rfl

/-! ## Inner accumulator loop (over `j ∈ [0, n sl)`).

The innermost loop walks `j ∈ [iter.start, iter.end)` updating
`out[idx] += s[k*N+j] *ʷ b[j*NBAR+i1]` in wrapping U16.  We carry
a ghost `z₀ : ZMod q` for the cell's "initial" value so the spec
composes cleanly across the middle loop at exit. -/

private theorem frodo_mul_add_sb_plus_e_loop0_loop0_loop0.spec_gen
    (sl : SecurityLevel)
    (s b : Slice U16)
    (h_s : s.length = nbar * n sl)
    (h_b : b.length = n sl * nbar)
    (out : Slice U16) (h_out : out.length = nbar * nbar)
    (i : Std.Usize) (h_i_eq : i.val = n sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = n sl)
    (k i1 : Std.Usize) (h_k : k.val < nbar) (h_i1 : i1.val < nbar)
    (idx : Std.Usize) (h_idx_eq : idx.val = k.val * nbar + i1.val)
    (z₀ : ZMod (q sl))
    (h_acc : u16ToZq sl (out.val[idx.val]'(by
        have := Bounds.idx_mul_add_lt _ _ _ _ h_k h_i1
        show idx.val < out.length; agrind)) =
      z₀ + dotZqSBPartial sl s b k.val i1.val h_k h_i1 iter.start.val
        h_s h_b (by scalar_tac)) :
    frodokem.frodo_mul_add_sb_plus_e_loop0_loop0_loop0 i iter out s b k i1 idx
      ⦃ out' =>
          ∃ (h_out' : out'.length = out.length),
            u16ToZq sl (out'.val[idx.val]'(by
                have := Bounds.idx_mul_add_lt _ _ _ _ h_k h_i1
                show idx.val < out'.length; agrind)) =
              z₀ + dotZqSBPartial sl s b k.val i1.val h_k h_i1 iter.«end».val
                h_s h_b (by scalar_tac) ∧
            (∀ k', ∀ hk' : k' < out.length, k' ≠ idx.val →
              out'.val[k']'(by show k' < out'.length; agrind) =
                out.val[k']'hk') ⦄ := by
  unfold frodokem.frodo_mul_add_sb_plus_e_loop0_loop0_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _j, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have hi_n : i.val = n sl := h_i_eq
    have h_j_lt_n : iter.start.val < n sl := by scalar_tac
    have h_idx_out : idx.val < out.length := by
      have := Bounds.idx_mul_add_lt _ _ _ _ h_k h_i1; agrind
    have h_s_idx : k.val * n sl + iter.start.val < s.length := by
      have hk1 : k.val + 1 ≤ nbar := h_k
      have hmul := Nat.mul_le_mul_right (n sl) hk1
      grind
    have h_b_idx : iter.start.val * nbar + i1.val < b.length := by
      have hi1' : i1.val + 1 ≤ nbar := h_i1
      have hmul := Nat.mul_le_mul_right nbar (Nat.succ_le_of_lt h_j_lt_n)
      grind
    have h_nbar_val : (frodokem.NBAR : Std.Usize).val = nbar := by native_decide
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ s_kj, hs_kj ⟩
    step as ⟨ i4, hi4 ⟩
    step as ⟨ i5, hi5 ⟩
    step as ⟨ b_ji, hb_ji ⟩
    step as ⟨ acc_old, hacc_old ⟩
    step as ⟨ prod, hprod ⟩
    step as ⟨ acc_new, hacc_new ⟩
    step as ⟨ out1, hout1 ⟩
    have hi3_eq : i3.val = k.val * n sl + iter.start.val := by
      simp [hi3, hi2, hi_n]
    have hi5_eq : i5.val = iter.start.val * nbar + i1.val := by
      simp [hi5, hi4, h_nbar_val]
    have hskj_eq : s_kj = s[k.val * n sl + iter.start.val]'h_s_idx := by
      rw [hs_kj]; congr 1
    have hbji_eq : b_ji = b[iter.start.val * nbar + i1.val]'h_b_idx := by
      rw [hb_ji]; congr 1
    have haccold_eq : acc_old = out.val[idx.val]'h_idx_out := by
      rw [hacc_old]
    have h_out1_len : out1.length = out.length := by
      simp [hout1, Std.Slice.set_val_eq]
    -- Accumulator step at the cell
    have h_acc_new_zq : u16ToZq sl acc_new =
        z₀ + dotZqSBPartial sl s b k.val i1.val h_k h_i1
          (iter.start.val + 1) h_s h_b (by scalar_tac) := by
      rw [dotZqSBPartial_succ sl _ _ _ _ _ _ _ _ (by scalar_tac)]
      rw [hacc_new, hprod, haccold_eq, hskj_eq, hbji_eq]
      rw [u16ToZq_wrapping_add, u16ToZq_wrapping_mul, h_acc]
      ring
    -- Substitute out1
    have h_out1_idx : out1.val[idx.val]'(by
          show idx.val < out1.length; rw [h_out1_len]; exact h_idx_out) =
        acc_new := by
      have := hout1; have := h_out1_len
      grind [Std.Slice.set_val_eq]
    -- Recurse with updated cell value
    have h_iter1_lo : iter1.start.val ≤ iter1.«end».val := by
      have h_end_eq : iter1.«end».val = iter.«end».val :=
        congr_arg UScalar.val hend'
      rw [h_end_eq]; scalar_tac
    have h_iter1_end : iter1.«end».val = n sl := by
      rw [show iter1.«end».val = iter.«end».val from congr_arg UScalar.val hend']
      exact h_iter_end
    have h_iter1_start : iter1.start.val = iter.start.val + 1 := by simp [hstart']
    have h_acc1 : u16ToZq sl (out1.val[idx.val]'(by
          show idx.val < out1.length; rw [h_out1_len]; exact h_idx_out)) =
        z₀ + dotZqSBPartial sl s b k.val i1.val h_k h_i1 iter1.start.val
          h_s h_b (by rw [h_iter1_start]; scalar_tac) := by
      rw [h_out1_idx, h_acc_new_zq]
      congr 1
      exact dotZqSBPartial_congr sl s b _ _ _ _ _ _ h_iter1_start.symm _ _
    have h_rec := frodo_mul_add_sb_plus_e_loop0_loop0_loop0.spec_gen
      sl s b h_s h_b out1 (by grind) i h_i_eq iter1 h_iter1_lo h_iter1_end
      k i1 h_k h_i1 idx h_idx_eq z₀ h_acc1
    apply Std.WP.spec_mono h_rec
    intro out' ⟨h_out'_len, h_acc', h_rest'⟩
    refine ⟨by grind, ?_, ?_⟩
    · rw [h_acc']
      congr 1
      exact dotZqSBPartial_congr sl s b _ _ _ _ _ _
        (congr_arg UScalar.val hend') _ _
    · intro k' hk' h_ne
      have h_k'_out1 : k' < out1.length := by grind
      have h_step1 : out'.val[k']'(by grind) = out1.val[k']'h_k'_out1 :=
        h_rest' k' h_k'_out1 h_ne
      rw [h_step1]
      have h_ne_i4 : (k' : ℕ) ≠ idx.val := h_ne
      have := hout1; have := h_out1_len
      grind [Std.Slice.set_val_eq]
  · let* ⟨ _o, _iter1, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    have h_eq : iter.start.val = iter.«end».val := by scalar_tac
    refine ⟨trivial, ?_, ?_⟩
    · rw [h_acc]
      congr 1
      exact dotZqSBPartial_congr sl s b _ _ _ _ _ _ h_eq _ _
    · intro k' _ _; trivial
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_mul_add_sb_plus_e_loop0_loop0_loop0`** —
inner accumulator, full FC.  Specialises `spec_gen` to entry
iterator `[0, n sl)` and `z₀ = u16ToZq sl (out[idx])`. -/
@[step]
theorem frodo_mul_add_sb_plus_e_loop0_loop0_loop0.spec
    (sl : SecurityLevel)
    (s b : Slice U16)
    (h_s : s.length = nbar * n sl)
    (h_b : b.length = n sl * nbar)
    (out : Slice U16) (h_out : out.length = nbar * nbar)
    (i : Std.Usize) (h_i_eq : i.val = n sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_start : iter.start.val = 0)
    (h_iter_end : iter.«end».val = n sl)
    (k i1 : Std.Usize) (h_k : k.val < nbar) (h_i1 : i1.val < nbar)
    (idx : Std.Usize) (h_idx_eq : idx.val = k.val * nbar + i1.val) :
    frodokem.frodo_mul_add_sb_plus_e_loop0_loop0_loop0 i iter out s b k i1 idx
      ⦃ out' =>
          ∃ (h_out' : out'.length = out.length),
            u16ToZq sl (out'.val[idx.val]'(by
                have := Bounds.idx_mul_add_lt _ _ _ _ h_k h_i1
                show idx.val < out'.length; agrind)) =
              u16ToZq sl (out.val[idx.val]'(by
                have := Bounds.idx_mul_add_lt _ _ _ _ h_k h_i1
                show idx.val < out.length; agrind)) +
              dotZqSB sl s b k.val i1.val h_k h_i1 ∧
            (∀ k', ∀ hk' : k' < out.length, k' ≠ idx.val →
              out'.val[k']'(by show k' < out'.length; agrind) =
                out.val[k']'hk') ⦄ := by
  have h_idx_out : idx.val < out.length := by
    have := Bounds.idx_mul_add_lt _ _ _ _ h_k h_i1; agrind
  set z₀ := u16ToZq sl (out.val[idx.val]'h_idx_out) with hz₀
  have h_acc0 : u16ToZq sl (out.val[idx.val]'h_idx_out) =
      z₀ + dotZqSBPartial sl s b k.val i1.val h_k h_i1 iter.start.val
        h_s h_b (by scalar_tac) := by
    have heq : dotZqSBPartial sl s b k.val i1.val h_k h_i1 iter.start.val
        h_s h_b (by scalar_tac) = 0 := by
      have h0 := dotZqSBPartial_zero sl s b k.val i1.val h_k h_i1 h_s h_b
      have hc := dotZqSBPartial_congr sl s b k.val i1.val h_k h_i1 h_s h_b
        (j₁ := iter.start.val) (j₂ := 0) h_iter_start (by scalar_tac) (Nat.zero_le _)
      exact hc.trans h0
    rw [heq, add_zero]
  have h_rec := frodo_mul_add_sb_plus_e_loop0_loop0_loop0.spec_gen
    sl s b h_s h_b out h_out i h_i_eq iter
    (by rw [h_iter_start, h_iter_end]; exact Nat.zero_le _) h_iter_end
    k i1 h_k h_i1 idx h_idx_eq z₀ h_acc0
  apply Std.WP.spec_mono h_rec
  intro out' ⟨h_out'_len, h_acc', h_rest'⟩
  refine ⟨h_out'_len, ?_, h_rest'⟩
  rw [h_acc']
  show z₀ + _ = z₀ + dotZqSB sl s b k.val i1.val h_k h_i1
  congr 1
  unfold dotZqSB
  exact dotZqSBPartial_congr sl s b k.val i1.val h_k h_i1 h_s h_b
    (j₁ := iter.«end».val) (j₂ := n sl) h_iter_end (by rw [h_iter_end]) (Nat.le_refl _)

/-! ## Middle loop (over `i1 ∈ [0, NBAR)`).

Per-cell predicate: a cell `out[k*NBAR + i1]` carries the FC value
(initial + `dotZqSB`).  The mod-`q` reduction is deferred (no QMASK
here), but `u16ToZq` reduces mod `q` anyway, so the FC-equality post
is mask-invariant. -/

/-- Per-cell predicate for the SBPlusE middle loop. Takes the **current**
cell value `x` (post-loop) and the **initial** cell value `x0` (pre-loop)
separately, to avoid threading a transport along `(k / nbar) * nbar +
(k % nbar) = k` when this predicate is consumed at the outer level. -/
private abbrev sbPlusECell (sl : SecurityLevel)
    (s b : Slice U16) (h_s : s.length = nbar * n sl)
    (h_b : b.length = n sl * nbar)
    (k : ℕ) (h_k : k < nbar) (i1 : ℕ) (h_i1 : i1 < nbar)
    (x x0 : U16) : Prop :=
  u16ToZq sl x = u16ToZq sl x0 + dotZqSB sl s b k i1 h_k h_i1

/-- Generalized middle-loop spec.  At iterator position `iter.start = v`,
columns `[0, v)` of row `k` carry the FC value; columns `[v, NBAR)` and
all other rows are unchanged from `out0`. -/
private theorem frodo_mul_add_sb_plus_e_loop0_loop0.spec_gen
    (p : Spec.FrodoKEM.Params)
    (out out0 s b : Slice U16)
    (h_out : out.length = nbar * nbar) (h_out0 : out.length = out0.length)
    (h_s : s.length = nbar * n p.sl) (h_b : b.length = n p.sl * nbar)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = nbar)
    (k : Std.Usize) (h_k : k.val < nbar)
    (h_done : ∀ i1, ∀ hi1 : i1 < iter.start.val,
       sbPlusECell p.sl s b h_s h_b k.val h_k i1
         (by scalar_tac)
         (out.val[k.val * nbar + i1]'(by
            have hi1' : i1 < nbar := by scalar_tac
            have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1'
            show k.val * nbar + i1 < out.length; agrind))
         (out0.val[k.val * nbar + i1]'(by
            have hi1' : i1 < nbar := by scalar_tac
            have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1'
            show k.val * nbar + i1 < out0.length; agrind)))
    (h_rest : ∀ k', ∀ hk' : k' < out.length,
       (k' < k.val * nbar ∨ k.val * nbar + iter.start.val ≤ k') →
         out.val[k']'hk' = out0.val[k']'(by agrind)) :
    frodokem.frodo_mul_add_sb_plus_e_loop0_loop0 i iter out s b k
      ⦃ out' =>
          ∃ _h_len : out'.length = out0.length,
          (∀ i1 (hi1 : i1 < nbar),
             sbPlusECell p.sl s b h_s h_b k.val h_k i1 hi1
               (out'.val[k.val * nbar + i1]'(by
                  have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1
                  show k.val * nbar + i1 < out'.length; agrind))
               (out0.val[k.val * nbar + i1]'(by
                  have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1
                  show k.val * nbar + i1 < out0.length; agrind))) ∧
          (∀ k', ∀ hk' : k' < out'.length,
             (k' < k.val * nbar ∨ k.val * nbar + nbar ≤ k') →
               out'.val[k']'hk' = out0.val[k']'(by agrind)) ⦄ := by
  unfold frodokem.frodo_mul_add_sb_plus_e_loop0_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_i1_lt : iter.start.val < nbar := by scalar_tac
    have h_idx_bound : k.val * nbar + iter.start.val < nbar * nbar :=
      Bounds.idx_mul_add_lt _ _ _ _ h_k h_i1_lt
    have h_nbar_val : (frodokem.NBAR : Std.Usize).val = nbar := by native_decide
    -- Compute idx
    step as ⟨ i2, hi2 ⟩
    step as ⟨ idx_u, hidx_u ⟩
    have hidx_eq : idx_u.val = k.val * nbar + iter.start.val := by
      simp [hidx_u, hi2, h_nbar_val]
    have h_idx_out : idx_u.val < out.length := by grind
    -- Inner loop call (resolved via @[step] tag); no QMASK reduction anymore.
    step as ⟨ out1, h_out1_len, h_out1_acc, h_out1_rest ⟩
    have h_idx_out1 : idx_u.val < out1.length := by rw [h_out1_len]; exact h_idx_out
    have h_acc_dotZqSB :
        u16ToZq p.sl (out1.val[idx_u.val]'h_idx_out1) =
          u16ToZq p.sl (out0.val[k.val * nbar + iter.start.val]'(by grind))
          + dotZqSB p.sl s b k.val iter.start.val h_k h_i1_lt := by
      have h_idx_eq_val :
          (k.val * nbar + iter.start.val : ℕ) = idx_u.val := hidx_eq.symm
      have h_rewrite : out1.val[idx_u.val]'h_idx_out1 =
            out1.val[k.val * nbar + iter.start.val]'(by
            show k.val * nbar + iter.start.val < out1.length
            grind) :=
        arr_getElem_idx_eq out1.val h_idx_eq_val.symm h_idx_out1
      rw [h_rewrite]
      have h_rest_eq := h_rest (k.val * nbar + iter.start.val) (by grind)
        (Or.inr (Nat.le_refl _))
      have h_chain :
          u16ToZq p.sl (out1.val[k.val * nbar + iter.start.val]'(by
            show k.val * nbar + iter.start.val < out1.length; grind)) =
          u16ToZq p.sl (out.val[k.val * nbar + iter.start.val]'(by grind)) +
          dotZqSB p.sl s b k.val iter.start.val h_k h_i1_lt := by
        have h_step1 : (out1.val[k.val * nbar + iter.start.val]'(by
              show k.val * nbar + iter.start.val < out1.length; grind) : U16) =
              out1.val[idx_u.val]'h_idx_out1 :=
          arr_getElem_idx_eq out1.val h_idx_eq_val
            (by show k.val * nbar + iter.start.val < out1.val.length; rw [show out1.val.length = out1.length from rfl, h_out1_len]; grind)
        rw [h_step1, h_out1_acc]
        have h_step2 : out.val[idx_u.val]'h_idx_out =
            out.val[k.val * nbar + iter.start.val]'(by grind) :=
          arr_getElem_idx_eq out.val h_idx_eq_val.symm h_idx_out
        rw [h_step2]
      rw [h_chain, h_rest_eq]
    -- Build h_done' for recursive call (recursion is on out1 directly; no QMASK/out2).
    have h_iter1_lo : iter1.start.val ≤ iter1.«end».val := by
      have : iter1.«end».val = iter.«end».val := by rw [hend']
      grind
    have h_iter1_end : iter1.«end».val = nbar := by
      rw [show iter1.«end».val = iter.«end».val from by rw [hend']]
      exact h_iter_end
    have h_iter1_start : iter1.start.val = iter.start.val + 1 := by simp [hstart']
    have h_done' : ∀ i1, ∀ hi1 : i1 < iter1.start.val,
        sbPlusECell p.sl s b h_s h_b k.val h_k i1
          (by rw [h_iter1_start] at hi1; scalar_tac)
          (out1.val[k.val * nbar + i1]'(by
            have hi1' : i1 < nbar := by rw [h_iter1_start] at hi1; scalar_tac
            have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1'
            show k.val * nbar + i1 < out1.length; agrind))
          (out0.val[k.val * nbar + i1]'(by
            have hi1' : i1 < nbar := by rw [h_iter1_start] at hi1; scalar_tac
            have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1'
            show k.val * nbar + i1 < out0.length; agrind)) := by
      intro i1 hi1
      rw [h_iter1_start] at hi1
      have hi1n : i1 < nbar := by scalar_tac
      have h_bd_out : k.val * nbar + i1 < out.length := by
        have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1n; grind
      have h_bd_out0 : k.val * nbar + i1 < out0.length := by grind
      have h_bd_out1 : k.val * nbar + i1 < out1.length := by grind
      by_cases hji : i1 = iter.start.val
      · subst hji
        show u16ToZq p.sl _ = _
        have h_val : out1.val[k.val * nbar + iter.start.val]'h_bd_out1 =
            out1.val[idx_u.val]'h_idx_out1 :=
          arr_getElem_idx_eq out1.val hidx_eq.symm h_bd_out1
        rw [h_val, h_acc_dotZqSB]
      · have hj' : i1 < iter.start.val := by scalar_tac
        have h_ne : (k.val * nbar + i1 : ℕ) ≠ idx_u.val := by
          intro h; rw [hidx_eq] at h
          have : i1 = iter.start.val := by scalar_tac
          exact hji this
        have h_val_out1 : out1.val[k.val * nbar + i1]'h_bd_out1 =
            out.val[k.val * nbar + i1]'h_bd_out :=
          h_out1_rest (k.val * nbar + i1) h_bd_out h_ne
        show u16ToZq p.sl _ = _
        rw [h_val_out1]
        exact h_done i1 hj'
    have h_rest' : ∀ k', ∀ hk' : k' < out1.length,
        (k' < k.val * nbar ∨ k.val * nbar + iter1.start.val ≤ k') →
          out1.val[k']'hk' = out0.val[k']'(by grind) := by
      intro k' hk' hcase
      have hk_out : k' < out.length := by grind
      by_cases h_eq : k' = idx_u.val
      · exfalso
        rw [hidx_eq] at h_eq
        rcases hcase with hlt' | hge
        · scalar_tac
        · rw [h_iter1_start] at hge; scalar_tac
      · have h_val_out1 : out1.val[k']'hk' = out.val[k']'hk_out :=
          h_out1_rest k' hk_out h_eq
        rw [h_val_out1]
        apply h_rest k' hk_out
        rcases hcase with hlt' | hge
        · left; exact hlt'
        · right; rw [h_iter1_start] at hge; scalar_tac
    exact frodo_mul_add_sb_plus_e_loop0_loop0.spec_gen p
      out1 out0 s b (by grind) (by grind) h_s h_b i h_i_eq iter1
      h_iter1_lo h_iter1_end k h_k h_done' h_rest'
  · let* ⟨ _o, _iter1, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    have h_start_eq_nbar : iter.start.val = nbar := by scalar_tac
    refine ⟨h_out0, ?_, ?_⟩
    · intro i1 hi1
      have := h_done i1 (by rw [h_start_eq_nbar]; exact hi1)
      exact this
    · intro k' hk' hcase
      apply h_rest k' hk'
      rcases hcase with hlt' | hge
      · left; exact hlt'
      · right; rw [h_start_eq_nbar]; exact hge
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_mul_add_sb_plus_e_loop0_loop0`** —
middle loop, full FC.  Specialises `spec_gen` to entry iterator
`[0, NBAR)` and `out0 = out`. -/
@[step]
theorem frodo_mul_add_sb_plus_e_loop0_loop0.spec
    (p : Spec.FrodoKEM.Params)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_start : iter.start.val = 0)
    (h_iter_end : iter.«end».val = nbar)
    (out s b : Slice U16)
    (h_out : out.length = nbar * nbar)
    (h_s : s.length = nbar * n p.sl)
    (h_b : b.length = n p.sl * nbar)
    (k : Std.Usize) (h_k : k.val < nbar) :
    frodokem.frodo_mul_add_sb_plus_e_loop0_loop0 i iter out s b k
      ⦃ out' =>
          ∃ _h_len : out'.length = out.length,
          (∀ i1 (hi1 : i1 < nbar),
             sbPlusECell p.sl s b h_s h_b k.val h_k i1 hi1
               (out'.val[k.val * nbar + i1]'(by
                  have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1
                  show k.val * nbar + i1 < out'.length; agrind))
               (out.val[k.val * nbar + i1]'(by
                  have := Bounds.idx_mul_add_lt _ _ _ _ h_k hi1
                  show k.val * nbar + i1 < out.length; agrind))) ∧
          (∀ k', ∀ hk' : k' < out'.length,
             (k' < k.val * nbar ∨ k.val * nbar + nbar ≤ k') →
               out'.val[k']'hk' = out.val[k']'(by agrind)) ⦄ := by
  apply frodo_mul_add_sb_plus_e_loop0_loop0.spec_gen p
    out out s b h_out rfl h_s h_b i h_i_eq iter (by scalar_tac) h_iter_end k h_k
  · intro i1 hi1; rw [h_iter_start] at hi1; exact (Nat.not_lt_zero _ hi1).elim
  · intro k' hk' _hcase; rfl

/-! ## Outer loop (over `k ∈ [0, NBAR)`).

For each row `k`, the middle loop fills `out[k*NBAR + i1]` for `i1 ∈
[0, NBAR)`. Flat-index invariant: cells `[0, iter.start.val * nbar)`
carry the FC; cells `[iter.start.val * nbar, out.length)` are
unchanged from `out0`. -/

private lemma nbar_pos : 0 < nbar := by native_decide

private lemma div_lt_nbar {k : ℕ} (h : k < nbar * nbar) : k / nbar < nbar := by
  rw [Nat.div_lt_iff_lt_mul nbar_pos]; rwa [Nat.mul_comm]

private lemma mod_lt_nbar (k : ℕ) : k % nbar < nbar := Nat.mod_lt _ nbar_pos

private lemma row_col_decomp (k : ℕ) : (k / nbar) * nbar + k % nbar = k := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod k nbar

/-- Generalized outer-loop spec. -/
private theorem frodo_mul_add_sb_plus_e_loop0.spec_gen
    (p : Spec.FrodoKEM.Params)
    (out out0 s b : Slice U16)
    (h_out : out.length = nbar * nbar) (h_out0 : out.length = out0.length)
    (h_s : s.length = nbar * n p.sl) (h_b : b.length = n p.sl * nbar)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = nbar)
    (h_done : ∀ k' (hk' : k' < iter.start.val * nbar),
       sbPlusECell p.sl s b h_s h_b (k' / nbar)
         (div_lt_nbar (by
            have : iter.start.val ≤ nbar := h_iter_lo.trans (Nat.le_of_eq h_iter_end)
            have : iter.start.val * nbar ≤ nbar * nbar :=
              Nat.mul_le_mul_right nbar this
            grind))
         (k' % nbar) (mod_lt_nbar k')
         (out.val[k']'(by
            have : iter.start.val ≤ nbar := h_iter_lo.trans (Nat.le_of_eq h_iter_end)
            have : iter.start.val * nbar ≤ nbar * nbar :=
              Nat.mul_le_mul_right nbar this
            grind))
         (out0.val[k']'(by
            have : iter.start.val ≤ nbar := h_iter_lo.trans (Nat.le_of_eq h_iter_end)
            have : iter.start.val * nbar ≤ nbar * nbar :=
              Nat.mul_le_mul_right nbar this
            have : out.length = out0.length := h_out0
            grind)))
    (h_rest : ∀ k', ∀ hk' : k' < out.length,
       iter.start.val * nbar ≤ k' → out.val[k']'hk' = out0.val[k']'(by agrind)) :
    frodokem.frodo_mul_add_sb_plus_e_loop0 i iter out s b
      ⦃ out' =>
          ∃ _h_len : out'.length = out0.length,
          ∀ k' (hk' : k' < nbar * nbar),
            sbPlusECell p.sl s b h_s h_b (k' / nbar)
              (div_lt_nbar hk') (k' % nbar) (mod_lt_nbar k')
              (out'.val[k']'(by
                have : out'.length = out0.length := ‹_›; grind))
              (out0.val[k']'(by grind)) ⦄ := by
  unfold frodokem.frodo_mul_add_sb_plus_e_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_k_lt : iter.start.val < nbar := by scalar_tac
    have h_le_nn : iter.start.val * nbar ≤ nbar * nbar :=
      Nat.mul_le_mul_right nbar (h_iter_lo.trans (Nat.le_of_eq h_iter_end))
    -- Middle loop call: process row iter.start
    step with frodo_mul_add_sb_plus_e_loop0_loop0.spec (p := p)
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
    -- h_done' for recursive call
    have h_done' : ∀ k' (hk' : k' < iter1.start.val * nbar),
        sbPlusECell p.sl s b h_s h_b (k' / nbar)
          (div_lt_nbar (by grind))
          (k' % nbar) (mod_lt_nbar k')
          (out1.val[k']'(by grind))
          (out0.val[k']'(by grind)) := by
      intro k' hk'
      have h_k_total : k' < nbar * nbar := by grind
      have h_k_out : k' < out.length := by grind
      have h_k_out0 : k' < out0.length := by grind
      have h_k_out1 : k' < out1.length := by grind
      have h_row : k' / nbar < nbar := div_lt_nbar h_k_total
      have h_col : k' % nbar < nbar := mod_lt_nbar k'
      have h_decomp : (k' / nbar) * nbar + k' % nbar = k' := row_col_decomp k'
      have h_k_step_bound : k' < iter.start.val * nbar + nbar := by
        rw [h_iter1_start] at hk'; grind
      by_cases h_lt : k' < iter.start.val * nbar
      · -- Old row: middle preserved this cell
        have h_row_lt : k' / nbar < iter.start.val := by
          rw [Nat.div_lt_iff_lt_mul nbar_pos]; exact h_lt
        have h_eq_out : out1.val[k']'h_k_out1 = out.val[k']'h_k_out := by
          apply h_out1_rest k' h_k_out1
          left
          have h_mul := Nat.mul_le_mul_right nbar h_row_lt
          have h_mod := mod_lt_nbar k'
          grind
        show u16ToZq p.sl _ = _
        rw [h_eq_out]
        exact h_done k' h_lt
      · -- New row: k' = iter.start * nbar + j with j = k' % nbar
        push Not at h_lt
        have h_row_eq : k' / nbar = iter.start.val := by
          have h1 : iter.start.val ≤ k' / nbar := by
            rw [Nat.le_div_iff_mul_le nbar_pos]; exact h_lt
          have h2 : k' / nbar < iter.start.val + 1 := by
            rw [Nat.div_lt_iff_lt_mul nbar_pos, Nat.add_mul, Nat.one_mul]
            exact h_k_step_bound
          grind
        have h_idx : iter.start.val * nbar + k' % nbar = k' := by
          conv_rhs => rw [← row_col_decomp k']
          rw [h_row_eq]
        -- Use h_out1_done at column k' % nbar
        have h_mid := h_out1_done (k' % nbar) h_col
        -- h_mid: sbPlusECell p.sl s b ... iter.start.val ... (k'%nbar) ...
        --          (out1[iter.start*nbar + k'%nbar])
        --          (out [iter.start*nbar + k'%nbar])
        -- Goal:  sbPlusECell p.sl s b ... (k'/nbar) ... (k'%nbar) ...
        --          (out1[k'])
        --          (out0[k'])
        show u16ToZq p.sl _ = _
        unfold sbPlusECell at h_mid
        -- Reindex: iter.start.val * nbar + k' % nbar = k'
        have h_out1_val : out1.val[iter.start.val * nbar + k' % nbar]'(by
              show iter.start.val * nbar + k' % nbar < out1.val.length
              rw [show out1.val.length = out1.length from rfl, h_out1_len, h_idx]; exact h_k_out) =
            out1.val[k']'h_k_out1 :=
          arr_getElem_idx_eq out1.val h_idx
            (by show iter.start.val * nbar + k' % nbar < out1.val.length
                rw [show out1.val.length = out1.length from rfl, h_out1_len, h_idx]; exact h_k_out)
        have h_out_val : out.val[iter.start.val * nbar + k' % nbar]'(by
              show iter.start.val * nbar + k' % nbar < out.val.length
              rw [h_idx]; exact h_k_out) =
            out.val[k']'h_k_out :=
          arr_getElem_idx_eq out.val h_idx
            (by show iter.start.val * nbar + k' % nbar < out.val.length
                rw [h_idx]; exact h_k_out)
        rw [h_out1_val, h_out_val] at h_mid
        -- Bridge out to out0 at k' (via h_rest, since k' ≥ iter.start*nbar)
        have h_out_eq_out0 : out.val[k']'h_k_out = out0.val[k']'h_k_out0 := by
          apply h_rest k' h_k_out
          have : iter.start.val * nbar ≤ iter.start.val * nbar + k' % nbar :=
            Nat.le_add_right _ _
          grind
        rw [h_out_eq_out0] at h_mid
        -- Bridge dotZqSB index: iter.start.val = k'/nbar via dotZqSB_congr
        have h_dot_eq := Properties.FrodoKEM.dotZqSB_congr p.sl s b h_row_eq.symm
          (rfl : k' % nbar = k' % nbar) h_k_lt h_col h_row h_col h_s h_b
        rw [← h_dot_eq]
        exact h_mid
    -- h_rest' for recursive call
    have h_rest' : ∀ k', ∀ hk' : k' < out1.length,
        iter1.start.val * nbar ≤ k' → out1.val[k']'hk' = out0.val[k']'(by grind) := by
      intro k' hk' h_ge
      have h_k_out : k' < out.length := by grind
      have h_eq_out : out1.val[k']'hk' = out.val[k']'h_k_out := by
        apply h_out1_rest k' hk'
        right
        rw [h_iter1_start, Nat.add_mul, Nat.one_mul] at h_ge
        grind
      rw [h_eq_out]
      apply h_rest k' h_k_out
      have h_le : iter.start.val * nbar ≤ iter1.start.val * nbar := by
        have : iter.start.val ≤ iter1.start.val := by grind
        exact Nat.mul_le_mul_right nbar this
      grind
    exact frodo_mul_add_sb_plus_e_loop0.spec_gen p
      out1 out0 s b (by grind) (by grind) h_s h_b i h_i_eq iter1
      h_iter1_lo h_iter1_end h_done' h_rest'
  · let* ⟨ _o, _iter1, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    have h_start_eq_end : iter.start.val = iter.«end».val := by scalar_tac
    have h_start_eq : iter.start.val * nbar = nbar * nbar := by
      rw [h_start_eq_end, h_iter_end]
    refine ⟨h_out0, ?_⟩
    intro k' hk'
    have h_k_total : k' < iter.start.val * nbar := by grind
    exact h_done k' h_k_total
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_mul_add_sb_plus_e_loop0`** — outer loop, full FC. -/
@[step]
theorem frodo_mul_add_sb_plus_e_loop0.spec
    (p : Spec.FrodoKEM.Params)
    (i : Std.Usize) (h_i_eq : i.val = n p.sl)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_start : iter.start.val = 0)
    (h_iter_end : iter.«end».val = nbar)
    (out s b : Slice U16)
    (h_out : out.length = nbar * nbar)
    (h_s : s.length = nbar * n p.sl)
    (h_b : b.length = n p.sl * nbar) :
    frodokem.frodo_mul_add_sb_plus_e_loop0 i iter out s b
      ⦃ out' =>
          ∃ _h_len : out'.length = out.length,
          ∀ k' (hk' : k' < nbar * nbar),
            sbPlusECell p.sl s b h_s h_b (k' / nbar) (div_lt_nbar hk')
              (k' % nbar) (mod_lt_nbar k')
              (out'.val[k']'(by
                have : out'.length = out.length := ‹_›; grind))
              (out.val[k']'(by grind)) ⦄ := by
  apply frodo_mul_add_sb_plus_e_loop0.spec_gen p
    out out s b h_out rfl h_s h_b i h_i_eq iter (by scalar_tac) h_iter_end
  · intro k' hk'; rw [h_iter_start, Nat.zero_mul] at hk'
    exact (Nat.not_lt_zero _ hk').elim
  · intro k' hk' _hge; rfl

/-! ## Leaf wrapper: `frodo_mul_add_sb_plus_e`. -/

@[step]
theorem frodo_mul_add_sb_plus_e.spec
    (p : Spec.FrodoKEM.Params)
    (out s b : Slice U16)
    (h_out_len : out.length = nbar * nbar)
    (h_s_len : s.length = nbar * n p.sl)
    (h_b_len : b.length = n p.sl * nbar) :
    frodokem.frodo_mul_add_sb_plus_e p.Inst out s b
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = nbar * nbar),
            toMatrixQ p.sl (sliceToMatrixU16 out' h_out_len') =
              (toMatrixQ p.sl (sliceToMatrixU16 s (h := h_s_len))) *
                (toMatrixQ p.sl (sliceToMatrixU16 b (h := h_b_len))) +
              toMatrixQ p.sl (sliceToMatrixU16 out (h := h_out_len)) ⦄ := by
  unfold frodokem.frodo_mul_add_sb_plus_e
  step*
  -- Close all massert and numeric goals; leave only the main FC.
  all_goals try (
    apply Std.UScalar.eq_of_val_eq
    have hn := n_le_1344 p
    simp_all [nbar_eq_8]
    rw [Nat.mod_eq_of_lt (by scalar_tac +nonLin)])
  all_goals try (exact Nat.mul_comm _ _)
  -- Main goal: matrix-product identity
  refine ⟨by grind, ?_⟩
  apply Vector.ext; intro r hr
  apply Vector.ext; intro c hc
  rw [toMatrixQ_getElem, MatrixQ_add_getElem,
      toMatrixQ_getElem, sliceToMatrixU16_getElem,
      sliceToMatrixU16_getElem]
  have hrc : r * nbar + c < nbar * nbar :=
    Bounds.idx_mul_add_lt _ _ _ _ hr hc
  have h_cell := out'_post2 (r * nbar + c) hrc
  have h_div : (r * nbar + c) / nbar = r := by
    have := nbar_pos; grind
  have h_mod : (r * nbar + c) % nbar = c := by
    have := nbar_pos; grind
  simp only [sbPlusECell, h_div, h_mod] at h_cell
  rw [← dotZqSB_eq_mul_getElem p.sl s b r c hr hc h_s_len h_b_len] at h_cell
  show u16ToZq p.sl _ = _
  rw [h_cell, add_comm]

end Properties.FrodoKEM
