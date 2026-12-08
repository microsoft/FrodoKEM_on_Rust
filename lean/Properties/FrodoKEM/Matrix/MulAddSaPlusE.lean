/-
  Matrix/MulAddSaPlusE.lean — `frodo_mul_add_sa_plus_e` (B' = S'·A + E',
  A generated on-the-fly via AES128).

  Rust source: `src/frodokem/mod.rs::frodo_mul_add_sa_plus_e` (L286).
  Spec: combines `Gen p seedA` (AES variant) + `MatrixQ.mul` + `+`
  in the `Encrypt` flow (Spec.lean L554).

  ## Algorithm

  AES-CTR-like generation of the public matrix `A : N × N`,
  STRIPE-by-STRIPE (8-wide columns of `A` per tile), followed by
  stripe-by-stripe multiply-accumulate with secret `S' : NBAR × N`
  and addition into `out` (carrying `E'`).

  * Outer loop: stripes of `STRIPE = 8` columns of `A` at a time
    (`i in (0..N).step_by(STRIPE)`).
  * Per stripe, two phases:
    1. Generate the `STRIPE × N` block of `A` via 8 × ⌈N/STRIPE⌉
       AES-128 encrypts.
    2. For `jn in (0..NBAR*N).step_by(N)` × `q in 0..N`, accumulate
       `out[jn + q] += Σ_{p ∈ stripe} s[jn + i + p] * a[p*N + q]`
       (wrapping `U16`).

  ## Decompose plan (already Aeneas-native)

  Aeneas has **already split** the outer-loop body into the two
  phases we want:

  | Phase | Aeneas-generated name | Purpose |
  |---|---|---|
  | 1 (gen)   | `frodo_mul_add_sa_plus_e_loop0_loop0` | Fill STRIPE × N slab of `a` from AES |
  | 2 (accum) | `frodo_mul_add_sa_plus_e_loop0_loop1` | Update `NBAR × STRIPE` columns of `out` |

  So **no `#decompose` invocation is needed**.

  ## FC (parent)

  `toMatrixQ sl out_final = (toMatrixQ sl s) * (GenAES sl seedA) +
   toMatrixQ sl out_initial`, where `S : NBAR × N` and the result
   `: NBAR × N`.

  ## Scope note

  The standalone proof covers the AES matrix-generation variant.
  The AES branch of `Gen` is needed nonetheless because the Rust
  function name `frodo_mul_add_sa_plus_e` is AES-only in the current
  Rust (no SHAKE-variant matmul helper).
-/
import Properties.FrodoKEM.Basic
import Properties.Iterators
import Axioms.Aes

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 8000000

/-- Local abbreviation for the `frodo_mul_add_sa_plus_e.STRIPE` constant
(= 8).  Used throughout the strengthened cascade proofs in this file. -/
private abbrev SA_STRIPE : ℕ := 8

@[simp]
private theorem SA_STRIPE_eq :
    frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = SA_STRIPE := by
  unfold frodokem.frodo_mul_add_sa_plus_e.STRIPE; rfl

/-- Partial dot product over a STRIPE-wide tile in `(s_ji, a)`:
`Σ_{l < bound} u16ToZq sl s_ji[l] * u16ToZq sl a[l * n_p + q_val]`.
Used as the accumulator invariant for `_loop0_loop1_loop0_loop0.spec`
(the innermost `sum`-update loop). -/
private noncomputable def sa_tile_partial (sl : SecurityLevel)
    (s_ji : List Std.U16) (a : List Std.U16) (n_p q_val bound : ℕ) :
    ZMod (q sl) :=
  ∑ l ∈ Finset.range bound,
    u16ToZq sl s_ji[l]! * u16ToZq sl a[l * n_p + q_val]!

@[simp]
private theorem sa_tile_partial_zero (sl : SecurityLevel)
    (s_ji a : List Std.U16) (n_p q_val : ℕ) :
    sa_tile_partial sl s_ji a n_p q_val 0 = 0 := by
  simp [sa_tile_partial]

private theorem sa_tile_partial_succ (sl : SecurityLevel)
    (s_ji a : List Std.U16) (n_p q_val m : ℕ) :
    sa_tile_partial sl s_ji a n_p q_val (m + 1) =
      sa_tile_partial sl s_ji a n_p q_val m +
        u16ToZq sl s_ji[m]! * u16ToZq sl a[m * n_p + q_val]! := by
  unfold sa_tile_partial
  rw [Finset.sum_range_succ]

/-- Bridge: re-express `sa_tile_partial` over the subslice `s[base, base + SA_STRIPE)`
as an explicit sum over `s` indexed from `base`. -/
private theorem sa_tile_partial_subslice (sl : SecurityLevel)
    (s : List Std.U16) (a : List Std.U16) (n_p q_val base : ℕ)
    (h_len : base + SA_STRIPE ≤ s.length) :
    sa_tile_partial sl (s.slice base (base + SA_STRIPE)) a n_p q_val SA_STRIPE =
      ∑ l ∈ Finset.range SA_STRIPE,
        u16ToZq sl s[base + l]! * u16ToZq sl a[l * n_p + q_val]! := by
  unfold sa_tile_partial
  apply Finset.sum_congr rfl
  intro l hl
  have hl_lt : l < SA_STRIPE := Finset.mem_range.mp hl
  congr 1
  congr 1
  exact List.getElem!_slice base (base + SA_STRIPE) l s ⟨h_len, by omega⟩

/-- Per-stripe SA contribution at row `k`, column `q`, starting from `s`'s
offset `k * n_p + i1`.  Sums one STRIPE-wide block:
`Σ_{l < SA_STRIPE} s[k*n_p + i1 + l] * a[l*n_p + q]`.  Used in
`frodo_mul_add_sa_plus_e_loop0_loop1.spec`'s per-cell accumulation
post; mirrors the `macCell` convention in
`MulAddAsPlusE/Inner.lean`. -/
private noncomputable def saStripeContribution (sl : SecurityLevel)
    (s a : List Std.U16) (n_p k q_val i1 : ℕ) : ZMod (q sl) :=
  ∑ l ∈ Finset.range SA_STRIPE,
    u16ToZq sl s[k * n_p + (i1 + l)]! * u16ToZq sl a[l * n_p + q_val]!

/-! ## Innermost dot-product helper (`loop0_loop1_loop0_loop0`)

Pure accumulation loop over `p ∈ iter`: `sum' = sum + Σ_p s[p] * a[p*N + q]`
in wrapping `U16`.  The strengthened post lifts the wrapping arithmetic
to `ZMod (q sl)` via `u16ToZq_wrapping_{add,mul}`. -/
private theorem frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0_spec_gen
    (sl : SecurityLevel)
    (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (a : alloc.vec.Vec Std.U16) (s_ji : Slice Std.U16) (q : Std.Usize)
    (sum sum0 : Std.U16)
    (h_iter_end : iter.«end».val = SA_STRIPE)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_i_pos : 0 < i.val)
    (h_a_len : a.val.length = SA_STRIPE * i.val)
    (h_s_ji_len : s_ji.length = SA_STRIPE)
    (h_q_lt : q.val < i.val)
    (h_acc : u16ToZq sl sum =
      u16ToZq sl sum0 +
        sa_tile_partial sl s_ji.val a.val i.val q.val iter.start.val) :
    frodokem.frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0 i iter a s_ji q sum
      ⦃ (result : Std.U16) =>
          u16ToZq sl result =
            u16ToZq sl sum0 +
              sa_tile_partial sl s_ji.val a.val i.val q.val SA_STRIPE ⦄ := by
  unfold frodokem.frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _p, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_curr_lt : iter.start.val < SA_STRIPE := by rw [← h_iter_end]; exact h
    have h_curr_lt_s : iter.start.val < s_ji.length := by rw [h_s_ji_len]; exact h_curr_lt
    have h_curr_mul_ovf : iter.start.val * i.val ≤ Std.Usize.max := by
      have h_le_sa : iter.start.val * i.val ≤ SA_STRIPE * i.val := by
        apply Nat.mul_le_mul_right; omega
      have h_amax : SA_STRIPE * i.val ≤ Std.Usize.max := by
        have := a.property; rw [h_a_len] at this; exact this
      omega
    have h_curr_idx_a : iter.start.val * i.val + q.val < a.val.length := by
      rw [h_a_len]
      calc iter.start.val * i.val + q.val
          < iter.start.val * i.val + i.val := by omega
        _ = (iter.start.val + 1) * i.val := by ring
        _ ≤ SA_STRIPE * i.val := Nat.mul_le_mul_right _ (by omega)
    have h_curr_ovf : iter.start.val * i.val + q.val ≤ Std.Usize.max := by
      have h_amax : a.val.length ≤ Std.Usize.max := by
        have := a.property; exact this
      omega
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    step as ⟨ i5, hi5 ⟩
    step as ⟨ sum1, hsum1 ⟩
    have h_i1_eq : i1 = s_ji.val[iter.start.val]! := by
      rw [hi1]; exact getElem!_pos _ _ _ |>.symm
    have h_i3_eq : i3.val = iter.start.val * i.val + q.val := by
      simp [hi3, hi2]
    have h_i4_eq : i4 = a.val[iter.start.val * i.val + q.val]! := by
      conv_rhs => rw [← h_i3_eq]
      rw [hi4]; exact getElem!_pos _ _ _ |>.symm
    have h_acc1 :
        u16ToZq sl sum1 =
          u16ToZq sl sum0 +
            sa_tile_partial sl s_ji.val a.val i.val q.val (iter.start.val + 1) := by
      rw [sa_tile_partial_succ]
      rw [hsum1, hi5, h_i1_eq, h_i4_eq]
      rw [u16ToZq_wrapping_add, u16ToZq_wrapping_mul]
      rw [h_acc]; ring
    have h_iter1_lo : iter1.start.val ≤ iter1.«end».val := by
      have h1 : iter1.«end».val = iter.«end».val := by rw [hend']
      have h2 : iter1.start.val = iter.start.val + 1 := hstart'
      omega
    have h_iter1_end : iter1.«end».val = SA_STRIPE := by
      rw [hend']; exact h_iter_end
    have h_acc1_conv :
        u16ToZq sl sum1 =
          u16ToZq sl sum0 +
            sa_tile_partial sl s_ji.val a.val i.val q.val iter1.start.val := by
      rw [hstart']; exact h_acc1
    exact frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0_spec_gen
      sl i iter1 a s_ji q sum1 sum0 h_iter1_end h_iter1_lo h_i_pos
      h_a_len h_s_ji_len h_q_lt h_acc1_conv
  · let* ⟨ _o, _iter1, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only []
    have h_eq : iter.start.val = SA_STRIPE := by
      have := h_iter_lo; have := h_iter_end; omega
    rw [h_eq] at h_acc
    exact h_acc
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

/-- `@[step]` form of the innermost dot product: `iter.start = 0`, so the
final `sum` carries the full STRIPE-wide tile contribution on top of the
initial accumulator. -/
@[step]
theorem frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0.spec
    (sl : SecurityLevel)
    (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (a : alloc.vec.Vec Std.U16) (s_ji : Slice Std.U16) (q : Std.Usize)
    (sum : Std.U16)
    (h_iter_start : iter.start.val = 0)
    (h_iter_end : iter.«end».val = SA_STRIPE)
    (h_i_pos : 0 < i.val)
    (h_a_len : a.val.length = SA_STRIPE * i.val)
    (h_s_ji_len : s_ji.length = SA_STRIPE)
    (h_q_lt : q.val < i.val) :
    frodokem.frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0 i iter a s_ji q sum
      ⦃ (result : Std.U16) =>
          u16ToZq sl result =
            u16ToZq sl sum +
              sa_tile_partial sl s_ji.val a.val i.val q.val SA_STRIPE ⦄ := by
  apply frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0_spec_gen
    sl i iter a s_ji q sum sum
    h_iter_end (by rw [h_iter_start]; omega) h_i_pos h_a_len h_s_ji_len h_q_lt
  simp [h_iter_start]

/-! ## Phase 1 depth-4: 8-cell write of an AES block into `a[idx..idx+8]`

Iterates `k ∈ [iter.start, STRIPE = 8)`; per `k`, packs
`block[2k] / block[2k+1]` into a `U16` and writes to `a[idx + k]`.

FC post (full):
* `a'.length = a.length` (length frame)
* For each `kk ∈ [iter.start, 8)`, the entry at `idx + kk` equals
  the little-endian U16 cell from bytes `block[2kk], block[2kk+1]`.
* Entries outside `[idx + iter.start, idx + 8)` are unchanged.
-/
@[step]
theorem frodo_mul_add_sa_plus_e_loop0_loop0_loop0_loop0.spec
    (iter : core.ops.range.Range Std.Usize)
    (a : alloc.vec.Vec Std.U16) (block : Std.Array Std.U8 16#usize)
    (idx : Std.Usize)
    (h_iter_end : iter.«end».val = frodokem.frodo_mul_add_sa_plus_e.STRIPE.val)
    (h_iter_start : iter.start.val ≤ iter.«end».val)
    (h_bound : idx.val + frodokem.frodo_mul_add_sa_plus_e.STRIPE.val
               ≤ a.val.length) :
    frodokem.frodo_mul_add_sa_plus_e_loop0_loop0_loop0_loop0 iter a block idx
    ⦃ a' =>
        ∃ (hlen : a'.val.length = a.val.length),
        (∀ kk : ℕ, iter.start.val ≤ kk → ∀ (hkk_lt : kk < iter.«end».val),
           a'.val[idx.val + kk]'(by
             rw [hlen]
             have : idx.val + kk < idx.val +
                 frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
               rw [← h_iter_end]; omega
             omega) = aesU16Cell block kk) ∧
        (∀ p : ℕ, ∀ (hp : p < a.val.length),
           (p < idx.val + iter.start.val ∨
            idx.val + iter.«end».val ≤ p) →
           a'.val[p]'(by rw [hlen]; exact hp) =
             a.val[p]'hp) ⦄ := by
  rw [frodokem.frodo_mul_add_sa_plus_e_loop0_loop0_loop0_loop0.eq_def]
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ k, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    step*
    · have hlen : (index_mut_back i4).val.length = a.val.length := by
        simp [__post2, alloc.vec.Vec.set_val_eq, List.length_set]
      omega
    have hSTRIPE : frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 8 := by
      unfold frodokem.frodo_mul_add_sa_plus_e.STRIPE; rfl
    have hiter_start_lt : iter.start.val < 8 := by omega
    have hi_lt : i.val < 16 := by simp [i_post]; omega
    have hi2_lt : i2.val < 16 := by simp [i2_post, i_post]; omega
    have hi5_val : i5.val = idx.val + iter.start.val := by
      simp only [i5_post]
    have hi5_lt : i5.val < a.val.length := by
      rw [hi5_val]; omega
    have h_set_val : (index_mut_back i4).val = a.val.set i5.val i4 := by
      simp [__post2, alloc.vec.Vec.set_val_eq]
    have h_set_length : (index_mut_back i4).val.length = a.val.length := by
      rw [h_set_val, List.length_set]
    have hi1_eq : i1 = block.val[2 * iter.start.val]'(by simp []; omega) := by
      rw [i1_post]; simp [i_post]
    have hi3_eq : i3 = block.val[2 * iter.start.val + 1]'(by
        simp []; omega) := by
      rw [i3_post]; simp [i2_post, i_post]
    have hi4_cell : i4 = aesU16Cell block iter.start.val := by
      apply Std.U16.bv_eq_imp_eq
      have hi1_bv : i1.bv = (block.val[2 * iter.start.val]'(by
          simp []; omega)).bv := by rw [hi1_eq]
      have hi3_bv : i3.bv = (block.val[2 * iter.start.val + 1]'(by
          simp []; omega)).bv := by rw [hi3_eq]
      simp only [i4_post, aesU16Cell, Std.Array.make, List.map_cons, List.map_nil]
      rw [getElem!_pos block.val (2 * iter.start.val)
            (by simp []; omega)]
      rw [getElem!_pos block.val (2 * iter.start.val + 1)
            (by simp []; omega)]
      rw [hi1_bv, hi3_bv]
    refine ⟨?_, ?_, ?_⟩
    · rw [a'_post1, h_set_length]
    · intro kk hkk_ge hkk_lt
      by_cases hkk_eq : kk = iter.start.val
      · subst hkk_eq
        have hdisj : (idx.val + iter.start.val : ℕ) < idx.val + iter1.start.val ∨
                     idx.val + iter.«end».val ≤ idx.val + iter.start.val := by
          left; rw [hstart']; omega
        have hp_a_lt : idx.val + iter.start.val < a.val.length := by
          have := h_iter_end; omega
        have hpost3 := a'_post3 (idx.val + iter.start.val)
                        (by rw [h_set_length]; exact hp_a_lt)
                        (by rw [hend']; exact hdisj)
        rw [hpost3]
        have h_val_set : (index_mut_back i4).val[idx.val + iter.start.val]'(by
            rw [h_set_length]; exact hp_a_lt)
            = (a.val.set i5.val i4)[idx.val + iter.start.val]'(by
            rw [List.length_set]; exact hp_a_lt) := by
          congr 1
        rw [h_val_set]
        calc (a.val.set i5.val i4)[idx.val + iter.start.val]'(by
                rw [List.length_set]; exact hp_a_lt)
            = (a.val.set i5.val i4)[i5.val]'(by
                rw [List.length_set]; exact hi5_lt) := by
              congr 1; exact hi5_val.symm
          _ = i4 := List.getElem_set_self _
          _ = aesU16Cell block iter.start.val := hi4_cell
      · have hkk_ge' : iter1.start.val ≤ kk := by rw [hstart']; omega
        have hkk_lt' : kk < iter1.«end».val := by rw [hend']; exact hkk_lt
        exact a'_post2 kk hkk_ge' hkk_lt'
    · intro p hp_lt hp_disj
      have hp_disj' : p < idx.val + iter1.start.val ∨
                      idx.val + iter1.«end».val ≤ p := by
        rcases hp_disj with h | h
        · left; rw [hstart']; omega
        · right; rw [hend']; exact h
      rw [a'_post3 p (by rw [h_set_length]; exact hp_lt) hp_disj']
      have h_val_set : (index_mut_back i4).val[p]'(by
          rw [h_set_length]; exact hp_lt)
          = (a.val.set i5.val i4)[p]'(by
          rw [List.length_set]; exact hp_lt) := by
        congr 1
      rw [h_val_set]
      have hp_ne : i5.val ≠ p := by
        rw [hi5_val]; rcases hp_disj with h | h
        · omega
        · omega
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

/-! ## Phase 1 depth-3: gen one row of `A` via AES (STRIPE-strided over N)

Iterates `j ∈ [0, i) step STRIPE`; per `j`, builds a 16-byte AES block
encoding `(i1+q, j)`, encrypts it, then dispatches into the depth-4
loop which writes 8 U16s into `a[q*i + j ..]`.

FC post: for each `j_cell ∈ [iter.start, iter.end)`,
`a'[q*i + j_cell] = aesRowU16 k_spec (i1+q) j_cell`;
cells outside `[q*i + iter.start, q*i + iter.end)` are unchanged.

Uses the AES boundary axiom `cipher_encrypt_block.spec`,
which requires a ghost `k_spec : AES.Key` and a
`validAesExpandedKey cipher k_spec` precondition. -/
@[step]
theorem frodo_mul_add_sa_plus_e_loop0_loop0_loop0.spec
    {k_spec : Spec.AES.Key Spec.AES.Params.aes128}
    (i : Std.Usize)
    (iter : core.iter.adapters.step_by.StepBy
              (core.ops.range.Range Std.Usize))
    (cipher : aes.AesExpandedKey 16#usize)
    (a : alloc.vec.Vec Std.U16) (i1 q : Std.Usize)
    (h_iter_end : iter.iter.«end».val = i.val)
    (h_iter_start : iter.iter.start.val ≤ iter.iter.«end».val)
    (h_iter_step : iter.step_by.val =
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val)
    (h_iter_start_mod : iter.iter.start.val %
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0)
    (h_n_mod : i.val %
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0)
    (h_bound : q.val * i.val + i.val ≤ a.val.length)
    (h_i_le : i.val ≤ Std.U16.max)
    (h_i1q_le : i1.val + q.val ≤ Std.U16.max)
    (h_aes : validAesExpandedKey cipher k_spec) :
    frodokem.frodo_mul_add_sa_plus_e_loop0_loop0_loop0 i iter cipher a i1 q
    ⦃ a' =>
        ∃ (hlen : a'.val.length = a.val.length),
        (∀ j_cell : ℕ, iter.iter.start.val ≤ j_cell →
           ∀ (hj_hi : j_cell < iter.iter.«end».val),
           a'.val[q.val * i.val + j_cell]'(by
             rw [hlen]; have := hj_hi.trans_eq h_iter_end
             have : q.val * i.val + j_cell < q.val * i.val + i.val := by omega
             omega) =
             aesRowU16 k_spec (i1.val + q.val) j_cell) ∧
        (∀ p : ℕ, ∀ (hp : p < a.val.length),
           (p < q.val * i.val + iter.iter.start.val ∨
            q.val * i.val + iter.iter.«end».val ≤ p) →
           a'.val[p]'(by rw [hlen]; exact hp) = a.val[p]'hp) ⦄ := by
  rw [frodokem.frodo_mul_add_sa_plus_e_loop0_loop0_loop0.eq_def]
  have h_step_pos : iter.step_by.val > 0 := by rw [h_iter_step]; scalar_tac
  have h_stripe_pos :
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val > 0 := by scalar_tac
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      rw [h_iter_step]
      have h_align :
          iter.iter.start.val +
          frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ i.val := by
        scalar_tac
      have h_i_le_usize : i.val ≤ Std.Usize.max := by scalar_tac
      omega
    let* ⟨ jo, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [hsome]; simp only []
    have h_a_max : a.val.length ≤ Std.Usize.max := by
      have := a.property; scalar_tac
    have h_j_lt_i : iter.iter.start.val < i.val := by rw [← h_iter_end]; omega
    have h_j_le_u16 : iter.iter.start.val ≤ Std.U16.max := by omega
    have h_align :
        iter.iter.start.val +
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ i.val := by
      scalar_tac
    have h_inner_bound :
        q.val * i.val + iter.iter.start.val +
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ a.val.length := by
      omega
    have h_iter1_end : iter1.iter.«end».val = i.val := by
      rw [hend']; exact h_iter_end
    have h_iter1_start : iter1.iter.start.val ≤ iter1.iter.«end».val := by
      rw [hstart', hend', h_iter_end, h_iter_step]; omega
    have h_iter1_step : iter1.step_by.val =
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
      rw [hstep']; exact h_iter_step
    have h_iter1_mod : iter1.iter.start.val %
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0 := by
      rw [hstart', h_iter_step, Nat.add_mod, h_iter_start_mod, Nat.mod_self]
      rfl
    step*
    have h_stripe_eq : frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 8 := by
      unfold frodokem.frodo_mul_add_sa_plus_e.STRIPE; rfl
    have h_block4 : block4 = aesCounterBlock (i1.val + q.val) iter.iter.start.val := by
      have h_i2_le : i2.val ≤ Std.U16.max := by rw [i2_post]; scalar_tac
      have h_i2_eq : i2.val = i1.val + q.val := i2_post
      have h_row_bytes_eq : row_bytes.val =
          [⟨BitVec.ofNat 8 ((i1.val + q.val) % 256)⟩,
           ⟨BitVec.ofNat 8 ((i1.val + q.val) / 256)⟩] := by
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
        block5 = aesEncryptedBlock k_spec (i1.val + q.val) iter.iter.start.val :=
      aesEncryptedBlock_of_post k_spec block4 block5
        (i1.val + q.val) iter.iter.start.val block5_post h_block4
    /- idx = q*i + iter.start -/
    have h_idx_eq : idx.val = q.val * i.val + iter.iter.start.val := by
      simp only [idx_post, i9_post]
    refine ⟨?_, ?_, ?_⟩
    · -- length
      omega
    · -- per-cell FC on [iter.iter.start, iter.iter.end)
      intro j_cell hj_lo hj_hi
      by_cases hj_split : j_cell < iter1.iter.start.val
      · -- j_cell ∈ [iter.start, iter.start + STRIPE): use this iteration's inner-loop write
        have h_kk_lt : j_cell - iter.iter.start.val <
            frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
          rw [hstart', h_iter_step] at hj_split; omega
        have h_p_lt : q.val * i.val + j_cell < q.val * i.val + iter1.iter.start.val := by
          omega
        have h_p_bound : q.val * i.val + j_cell < a1.val.length := by
          rw [a1_post1]; omega
        rw [a'_post3 (q.val * i.val + j_cell) h_p_bound (Or.inl h_p_lt)]
        -- a1[q*i+j_cell] = aesU16Cell block5 (j_cell - iter.start)
        have h_idx_eq2 : q.val * i.val + j_cell =
            idx.val + (j_cell - iter.iter.start.val) := by rw [h_idx_eq]; omega
        -- Bring index of a1.val in goal to (idx + (j_cell - iter.start))
        have h_idx_rewrite :
            a1.val[q.val * i.val + j_cell]'h_p_bound =
              a1.val[idx.val + (j_cell - iter.iter.start.val)]'(by
                rw [← h_idx_eq2]; exact h_p_bound) := by
          congr 1
        rw [h_idx_rewrite]
        rw [a1_post2 (j_cell - iter.iter.start.val) (Nat.zero_le _) h_kk_lt]
        rw [h_block5]
        rw [← aesRowU16_aligned k_spec (i1.val + q.val) iter.iter.start.val
              (j_cell - iter.iter.start.val) (by rw [← h_stripe_eq]; exact h_iter_start_mod)
              (by rw [← h_stripe_eq]; exact h_kk_lt)]
        congr 1
        omega
      · -- j_cell ∈ [iter1.start, iter1.end): use the IH directly
        have h_iter1_hi : j_cell < iter1.iter.«end».val := by
          rw [h_iter1_end, ← h_iter_end]; exact hj_hi
        exact a'_post2 j_cell (by omega) h_iter1_hi
    · -- frame outside [q*i + iter.start, q*i + iter.end)
      intro p hp_lt hp_outside
      have hp_a1 : p < a1.val.length := by rw [a1_post1]; exact hp_lt
      have h_iter1_outside :
          p < q.val * i.val + iter1.iter.start.val ∨
          q.val * i.val + iter1.iter.«end».val ≤ p := by
        cases hp_outside with
        | inl h_lo => left; rw [hstart', h_iter_step]; omega
        | inr h_hi => right; rw [h_iter1_end]; rw [h_iter_end] at h_hi; exact h_hi
      rw [a'_post3 p hp_a1 h_iter1_outside]
      have h_inner_outside :
          p < idx.val + 0 ∨
          idx.val + frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ p := by
        cases hp_outside with
        | inl h_lo => left; rw [h_idx_eq]; omega
        | inr h_hi => right; rw [h_idx_eq]; omega
      exact a1_post3 p hp_lt h_inner_outside
  · have hge : iter.iter.start.val ≥ iter.iter.«end».val := by scalar_tac
    let* ⟨ o, iter1, hnone, hiter_eq ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨trivial, ?_, ?_⟩
    · intro j_cell h1 h2; omega
    · intro p _ _; trivial
termination_by iter.iter.«end».val - iter.iter.start.val
decreasing_by agrind

/-! ## Phase 1 helper: gen STRIPE rows of `A` via AES

Iterates `q ∈ [0, STRIPE)` (the per-stripe row index within `a`); for
each `q`, iterates `j ∈ [0, N) step STRIPE` and calls AES on the `(i1+q,
j)` index pair to fill 8 consecutive `U16`s of `a[q*N + j..]`.

**Post (full FC, mirroring `frodo_mul_add_as_plus_e_loop0_loop0.spec`):**
length of `a` preserved; every cell `a'[q*N + col]` (for
`q ∈ [iter.start, iter.end)`, `col ∈ [0, n sl)`) equals
`aesRowU16 k_spec (i1+q) col`; cells outside the touched row-range are
unchanged. -/
@[step]
theorem frodo_mul_add_sa_plus_e_loop0_loop0.spec
    {k_spec : Spec.AES.Key Spec.AES.Params.aes128}
    (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (cipher : aes.AesExpandedKey 16#usize)
    (a : alloc.vec.Vec Std.U16) (i1 : Std.Usize)
    (h_n_mod : i.val %
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0)
    (h_a_len : a.val.length =
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val * i.val)
    (h_iter_end : iter.«end».val =
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val)
    (h_iter_start : iter.start.val ≤ iter.«end».val)
    (h_i_le : i.val ≤ Std.U16.max)
    (h_i1_le : i1.val + frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ Std.U16.max)
    (h_aes : validAesExpandedKey cipher k_spec) :
    frodokem.frodo_mul_add_sa_plus_e_loop0_loop0 i iter cipher a i1
      ⦃ a' =>
          ∃ (hlen : a'.val.length = a.val.length),
          (∀ q : ℕ, iter.start.val ≤ q → ∀ (hq_hi : q < iter.«end».val),
            ∀ col : ℕ, ∀ (hcol : col < i.val),
              a'.val[q * i.val + col]'(by
                rw [hlen, h_a_len]
                have h1 : q * i.val + col < q * i.val + i.val := by omega
                have h2 : (q + 1) * i.val ≤
                    frodokem.frodo_mul_add_sa_plus_e.STRIPE.val * i.val :=
                  Nat.mul_le_mul_right _ (by have := hq_hi.trans_eq h_iter_end; omega)
                have h3 : q * i.val + i.val = (q + 1) * i.val := by ring
                omega) =
                aesRowU16 k_spec (i1.val + q) col) ∧
          (∀ p : ℕ, ∀ (hp : p < a.val.length),
            (p < iter.start.val * i.val ∨ iter.«end».val * i.val ≤ p) →
            a'.val[p]'(by rw [hlen]; exact hp) = a.val[p]'hp) ⦄ := by
  rw [frodokem.frodo_mul_add_sa_plus_e_loop0_loop0.eq_def]
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ qo, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    have h_q_lt : iter.start.val < frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
      rw [← h_iter_end]; exact hlt
    have h_bound_c2 :
        iter.start.val * i.val + i.val ≤ a.val.length := by
      rw [h_a_len]
      have h_le : iter.start.val + 1 ≤ frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
        omega
      calc iter.start.val * i.val + i.val
          = (iter.start.val + 1) * i.val := by ring
        _ ≤ frodokem.frodo_mul_add_sa_plus_e.STRIPE.val * i.val :=
          Nat.mul_le_mul_right _ h_le
    have h_i1q_le : i1.val + iter.start.val ≤ Std.U16.max := by omega
    step*
    have h_iter2_start : iter2.iter.start.val = 0 := by rw [iter2_post1]; rfl
    have h_iter2_end : iter2.iter.«end».val = i.val := by rw [iter2_post1]
    have h_iter1_eq : iter1.start.val = iter.start.val + 1 := hstart'
    have h_iter1_end_eq : iter1.«end» = iter.«end» := hend'
    have h_iter1_end_val : iter1.«end».val = iter.«end».val := by rw [h_iter1_end_eq]
    refine ⟨?_, ?_, ?_⟩
    · omega
    · intro q' hq'_lo hq'_hi col hcol
      by_cases h_split : q' = iter.start.val
      · subst h_split
        have h_p_bound_a1 :
            iter.start.val * i.val + col < a1.val.length := by
          rw [a1_post1]
          calc iter.start.val * i.val + col
              < iter.start.val * i.val + i.val := by omega
            _ ≤ _ := h_bound_c2
        have h_p_lt_iter1 :
            iter.start.val * i.val + col < iter1.start.val * i.val := by
          rw [h_iter1_eq]
          calc iter.start.val * i.val + col
              < iter.start.val * i.val + i.val := by omega
            _ = (iter.start.val + 1) * i.val := by ring
        rw [a'_post3 _ h_p_bound_a1 (Or.inl h_p_lt_iter1)]
        have h_col_lo : iter2.iter.start.val ≤ col := by rw [h_iter2_start]; omega
        have h_col_hi : col < iter2.iter.«end».val := by rw [h_iter2_end]; exact hcol
        exact a1_post2 col h_col_lo h_col_hi
      · have hq'_lo' : iter1.start.val ≤ q' := by rw [h_iter1_eq]; omega
        have hq'_hi' : q' < iter1.«end».val := by rw [h_iter1_end_val]; exact hq'_hi
        exact a'_post2 q' hq'_lo' hq'_hi' col hcol
    · intro p hp_lt hp_out
      have h_p_a1 : p < a1.val.length := by rw [a1_post1]; exact hp_lt
      have h_iter1_out :
          p < iter1.start.val * i.val ∨ iter1.«end».val * i.val ≤ p := by
        cases hp_out with
        | inl h_lo =>
          left
          rw [h_iter1_eq]
          calc p < iter.start.val * i.val := h_lo
            _ ≤ (iter.start.val + 1) * i.val := Nat.mul_le_mul_right _ (by omega)
        | inr h_hi =>
          right; rw [h_iter1_end_val]; exact h_hi
      rw [a'_post3 p h_p_a1 h_iter1_out]
      have h_c2_out :
          p < iter.start.val * i.val + iter2.iter.start.val ∨
          iter.start.val * i.val + iter2.iter.«end».val ≤ p := by
        rw [h_iter2_start, h_iter2_end]
        cases hp_out with
        | inl h_lo => left; omega
        | inr h_hi =>
          right
          have : (iter.start.val + 1) * i.val ≤ iter.«end».val * i.val :=
            Nat.mul_le_mul_right _ (by omega)
          calc iter.start.val * i.val + i.val
              = (iter.start.val + 1) * i.val := by ring
            _ ≤ iter.«end».val * i.val := this
            _ ≤ p := h_hi
      exact a1_post3 p hp_lt h_c2_out
  · have hge : iter.start.val ≥ iter.«end».val := by scalar_tac
    let* ⟨ o, iter1, hnone, hiter_eq ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · trivial
    · intro q hq_lo hq_hi col _; omega
    · intro p _ _; trivial
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-! ## Phase 2 helper: accumulate the stripe into `out`

Iterates `jn ∈ [0, NBAR * N) step N`; for each `jn`, iterates `q ∈ [0,
N)`, then inner loop over `p ∈ [0, STRIPE)` accumulates
`out[jn + q] += s[jn + i1 + p] * a[p*N + q]` (wrapping U16).

For `k ∈ [0, NBAR)`, `q ∈ [0, N)`,
`out'[k*N + q] = out[k*N + q] + Σ_{p < STRIPE} s[k*N + i1 + p] *
a[p*N + q]` mod `q sl`.  Bridge via `dotZqPartial`. -/


/-- **Inner accumulation loop** (`loop0_loop1_loop0`) — iterates
`q ∈ iter`, reads `out[jn + q]`, calls the dot-product helper, writes
back. Parametric in `iter`: for each visited `q`, the new cell at
`jn + q` accumulates the full STRIPE-wide tile contribution; positions
unrelated to any visited cell are unchanged.  Recursive call is
discharged by `step*` via this same `@[step]` registration (AsPlusE
Inner.lean L625-700 pattern). -/
@[step]
theorem frodo_mul_add_sa_plus_e_loop0_loop1_loop0.spec
    (sl : SecurityLevel)
    (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (out : Slice Std.U16) (a : alloc.vec.Vec Std.U16)
    (jn : Std.Usize) (s_ji : Slice Std.U16)
    (h_n : i.val = n sl)
    (h_s_ji_len : s_ji.length = SA_STRIPE)
    (h_a_len : a.val.length = SA_STRIPE * i.val)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = n sl)
    (h_jn_idx : ∀ q, q < n sl → jn.val + q < out.length)
    (h_jn_ovf : ∀ q, q < n sl → jn.val + q ≤ Std.Usize.max) :
    frodokem.frodo_mul_add_sa_plus_e_loop0_loop1_loop0 i iter out a jn s_ji
      ⦃ (out' : Slice Std.U16) =>
          ∃ (hlen : out'.val.length = out.val.length),
          (∀ q, iter.start.val ≤ q → ∀ (hq : q < iter.«end».val),
            u16ToZq sl (out'.val[jn.val + q]'(by
              rw [hlen]; exact h_jn_idx q (hq.trans_eq h_iter_end))) =
              u16ToZq sl (out.val[jn.val + q]'(h_jn_idx q (hq.trans_eq h_iter_end))) +
              sa_tile_partial sl s_ji.val a.val i.val q SA_STRIPE) ∧
          (∀ p, ∀ (hp : p < out.val.length),
            (∀ q, iter.start.val ≤ q → q < iter.«end».val →
              p ≠ jn.val + q) →
            out'.val[p]'(by rw [hlen]; exact hp) = out.val[p]'hp) ⦄ := by
  rw [frodokem.frodo_mul_add_sa_plus_e_loop0_loop1_loop0.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _q, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_q_lt_n : iter.start.val < n sl := by rw [← h_iter_end]; exact h
    have h_q_lt_i : iter.start.val < i.val := by rw [h_n]; exact h_q_lt_n
    have h_i_pos : 0 < i.val := by omega
    have h_jn_q_idx : jn.val + iter.start.val < out.length := h_jn_idx _ h_q_lt_n
    have h_jn_q_ovf : jn.val + iter.start.val ≤ Std.Usize.max := h_jn_ovf _ h_q_lt_n
    have h_iter1_lo : iter1.start.val ≤ iter1.«end».val := by
      have h1 : iter1.«end».val = iter.«end».val := by rw [hend']
      have h2 : iter1.start.val = iter.start.val + 1 := hstart'
      omega
    have h_iter1_end : iter1.«end».val = n sl := by rw [hend']; exact h_iter_end
    step as ⟨ i1, hi1 ⟩
    step as ⟨ sum, hsum ⟩
    have h_inner :=
      frodo_mul_add_sa_plus_e_loop0_loop1_loop0_loop0.spec
        sl i ⟨0#usize, frodokem.frodo_mul_add_sa_plus_e.STRIPE⟩
        a s_ji iter.start sum
        (by rfl) (by scalar_tac) h_i_pos h_a_len h_s_ji_len h_q_lt_i
    step with h_inner as ⟨ sum1, hsum1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ s, hs_eq ⟩
    have hs_len : s.val.length = out.val.length := by rw [hs_eq]; simp
    have h_jn_idx_s : ∀ q, q < n sl → jn.val + q < s.val.length := by
      intro q hq; rw [hs_len]; exact h_jn_idx q hq
    step as ⟨ out', h_len, h_done, h_outside ⟩
    have hi2_eq : i2.val = jn.val + iter.start.val := hi2
    have h_jn_q_idx_s : jn.val + iter.start.val < s.val.length := by
      rw [hs_len]; exact h_jn_q_idx
    have h_done_bang : ∀ q, iter1.start.val ≤ q → q < iter1.«end».val →
        u16ToZq sl out'.val[jn.val + q]! =
          u16ToZq sl s.val[jn.val + q]! +
          sa_tile_partial sl s_ji.val a.val i.val q SA_STRIPE := by
      intro q hq_lo hq_hi
      have hq_n : q < n sl := by rw [← h_iter1_end]; exact hq_hi
      have hL : jn.val + q < out'.val.length := by
        rw [h_len]; exact h_jn_idx_s q hq_n
      have hR : jn.val + q < s.val.length := h_jn_idx_s q hq_n
      rw [getElem!_pos out'.val _ hL, getElem!_pos s.val _ hR]
      exact h_done q hq_lo hq_hi
    have h_outside_bang : ∀ p, p < out.val.length →
        (∀ q, iter1.start.val ≤ q → q < iter1.«end».val → p ≠ jn.val + q) →
        out'.val[p]! = s.val[p]! := by
      intro p hp_lt h_disj
      have hL : p < out'.val.length := by rw [h_len, hs_len]; exact hp_lt
      have hR : p < s.val.length := by rw [hs_len]; exact hp_lt
      rw [getElem!_pos out'.val p hL, getElem!_pos s.val p hR]
      exact h_outside p (by rw [hs_len]; exact hp_lt) h_disj
    have h_s_cell_eq : s.val[jn.val + iter.start.val]! = sum1 := by
      rw [hs_eq, ← Slice.getElem!_Nat_eq]
      exact Slice.getElem!_Nat_set_eq out i2 (jn.val + iter.start.val) sum1
        ⟨hi2_eq, h_jn_q_idx⟩
    have h_s_idx_ne : ∀ p, p ≠ jn.val + iter.start.val →
        s.val[p]! = out.val[p]! := by
      intro p hne
      have h_ne : i2.val ≠ p := by rw [hi2_eq]; exact Ne.symm hne
      simp only [← Slice.getElem!_Nat_eq]
      rw [hs_eq]
      exact Slice.getElem!_Nat_set_ne out i2 p sum1 h_ne
    have hstart_eq : iter1.start.val = iter.start.val + 1 := hstart'
    have hend_eq : iter1.«end».val = iter.«end».val := by rw [hend']
    have hsum_val : sum = out.val[jn.val + iter.start.val]! := by
      rw [hsum]
      conv_rhs => rw [← hi1]
      exact getElem!_pos _ _ _ |>.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [h_len, hs_len]
    · intro q hq_lo hq_hi
      have hq_n : q < n sl := hq_hi.trans_eq h_iter_end
      have hL : jn.val + q < out'.val.length := by
        rw [h_len, hs_len]; exact h_jn_idx q hq_n
      have hR : jn.val + q < out.val.length := h_jn_idx q hq_n
      rw [← getElem!_pos out'.val _ hL, ← getElem!_pos out.val _ hR]
      by_cases hq_eq : q = iter.start.val
      · subst hq_eq
        have h_p_s : jn.val + iter.start.val < out.val.length := h_jn_q_idx
        have h_disj_q : ∀ q', iter1.start.val ≤ q' → q' < iter1.«end».val →
            jn.val + iter.start.val ≠ jn.val + q' := by
          intro q' hq'_lo _; omega
        rw [h_outside_bang (jn.val + iter.start.val) h_p_s h_disj_q]
        rw [h_s_cell_eq, hsum1, hsum_val]
      · have hq_lo' : iter1.start.val ≤ q := by omega
        have hq_hi' : q < iter1.«end».val := by rw [hend_eq]; exact hq_hi
        have h_d := h_done_bang q hq_lo' hq_hi'
        rw [h_d, h_s_idx_ne (jn.val + q) (by omega)]
    · intro p hp_lt h_disj
      have hL : p < out'.val.length := by rw [h_len, hs_len]; exact hp_lt
      have hR : p < out.val.length := hp_lt
      rw [← getElem!_pos out'.val p hL, ← getElem!_pos out.val p hR]
      have h_disj1 : ∀ q', iter1.start.val ≤ q' → q' < iter1.«end».val →
          p ≠ jn.val + q' := by
        intro q' hq'_lo hq'_hi
        apply h_disj q' (by omega) (by rw [hend_eq] at hq'_hi; exact hq'_hi)
      rw [h_outside_bang p hp_lt h_disj1]
      apply h_s_idx_ne p
      intro habs; subst habs
      exact h_disj iter.start.val (by omega) h rfl
  · let* ⟨ _, _, hnone, _ ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨trivial, ?_, fun _ _ _ => trivial⟩
    intro q hq_lo hq_hi
    exfalso; omega
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

@[step]
theorem frodo_mul_add_sa_plus_e_loop0_loop1.spec
    (i : Std.Usize)
    (iter : core.iter.adapters.step_by.StepBy
              (core.ops.range.Range Std.Usize))
    (out s : Slice Std.U16) (a : alloc.vec.Vec Std.U16)
    (i1 : Std.Usize)
    (sl : SecurityLevel)
    (h_n : i.val = n sl)
    (h_out_len : out.length = nbar * n sl)
    (h_s_len : s.length = nbar * n sl)
    (h_a_len : a.val.length =
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val * i.val)
    (h_iter_end : iter.iter.«end».val = nbar * n sl)
    (h_iter_step : iter.step_by.val = n sl)
    (h_iter_start_mod : iter.iter.start.val % n sl = 0)
    (h_i1 : i1.val + frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ n sl) :
    frodokem.frodo_mul_add_sa_plus_e_loop0_loop1 i iter out s a i1
      ⦃ (out' : Slice Std.U16) =>
          ∃ (hlen : out'.val.length = out.val.length),
          (∀ k, iter.iter.start.val ≤ k * n sl →
                ∀ (hk_hi : k * n sl < iter.iter.«end».val),
            ∀ q, ∀ (hq : q < n sl),
             u16ToZq sl (out'.val[k * n sl + q]'(by
               rw [hlen]
               show k * n sl + q < out.length
               rw [h_out_len]
               have hk_bound : k + 1 ≤ nbar := by
                 have h_klt : k * n sl < nbar * n sl := by
                   rw [← h_iter_end]; exact hk_hi
                 have hk_lt : k < nbar := by
                   by_contra h_neg
                   push Not at h_neg
                   exact absurd h_klt (not_lt_of_ge (Nat.mul_le_mul_right _ h_neg))
                 omega
               have h_mul : (k + 1) * n sl ≤ nbar * n sl :=
                 Nat.mul_le_mul_right _ hk_bound
               have h_eq : k * n sl + n sl = (k + 1) * n sl := by ring
               omega)) =
               u16ToZq sl (out.val[k * n sl + q]'(by
                 show k * n sl + q < out.length
                 rw [h_out_len]
                 have hk_bound : k + 1 ≤ nbar := by
                   have h_klt : k * n sl < nbar * n sl := by
                     rw [← h_iter_end]; exact hk_hi
                   have hk_lt : k < nbar := by
                     by_contra h_neg
                     push Not at h_neg
                     exact absurd h_klt (not_lt_of_ge (Nat.mul_le_mul_right _ h_neg))
                   omega
                 have h_mul : (k + 1) * n sl ≤ nbar * n sl :=
                   Nat.mul_le_mul_right _ hk_bound
                 have h_eq : k * n sl + n sl = (k + 1) * n sl := by ring
                 omega)) +
               (saStripeContribution sl s.val a.val (n sl) k q i1.val)) ∧
          (∀ p, ∀ (hp : p < out.val.length),
            (∀ k, iter.iter.start.val ≤ k * n sl →
                  k * n sl < iter.iter.«end».val →
              ∀ q, q < n sl → p ≠ k * n sl + q) →
            out'.val[p]'(by rw [hlen]; exact hp) = out.val[p]'hp) ⦄ := by
  unfold frodokem.frodo_mul_add_sa_plus_e_loop0_loop1
  have h_i_pos : 0 < i.val := by
    rw [h_n]; cases sl <;> decide
  have h_n_pos : 0 < n sl := by cases sl <;> decide
  have h_n_le : n sl ≤ 1344 := by cases sl <;> decide
  by_cases h : iter.iter.start.val < iter.iter.«end».val
  · have h_step_pos : 0 < iter.step_by.val := by
      rw [h_iter_step]; cases sl <;> decide
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
    have h_align : iter.iter.start.val + iter.step_by.val ≤
        iter.iter.«end».val := by
      rw [h_iter_step, h_iter_end, hk]
      have h_end_mult : nbar * n sl = (nbar : ℕ) * n sl := rfl
      have h_kbound : k < nbar := by
        have h_iter_lt : iter.iter.start.val < nbar * n sl := by
          rw [← h_iter_end]; exact h
        agrind
      agrind
    have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      have h_e_ovf : iter.iter.«end».val ≤ Std.Usize.max := by
        have := iter.iter.«end».hBounds; agrind
      agrind
    let* ⟨ _o, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
        iter h h_step_pos h_align
    rw [hsome]; simp only []
    /- Read STRIPE-wide slice from s at [jn+i1, jn+i1+STRIPE). -/
    have h_jn_lt : iter.iter.start.val < nbar * n sl := by
      rw [← h_iter_end]; exact h
    have h_i2_le : iter.iter.start.val + i1.val ≤ s.length := by
      rw [h_s_len]
      have h_div : iter.iter.start.val + n sl ≤ nbar * n sl := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
        agrind
      agrind
    have h_i2_ovf :
        iter.iter.start.val + i1.val ≤ Std.Usize.max := by
      have := s.property; agrind
    have h_i3_le : (iter.iter.start.val + i1.val) +
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ s.length := by
      rw [h_s_len]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
      agrind
    have h_i3_ovf :
        (iter.iter.start.val + i1.val) +
          frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ Std.Usize.max := by
      have := s.property; agrind
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ s_ji, hs_ji_val, hs_ji_len ⟩
    have h_s_ji_len_stripe :
        s_ji.length = frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
      rw [hs_ji_len, hi3, hi2]; agrind
    /- Phase B inner-accum preconditions. -/
    have h_inner_idx : ∀ j, (0 : ℕ) ≤ j → j < i.val →
        iter.iter.start.val + j < out.length := by
      intro j _ hj
      rw [h_out_len]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
      have h_kbound : k + 1 ≤ nbar := by agrind
      agrind
    have h_inner_ovf : ∀ j, (0 : ℕ) ≤ j → j < i.val →
        iter.iter.start.val + j ≤ Std.Usize.max := by
      intro j _ hj
      have := h_inner_idx j (by agrind) hj
      have := out.property; agrind
    /- Phase B FC: strong post (length + done + outside). -/
    have h_phaseB :=
      frodo_mul_add_sa_plus_e_loop0_loop1_loop0.spec
        sl i ⟨0#usize, i⟩ out a iter.iter.start s_ji
        h_n
        (by rw [h_s_ji_len_stripe]; exact SA_STRIPE_eq)
        (by rw [h_n]
            have : a.val.length = SA_STRIPE * n sl := by
              have := h_a_len; rw [h_n] at this
              simpa [SA_STRIPE_eq] using this
            rw [this])
        (by simp)
        h_n
        (by intro q hq; rw [h_out_len]
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
            have h_kbound : k + 1 ≤ nbar := by agrind
            agrind)
        (by intro q hq
            have := h_inner_idx q (by agrind) (by rw [h_n]; exact hq)
            have := out.property; agrind)
    step with h_phaseB as ⟨ out1, hout1_len, hout1_done, hout1_outside ⟩
    /- Recursive call: invoke the @[step] recursive registration via `step`. -/
    have h_rec :=
      frodo_mul_add_sa_plus_e_loop0_loop1.spec i iter1 out1 s a i1 sl
        h_n (hout1_len.trans h_out_len) h_s_len h_a_len
        (by have := hend'; agrind)
        ((congrArg (·.val) hstep').trans h_iter_step)
        (by have := hstart'; have := hstep'
            rw [hstart']
            have h_step_eq : iter.step_by.val = n sl := h_iter_step
            agrind)
        h_i1
    step with h_rec as ⟨ out', hout'_len, hout'_done, hout'_outside ⟩
    /- Per-element bridge: `out1[iter.iter.start.val + q]! = s_ji's contribution`. -/
    have h_jn_eq : iter.iter.start.val + i1.val = i2.val := by rw [hi2]
    /- !-form wrappers (body uses !-form internally). -/
    have h_kbound_helper : ∀ k, k * n sl < iter.iter.«end».val → k + 1 ≤ nbar := by
      intro k hk
      have h_klt : k * n sl < nbar * n sl := by rw [← h_iter_end]; exact hk
      have h_klt' : k < nbar := by
        by_contra h_neg
        push Not at h_neg
        exact absurd h_klt (not_lt_of_ge (Nat.mul_le_mul_right _ h_neg))
      omega
    have h_cell_lt_helper : ∀ k q, k * n sl < iter.iter.«end».val →
        q < n sl → k * n sl + q < out.val.length := by
      intro k q hk hq
      have hkb := h_kbound_helper k hk
      have h_eqlen : out.val.length = out.length := rfl
      rw [h_eqlen, h_out_len]
      have h_mul_le : (k + 1) * n sl ≤ nbar * n sl :=
        Nat.mul_le_mul_right _ hkb
      have h_eq : k * n sl + n sl = (k + 1) * n sl := by ring
      omega
    have h_iterq_lt_helper : ∀ q, q < n sl →
        iter.iter.start.val + q < out.val.length := by
      intro q hq
      have h_eqlen : out.val.length = out.length := rfl
      rw [h_eqlen, h_out_len]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
      have h_iter_lt : iter.iter.start.val < nbar * n sl := by
        rw [← h_iter_end]; exact h
      have h_kbound : k + 1 ≤ nbar := by agrind
      have h_step : iter.iter.start.val + n sl ≤ nbar * n sl := by agrind
      omega
    have hout1_done_bang : ∀ q, q < i.val →
        u16ToZq sl out1.val[iter.iter.start.val + q]! =
          u16ToZq sl out.val[iter.iter.start.val + q]! +
          sa_tile_partial sl s_ji.val a.val i.val q SA_STRIPE := by
      intro q hq
      have hq_n : q < n sl := by rw [← h_n]; exact hq
      have hR : iter.iter.start.val + q < out.val.length := h_iterq_lt_helper q hq_n
      have hL : iter.iter.start.val + q < out1.val.length := by
        rw [hout1_len]; exact hR
      rw [getElem!_pos out1.val _ hL, getElem!_pos out.val _ hR]
      exact hout1_done q (Nat.zero_le _) hq
    have hout1_outside_bang : ∀ p, p < out.val.length →
        (∀ q, 0 ≤ q → q < i.val → p ≠ iter.iter.start.val + q) →
        out1.val[p]! = out.val[p]! := by
      intro p hp_lt h_disj
      have hL : p < out1.val.length := by rw [hout1_len]; exact hp_lt
      have hR : p < out.val.length := hp_lt
      rw [getElem!_pos out1.val p hL, getElem!_pos out.val p hR]
      exact hout1_outside p hp_lt h_disj
    have hout'_done_bang : ∀ k, iter1.iter.start.val ≤ k * n sl →
        k * n sl < iter1.iter.«end».val →
        ∀ q, q < n sl →
          u16ToZq sl out'.val[k * n sl + q]! =
            u16ToZq sl out1.val[k * n sl + q]! +
              saStripeContribution sl s.val a.val (n sl) k q i1.val := by
      intro k hk_lo hk_hi q hq
      have hk_hi_outer : k * n sl < iter.iter.«end».val := by
        have h_eq : iter1.iter.«end».val = iter.iter.«end».val := by rw [hend']
        rw [h_eq] at hk_hi; exact hk_hi
      have h_cell_lt_out1 : k * n sl + q < out1.val.length := by
        rw [hout1_len]; exact h_cell_lt_helper k q hk_hi_outer hq
      have h_cell_lt_out' : k * n sl + q < out'.val.length := by
        rw [hout'_len]; exact h_cell_lt_out1
      rw [getElem!_pos out'.val _ h_cell_lt_out',
          getElem!_pos out1.val _ h_cell_lt_out1]
      exact hout'_done k hk_lo hk_hi q hq
    have hout'_outside_bang : ∀ p, p < out1.val.length →
        (∀ k, iter1.iter.start.val ≤ k * n sl →
              k * n sl < iter1.iter.«end».val →
          ∀ q, q < n sl → p ≠ k * n sl + q) →
        out'.val[p]! = out1.val[p]! := by
      intro p hp_lt h_disj
      have hL : p < out'.val.length := by rw [hout'_len]; exact hp_lt
      have hR : p < out1.val.length := hp_lt
      rw [getElem!_pos out'.val p hL, getElem!_pos out1.val p hR]
      exact hout'_outside p hp_lt h_disj
    refine ⟨?_, ?_, ?_⟩
    · -- length
      rw [hout'_len, hout1_len]
    · -- done: combine Phase B (for the just-completed iteration) with IH (for further iterations)
      intro k hk_lo hk_hi q hq
      have h_cell_lt : k * n sl + q < out.val.length :=
        h_cell_lt_helper k q hk_hi hq
      have hL_strict : k * n sl + q < out'.val.length := by
        rw [hout'_len, hout1_len]; exact h_cell_lt
      have hR_strict : k * n sl + q < out.val.length := h_cell_lt
      rw [← getElem!_pos out'.val _ hL_strict,
          ← getElem!_pos out.val _ hR_strict]
      have h_cell_lt_out1 : k * n sl + q < out1.val.length := by
        rw [hout1_len]; exact h_cell_lt
      have hstart_eq : iter1.iter.start.val = iter.iter.start.val + n sl := by
        rw [hstart', h_iter_step]
      have hend_eq : iter1.iter.«end».val = iter.iter.«end».val := by rw [hend']
      have h_s_ji_slice : s_ji.val =
          List.slice (iter.iter.start.val + i1.val)
                     (iter.iter.start.val + i1.val + SA_STRIPE) s.val := by
        rw [hs_ji_val, hi3, hi2]
        congr 1; simp []
      have h_subslice_len :
          iter.iter.start.val + i1.val + SA_STRIPE ≤ s.val.length := by
        have h_eqlen : s.val.length = s.length := rfl
        rw [h_eqlen, h_s_len]
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
        have h_iter_lt : iter.iter.start.val < nbar * n sl := by
          rw [← h_iter_end]; exact h
        have h_mbound : m + 1 ≤ nbar := by agrind
        have : (m + 1) * n sl ≤ nbar * n sl := Nat.mul_le_mul_right _ h_mbound
        have h_step : iter.iter.start.val + n sl ≤ nbar * n sl := by agrind
        have h_i1_le_n : i1.val + SA_STRIPE ≤ n sl := by
          have := h_i1; simp [] at this; omega
        omega
      by_cases h_eq : k * n sl = iter.iter.start.val
      · -- Cell processed by Phase B (just-completed iteration).
        -- Frame via h_outside_r through iter1 (since k * n sl < iter1.start).
        have h_disj_ih : ∀ k', iter1.iter.start.val ≤ k' * n sl →
            k' * n sl < iter1.iter.«end».val →
            ∀ q', q' < n sl → k * n sl + q ≠ k' * n sl + q' := by
          intro k' hk'_lo hk'_hi q' hq' h_abs
          rw [hstart_eq] at hk'_lo
          rw [h_eq] at h_abs
          omega
        have h_frame := hout'_outside_bang (k * n sl + q) h_cell_lt_out1 h_disj_ih
        rw [h_frame]
        have h_q_lt_i : q < i.val := by rw [h_n]; exact hq
        have h_done_q := hout1_done_bang q h_q_lt_i
        rw [h_eq, h_done_q, ← h_eq]
        -- Now bridge sa_tile_partial → saStripeContribution
        congr 1
        rw [show i.val = n sl from h_n]
        rw [h_s_ji_slice]
        rw [sa_tile_partial_subslice sl s.val a.val (n sl) q
              (iter.iter.start.val + i1.val) h_subslice_len]
        unfold saStripeContribution
        apply Finset.sum_congr rfl
        intro l _
        congr 1
        congr 2
        · rw [← h_eq]; ring
      · -- Cell processed in a later iteration; use IH then bridge via Phase B's outside
        have hk_lo_ih : iter1.iter.start.val ≤ k * n sl := by
          rw [hstart_eq]
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
          rw [Nat.mul_comm] at hm
          have hm_le_k : m * n sl ≤ k * n sl := by rw [← hm]; exact hk_lo
          have hm_le_k' : m ≤ k := Nat.le_of_mul_le_mul_right hm_le_k h_n_pos
          have hm_ne_k : m ≠ k := by
            intro hmeq
            apply h_eq
            rw [hm, hmeq]
          have hm_lt_k : m < k := lt_of_le_of_ne hm_le_k' hm_ne_k
          have h_step : (m + 1) * n sl ≤ k * n sl :=
            Nat.mul_le_mul_right _ hm_lt_k
          calc iter.iter.start.val + n sl
              = m * n sl + n sl := by rw [hm]
            _ = (m + 1) * n sl := by ring
            _ ≤ k * n sl := h_step
        have hk_hi_ih : k * n sl < iter1.iter.«end».val := by
          rw [hend_eq]; exact hk_hi
        have h_done_ih := hout'_done_bang k hk_lo_ih hk_hi_ih q hq
        rw [h_done_ih]
        have h_disj_phaseB : ∀ q', 0 ≤ q' → q' < i.val →
            k * n sl + q ≠ iter.iter.start.val + q' := by
          intro q' _ hq'_lt h_abs
          rw [h_n] at hq'_lt
          have hgt : iter.iter.start.val < k * n sl :=
            lt_of_le_of_ne hk_lo (Ne.symm h_eq)
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
          rw [Nat.mul_comm] at hm
          have hm_lt_kn : m * n sl < k * n sl := by rw [← hm]; exact hgt
          have hm_lt_k : m < k := by
            by_contra h_neg
            push Not at h_neg
            exact absurd hm_lt_kn (not_lt_of_ge (Nat.mul_le_mul_right _ h_neg))
          have h_step : (m + 1) * n sl ≤ k * n sl :=
            Nat.mul_le_mul_right _ hm_lt_k
          rw [hm] at h_abs
          have h_expand : (m + 1) * n sl = m * n sl + n sl := by ring
          rw [h_expand] at h_step
          omega
        have h_phaseB_frame := hout1_outside_bang (k * n sl + q) h_cell_lt h_disj_phaseB
        rw [h_phaseB_frame]
    · -- outside: combine Phase B's outside (current iteration) with IH's outside
      intro p hp_lt h_disj
      have hL_strict : p < out'.val.length := by
        rw [hout'_len, hout1_len]; exact hp_lt
      rw [← getElem!_pos out'.val p hL_strict,
          ← getElem!_pos out.val p hp_lt]
      have h_p_out1 : p < out1.val.length := by rw [hout1_len]; exact hp_lt
      have hstart_eq : iter1.iter.start.val = iter.iter.start.val + n sl := by
        rw [hstart', h_iter_step]
      have hend_eq : iter1.iter.«end».val = iter.iter.«end».val := by rw [hend']
      have h_disj_ih : ∀ k', iter1.iter.start.val ≤ k' * n sl →
          k' * n sl < iter1.iter.«end».val →
          ∀ q', q' < n sl → p ≠ k' * n sl + q' := by
        intro k' hk'_lo hk'_hi q' hq'
        apply h_disj k' (by rw [hstart_eq] at hk'_lo; omega)
          (by rw [hend_eq] at hk'_hi; exact hk'_hi) q' hq'
      have h_disj_phaseB : ∀ q', 0 ≤ q' → q' < i.val →
          p ≠ iter.iter.start.val + q' := by
        intro q' _ hq'_lt
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
        rw [Nat.mul_comm] at hm
        have h_k_lo : iter.iter.start.val ≤ m * n sl := hm.le
        have h_k_hi : m * n sl < iter.iter.«end».val := by rw [← hm]; exact h
        rw [h_n] at hq'_lt
        rw [hm]
        exact h_disj m h_k_lo h_k_hi q' hq'_lt
      rw [hout'_outside_bang p h_p_out1 h_disj_ih,
          hout1_outside_bang p hp_lt h_disj_phaseB]
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only []
    refine ⟨rfl, ?_, fun _ _ _ => rfl⟩
    intro k hk_lo hk_hi q _
    exfalso; omega
  termination_by iter.iter.«end».val - iter.iter.start.val
  decreasing_by agrind

/-! ## Outer loop (recursive over StepBy iterator)

Combines the two phases and recurses on the strided StepBy iterator. -/
@[step]
theorem frodo_mul_add_sa_plus_e_loop0.spec
    {k_spec : Spec.AES.Key Spec.AES.Params.aes128}
    (i : Std.Usize)
    (iter : core.iter.adapters.step_by.StepBy
              (core.ops.range.Range Std.Usize))
    (out s : Slice Std.U16)
    (cipher : aes.AesExpandedKey 16#usize)
    (a : alloc.vec.Vec Std.U16)
    (sl : SecurityLevel)
    (h_n : i.val = n sl)
    (h_out_len : out.length = nbar * n sl)
    (h_s_len : s.length = nbar * n sl)
    (h_a_len : a.val.length =
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val * i.val)
    (h_iter_end : iter.iter.«end».val = n sl)
    (h_iter_step : iter.step_by.val =
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val)
    (h_iter_start_mod : iter.iter.start.val %
      frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0)
    (h_iter_start_le_end : iter.iter.start.val ≤ iter.iter.«end».val)
    (h_aes : validAesExpandedKey cipher k_spec) :
    frodokem.frodo_mul_add_sa_plus_e_loop0 i iter out s cipher a
      ⦃ (out' : Slice Std.U16) =>
          ∃ (hlen : out'.val.length = out.val.length),
          (∀ k : ℕ, ∀ (hk : k < nbar), ∀ q : ℕ, ∀ (hq : q < n sl),
            u16ToZq sl (out'.val[k * n sl + q]'(by
              rw [hlen]
              show k * n sl + q < out.length
              rw [h_out_len]
              have h_mul : (k + 1) * n sl ≤ nbar * n sl :=
                Nat.mul_le_mul_right _ hk
              have h_eq : k * n sl + n sl = (k + 1) * n sl := by ring
              omega)) =
              u16ToZq sl (out.val[k * n sl + q]'(by
                show k * n sl + q < out.length
                rw [h_out_len]
                have h_mul : (k + 1) * n sl ≤ nbar * n sl :=
                  Nat.mul_le_mul_right _ hk
                have h_eq : k * n sl + n sl = (k + 1) * n sl := by ring
                omega)) +
              (dotZqSaPartial sl k_spec s.val (n sl) k q iter.iter.«end».val -
                dotZqSaPartial sl k_spec s.val (n sl) k q iter.iter.start.val)) ⦄ := by
  unfold frodokem.frodo_mul_add_sa_plus_e_loop0
  have h_i_pos : 0 < i.val := by
    rw [h_n]; cases sl <;> decide
  have h_n_pos : 0 < n sl := by cases sl <;> decide
  have h_n_le : n sl ≤ 1344 := by cases sl <;> decide
  have h_n_mod : n sl % 8 = 0 := by cases sl <;> decide
  have h_stripe_eq : frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 8 := by
    unfold frodokem.frodo_mul_add_sa_plus_e.STRIPE; rfl
  by_cases h : iter.iter.start.val < iter.iter.«end».val
  · /- StepBy aligned: iter.start is a multiple of STRIPE, and
       iter.end = n sl is also a multiple of STRIPE.  -/
    have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      have h_e_ovf : iter.iter.«end».val ≤ Std.Usize.max := by
        have := iter.iter.«end».hBounds; agrind
      have h_step_pos : 0 < iter.step_by.val := by
        rw [h_iter_step]; simp
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
      have h_align : iter.iter.start.val + iter.step_by.val ≤
          iter.iter.«end».val := by
        rw [h_iter_step, h_iter_end, hk]
        have h_kbound : (k + 1) *
            frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ n sl := by
          have h_lt : iter.iter.start.val < n sl := by
            rw [← h_iter_end]; exact h
          have h_n_dvd : n sl %
              frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0 := by
            simp; cases sl <;> decide
          obtain ⟨m, hm⟩ :=
            Nat.dvd_of_mod_eq_zero h_n_dvd
          agrind
        agrind
      agrind
    let* ⟨ _o, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [hsome]; simp only []
    /- Phase 1: fill a (length-preserved, with AES-row content). -/
    have h_i1_lt : iter.iter.start.val < n sl := by
      rw [← h_iter_end]; exact h
    have h_i1_strip : iter.iter.start.val +
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ n sl := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h_iter_start_mod
      have h_n_dvd : n sl %
          frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0 := by
        simp; cases sl <;> decide
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h_n_dvd
      agrind
    have h_i_mod : i.val % frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0 := by
      have h_n_mod : n sl % frodokem.frodo_mul_add_sa_plus_e.STRIPE.val = 0 := by
        simp; cases sl <;> decide
      rw [h_n]; exact h_n_mod
    have h_i_le_u16 : i.val ≤ Std.U16.max := by
      rw [h_n]; have : n sl ≤ 1344 := h_n_le; scalar_tac
    have h_i1_le_u16 :
        iter.iter.start.val +
          frodokem.frodo_mul_add_sa_plus_e.STRIPE.val ≤ Std.U16.max := by
      have h1 : iter.iter.start.val + frodokem.frodo_mul_add_sa_plus_e.STRIPE.val
              ≤ n sl := h_i1_strip
      have hn_le : n sl ≤ 1344 := h_n_le
      scalar_tac
    step with frodo_mul_add_sa_plus_e_loop0_loop0.spec
        (k_spec := k_spec) (i := i) (cipher := cipher) (a := a)
        (i1 := iter.iter.start)
        as ⟨ a1, ha1_len, ha1_cells, ha1_outside ⟩
    /- Phase 2: accumulate into out (Phase C strong post). -/
    have h_i2_eq : nbar * i.val = nbar * n sl := by rw [h_n]
    have h_i2_ovf : nbar * i.val ≤ Std.Usize.max := by
      have := out.property; rw [h_i2_eq]; agrind
    step as ⟨ i2, hi2 ⟩
    step as ⟨ iter2, h_iter2_iter, h_iter2_step ⟩
    have h_iter2_end_val : iter2.iter.«end».val = nbar * n sl := by
      rw [h_iter2_iter, hi2]; agrind
    have h_iter2_step_val : iter2.step_by.val = n sl := by
      rw [h_iter2_step, h_n]
    have h_iter2_start_mod : iter2.iter.start.val % n sl = 0 := by
      rw [h_iter2_iter]; simp
    have h_iter2_start_zero : iter2.iter.start.val = 0 := by
      rw [h_iter2_iter]; rfl
    have ha1_len' : a1.val.length =
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val * i.val :=
      ha1_len.trans h_a_len
    step with frodo_mul_add_sa_plus_e_loop0_loop1.spec
        (i := i) (out := out) (s := s) (a := a1) (sl := sl)
        (i1 := iter.iter.start) as ⟨ out1, hout1_len, hout1_done, _hout1_outside ⟩
    /- Recursive call via `step`. -/
    have h_rec :=
      frodo_mul_add_sa_plus_e_loop0.spec (k_spec := k_spec)
        i iter1 out1 s cipher a1 sl
        h_n (hout1_len.trans h_out_len) h_s_len ha1_len'
        (by have := hend'; agrind)
        ((congrArg (·.val) hstep').trans h_iter_step)
        (by rw [hstart']
            have h_step_eq : iter.step_by.val =
              frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := h_iter_step
            agrind)
        (by rw [hstart']
            have h_end_eq : iter1.iter.«end».val = iter.iter.«end».val := by
              have := hend'; agrind
            have h_step_eq : iter.step_by.val =
              frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := h_iter_step
            rw [h_end_eq, h_step_eq]; exact h_i1_strip.trans (le_of_eq h_iter_end.symm))
        h_aes
    step with h_rec as ⟨ out', hout'_len, hout'_done ⟩
    refine ⟨hout'_len.trans hout1_len, ?_⟩
    intro k h_k q h_q
    /- Combine: out' = out1 + Δ(iter1) ; out1 = out + Δ(stripe) ; sum = Δ(iter) -/
    have hend_eq : iter1.iter.«end».val = iter.iter.«end».val := by
      rw [hend']
    have hstart_eq : iter1.iter.start.val = iter.iter.start.val +
        frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
      rw [hstart', ← h_iter_step]
    have h_kn_lt : k * n sl + q < out.length := by
      rw [h_out_len]
      have : (k + 1) * n sl ≤ nbar * n sl :=
        Nat.mul_le_mul_right _ h_k
      calc k * n sl + q < k * n sl + n sl := by omega
        _ = (k + 1) * n sl := by ring
        _ ≤ nbar * n sl := this
    /- Apply IH (out' from out1) -/
    have h_ih := hout'_done k h_k q h_q
    /- Apply Phase C done conjunct at this (k, q):
       Phase C was called with iter2.start = 0, iter2.end = nbar * n sl, step = n sl
       so the condition `iter2.start ≤ k*n sl < iter2.end` reduces to `k*n sl < nbar * n sl`
       which holds because k < nbar. -/
    have h_phaseC := hout1_done k
      (by rw [h_iter2_start_zero]; exact Nat.zero_le _)
      (by rw [h_iter2_end_val]
          have hk1 : k + 1 ≤ nbar := h_k
          have h1 : (k + 1) * n sl ≤ nbar * n sl :=
            Nat.mul_le_mul_right _ hk1
          have h2 : k * n sl + n sl = (k + 1) * n sl := by ring
          have h_q_lt : q < n sl := h_q
          omega)
      q h_q
    /- Now: u16ToZq out'[k*n+q] = u16ToZq out1[k*n+q] + Δ_{iter1}
                                = u16ToZq out[k*n+q] + Δ_stripe + Δ_{iter1}
                                = u16ToZq out[k*n+q] + Δ_{iter}
       where Δ_stripe = Σ_{l=0..7} s[k*n+(iter.start+l)] * a1[l*n+q]
                      = Σ_{l=0..7} s[k*n+(iter.start+l)] * aesRowU16(k_spec, iter.start+l, q)
                      = dotZqSaPartial(iter.start+8) - dotZqSaPartial(iter.start) -/
    rw [h_ih, h_phaseC]
    /- Unfold saStripeContribution (introduced by spec 6's strict post)
       so the bridge below targets the explicit Σ. -/
    unfold saStripeContribution
    /- Bridge a1 cells to aesRowU16 via ha1_cells; then to dotZqSaPartial. -/
    have h_stripe_contrib :
        (∑ l ∈ Finset.range SA_STRIPE,
            u16ToZq sl s.val[k * n sl + (iter.iter.start.val + l)]! *
            u16ToZq sl a1.val[l * n sl + q]!) =
          (dotZqSaPartial sl k_spec s.val (n sl) k q
              (iter.iter.start.val + frodokem.frodo_mul_add_sa_plus_e.STRIPE.val) -
            dotZqSaPartial sl k_spec s.val (n sl) k q iter.iter.start.val) := by
      have h_a1_eq : ∀ l ∈ Finset.range SA_STRIPE,
          u16ToZq sl s.val[k * n sl + (iter.iter.start.val + l)]! *
            u16ToZq sl a1.val[l * n sl + q]! =
            u16ToZq sl s.val[k * n sl + (iter.iter.start.val + l)]! *
              u16ToZq sl (aesRowU16 k_spec (iter.iter.start.val + l) q) := by
        intro l hl
        have hl_lt : l < SA_STRIPE := Finset.mem_range.mp hl
        congr 1
        -- a1.val[l * n sl + q]! = aesRowU16 k_spec (iter.iter.start.val + l) q
        -- ha1_cells: ∀ q ∈ [0, STRIPE), ∀ col < i.val, a1[q*i+col] = aesRowU16(i1+q, col)
        -- Apply with q := l, col := q, i := i.val = n sl
        have h_l_lt_stripe : l < frodokem.frodo_mul_add_sa_plus_e.STRIPE.val := by
          rw [h_stripe_eq]; exact hl_lt
        have h_l_in_iter : (0 : ℕ) ≤ l ∧ l < frodokem.frodo_mul_add_sa_plus_e.STRIPE.val :=
          ⟨Nat.zero_le _, h_l_lt_stripe⟩
        have hq_lt_i : q < i.val := by rw [h_n]; exact h_q
        have h_idx_lt : l * i.val + q < a1.val.length := by
          rw [ha1_len']
          have h1 : l * i.val + q < l * i.val + i.val := by omega
          have h2 : (l + 1) * i.val ≤
              frodokem.frodo_mul_add_sa_plus_e.STRIPE.val * i.val :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 : l * i.val + i.val = (l + 1) * i.val := by ring
          omega
        have := ha1_cells l h_l_in_iter.1 h_l_in_iter.2 q hq_lt_i
        rw [show l * n sl + q = l * i.val + q from by rw [h_n]]
        rw [getElem!_pos a1.val (l * i.val + q) h_idx_lt, this]
      rw [Finset.sum_congr rfl h_a1_eq]
      -- Now we have: Σ_{l ∈ range SA_STRIPE} f(iter.start + l)
      -- where f(x) := u16ToZq s[k*n + x] * u16ToZq (aesRowU16 k_spec x q)
      -- Goal RHS: dotZqSaPartial(... + STRIPE) - dotZqSaPartial(... .start)
      -- Use Ico decomposition.
      rw [show iter.iter.start.val + frodokem.frodo_mul_add_sa_plus_e.STRIPE.val =
            iter.iter.start.val + SA_STRIPE from by rw [h_stripe_eq, SA_STRIPE]]
      unfold dotZqSaPartial
      -- Σ_{q=0..start+SA_STRIPE} - Σ_{q=0..start} = Σ_{q ∈ Ico start (start+SA_STRIPE)}
      rw [← Finset.sum_Ico_eq_sub _
        (Nat.le_add_right iter.iter.start.val SA_STRIPE)]
      -- Reindex: l = q - start
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
    rw [h_stripe_contrib]
    rw [hstart_eq, hend_eq]
    ring
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only []
    refine ⟨rfl, ?_⟩
    intro k _ q _
    have h_eq : iter.iter.start.val = iter.iter.«end».val := by
      omega
    rw [h_eq]; ring
  termination_by iter.iter.«end».val - iter.iter.start.val
  decreasing_by agrind

/-! ## SA-orientation bridges: matrix equation `S · A + out` from per-cell visit

Mirrors the AS-orientation bridges in `MulAddAsPlusE.lean` (L62-115).  The
SA loop fills the public matrix `A : N × N` STRIPE-by-STRIPE along its
*rows* (Phase-1) and then accumulates `S : NBAR × N` against the STRIPE
slab (Phase-2).  The natural per-cell post for the outer `_loop0.spec` is
therefore in the SA orientation: `out'[k][j] = out[k][j] + Σ_q S[k][q]
* A[q][j]`, with the sum running over the column index `q` of `S` (= row
index of `A`).  The partial-sum is `dotZqSaPartial` (defined in
`Conversions.lean`). -/

/-- Bridge: `dotZqSaPartial` (the running partial dot product in SA
orientation) equals the `(k, j)`-entry of `toMatrixQ s * GenAES`. -/
private theorem dotZqSaPartial_eq_s_mul_genAES
    (sl : SecurityLevel) (seedA : Spec.AES.Key Spec.AES.Params.aes128)
    (s : Slice Std.U16) (h_s_len : s.length = nbar * n sl)
    (k j : ℕ) (hk : k < nbar) (hj : j < n sl)
    (h_mod : n sl % 8 = 0) :
    dotZqSaPartial sl seedA s.val (n sl) k j (n sl) =
      ((toMatrixQ sl (sliceToMatrixU16 s h_s_len) *
          GenAES sl seedA)[k]'hk)[j]'hj := by
  rw [MatrixQ_mul_getElem]
  unfold dotZqSaPartial
  symm
  apply Finset.sum_bij (fun (x : Fin (n sl)) _ => x.val)
  · intros x _; simp [x.isLt]
  · intros x₁ _ x₂ _ h; exact Fin.ext h
  · intros q hq
    exact ⟨⟨q, Finset.mem_range.mp hq⟩, Finset.mem_univ _, rfl⟩
  intros x _
  have h_x : x.val < n sl := x.isLt
  rw [Fin.getElem_fin, toMatrixQ_getElem, sliceToMatrixU16_getElem,
      ← aesRowU16_genAES sl seedA x.val j h_x hj h_mod,
      ← getElem!_pos s.val (k * n sl + x.val)]

/-- **Bridge: matrix-level `S·A + out` from per-cell `dotZqSaPartial`.**

Mirrors `toMatrixQ_genAES_mul_add_of_visit` for the SA orientation: bakes
in the `dotZqSaPartial → (S * GenAES)` rewrite at the per-cell level.
Used by `frodo_mul_add_sa_plus_e.spec` to discharge the leaf FC equality
from the (future) strengthened inner-loop per-cell post. -/
private theorem toMatrixQ_s_mul_genAES_add_of_visit
    (sl : SecurityLevel) (seedA : 𝔹 16)
    (out s out' : Slice Std.U16)
    (h_s : s.length = nbar * n sl) (h_out : out.length = nbar * n sl)
    (h_out' : out'.length = nbar * n sl)
    (h_n_mod : n sl % 8 = 0)
    (h_visit : ∀ (k j : ℕ),
        k < nbar → j < n sl →
        ∃ (h_lt : k * n sl + j < out.length)
          (h_lt' : k * n sl + j < out'.length),
          u16ToZq sl (out'.val[k * n sl + j]'h_lt') =
            u16ToZq sl (out.val[k * n sl + j]'h_lt) +
              dotZqSaPartial sl seedA s.val (n sl) k j (n sl)) :
    toMatrixQ sl (sliceToMatrixU16 out' h_out') =
      toMatrixQ sl (sliceToMatrixU16 s h_s) * GenAES sl seedA +
      toMatrixQ sl (sliceToMatrixU16 out h_out) := by
  apply Vector.ext; intro k hk
  apply Vector.ext; intro j hj
  rw [toMatrixQ_getElem, MatrixQ_add_getElem, toMatrixQ_getElem,
      sliceToMatrixU16_getElem, sliceToMatrixU16_getElem,
      ← dotZqSaPartial_eq_s_mul_genAES sl seedA s h_s k j hk hj h_n_mod]
  obtain ⟨h_lt, h_lt', hv⟩ := h_visit k j hk hj
  rw [← getElem!_pos out.val (k * n sl + j) h_lt,
      ← getElem!_pos out'.val (k * n sl + j) h_lt'] at hv
  rw [← getElem!_pos out'.val (k * n sl + j),
      ← getElem!_pos out.val (k * n sl + j), hv]
  ring

/-- Bridge: aes.keyToSpecKey on a 16-byte slice equals `seed.toSpec`. -/
private theorem keyToSpecKey_aes128_eq_toSpec (seed_a : Slice Std.U8)
    (h_seed_len : seed_a.length = 16)
    (h_arr : seed_a.val.length = (16#usize : Std.Usize).val) :
    aes.arrayToAesKey ⟨seed_a.val, h_arr⟩ =
      seed_a.toSpec 16 h_seed_len := by
  unfold aes.arrayToAesKey Slice.toSpec sliceToSpecBytes
  apply Vector.ext
  intro i hi
  simp [AES.Params.Nk]

/-! ## Leaf wrapper — full FC

Postcondition: `toMatrixQ sl out_final = S * A + out_initial`, where
`A : N × N` is `Gen p seedA`, `S : NBAR × N` is `toMatrixQ sl s`, and
the result matrix is shaped `NBAR × N`.

Informal proof:
1. `unfold frodo_mul_add_sa_plus_e`; discharge `try_into`
   (16-byte slice-to-array conversion); register AES expanded key
   (`aes.aes128.new.spec`).
2. `step` into `_loop0`; per its spec the recursive walk over the
   strided iterator yields the full FC. -/
@[step]
theorem frodo_mul_add_sa_plus_e.spec
    (p : Spec.FrodoKEM.Params)
    (_h_std : p.variant = .Standard) (_h_aes : p.prg = .AES)
    (out s : Slice Std.U16) (seed_a : Slice Std.U8)
    (h_out_len : out.length = nbar * n p.sl)
    (h_s_len : s.length = nbar * n p.sl)
    (h_seed_len : seed_a.length = 16) :
    frodokem.frodo_mul_add_sa_plus_e p.Inst out s seed_a
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = nbar * n p.sl),
            toMatrixQ p.sl (sliceToMatrixU16 out' h_out_len') =
              (toMatrixQ p.sl (sliceToMatrixU16 s (h := h_s_len))) *
                (GenAES p.sl ((seed_a.toSpec _ h_seed_len).cast (by simp))) +
              toMatrixQ p.sl (sliceToMatrixU16 out (h := h_out_len)) ⦄ := by
  unfold frodokem.frodo_mul_add_sa_plus_e
  have h_n_mod : n p.sl % 8 = 0 := by cases p.sl <;> decide
  have h_n_le : n p.sl ≤ 1344 := by cases p.sl <;> decide
  step*
  · have h_rv : right_val.val = i.val * 8 := by
      simp [right_val_post]
      rw [Nat.mod_eq_of_lt]
      cases System.Platform.numBits_eq <;>
        simp_all <;> scalar_tac
    apply UScalar.eq_of_val_eq
    simp only [Slice.len, h_rv, h_out_len, i_post, nbar]
    scalar_tac
  · have h_out'_len : out'.length = nbar * n p.sl := by
      show out'.val.length = nbar * n p.sl
      rw [out'_post1]
      exact h_out_len
    refine ⟨h_out'_len, ?_⟩
    have h_visit :
        ∀ k j : Nat, k < nbar → j < n p.sl →
        ∃ (h_lt : k * n p.sl + j < out.length)
          (h_lt' : k * n p.sl + j < out'.length),
          u16ToZq p.sl (out'.val[k * n p.sl + j]'h_lt') =
            u16ToZq p.sl (out.val[k * n p.sl + j]'h_lt) +
              dotZqSaPartial p.sl (sliceToAesKey seed_a h_seed_len)
                s.val (n p.sl) k j (n p.sl) := by
      intro k j hk hj
      have h_lt : k * n p.sl + j < out.length := by
        rw [h_out_len]
        have h1 : (k + 1) * n p.sl ≤ nbar * n p.sl :=
          Nat.mul_le_mul_right _ hk
        have h2 : k * n p.sl + n p.sl = (k + 1) * n p.sl := by ring
        omega
      have h_lt' : k * n p.sl + j < out'.length := by
        show k * n p.sl + j < out'.val.length
        rw [out'_post1]
        exact h_lt
      have h_done := out'_post2 k hk j hj
      have h_iter_end_v : iter.iter.«end».val = n p.sl := by
        rw [iter_post1]
        exact i_post
      have h_iter_start_v : iter.iter.start.val = 0 := by
        rw [iter_post1]
        rfl
      simp only [h_iter_end_v, h_iter_start_v, dotZqSaPartial_zero,
        sub_zero] at h_done
      exact ⟨h_lt, h_lt', h_done⟩
    have h_key_bridge :
        sliceToAesKey seed_a h_seed_len =
          Vector.cast (by simp [AES.Params.Nk])
            (seed_a.toSpec 16 h_seed_len) := by
      unfold sliceToAesKey
      rfl
    rw [toMatrixQ_s_mul_genAES_add_of_visit p.sl _ out s out'
          h_s_len h_out_len h_out'_len h_n_mod h_visit, h_key_bridge]
    rfl

end Properties.FrodoKEM
