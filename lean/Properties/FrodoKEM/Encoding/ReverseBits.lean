/-
  Encoding/ReverseBits.lean — `reverse_byte_bits` and `reverse_low_bits`.

  Rust source: `src/frodokem/mod.rs::reverse_byte_bits` (L406),
  `src/frodokem/mod.rs::reverse_low_bits` (L396).

  Helpers used by `frodo_pack` / `frodo_unpack` to do the bit-level
  reordering that bridges Rust's little-endian byte layout to the
  spec's big-endian bit ordering (§6.2).

  Both functions are total (no `fail`), so the True-post specs are
  enough for the call-site step* chains in Pack/Unpack inner loops.
  Value-level specs (bit-reversal semantics) are deferred to the
  point at which the Pack/Unpack bit-stream invariant is materialised.
-/
import Properties.Iterators

open Aeneas Aeneas.Std Result
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/- ## `reverse_byte_bits` — bit-reverse a `U8` (8-step I32 loop) -/

private theorem reverse_byte_bits_loop.spec
    (iter : core.ops.range.Range Std.I32) (x y : Std.U8)
    (hstart : 0 ≤ iter.start.val)
    (hend : iter.«end».val ≤ 8) :
    frodokem.reverse_byte_bits_loop iter x y ⦃ fun _ => True ⦄ := by
  rw [frodokem.reverse_byte_bits_loop.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_I32_next_some
    rw [hsome]; simp only []
    step as ⟨ _i ⟩
    step as ⟨ _i1 ⟩
    step as ⟨ y1 ⟩
    step as ⟨ x1 ⟩
    exact reverse_byte_bits_loop.spec iter1 x1 y1 (by scalar_tac) (by scalar_tac)
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_I32_next_none
    rw [hnone]; simp
  termination_by (iter.«end».val - iter.start.val).toNat
  decreasing_by agrind

@[step]
theorem reverse_byte_bits.spec (x : Std.U8) :
    frodokem.reverse_byte_bits x ⦃ fun _ => True ⦄ := by
  unfold frodokem.reverse_byte_bits
  exact reverse_byte_bits_loop.spec _ x 0#u8 (by scalar_tac) (by scalar_tac)

/- ## `reverse_low_bits` — bit-reverse the low `d` bits of a `U16` (U8 loop) -/

private theorem reverse_low_bits_loop.spec
    (iter : core.ops.range.Range Std.U8) (x y : Std.U16) :
    frodokem.reverse_low_bits_loop iter x y ⦃ fun _ => True ⦄ := by
  rw [frodokem.reverse_low_bits_loop.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_U8_next_some
    rw [hsome]; simp only []
    step as ⟨ _i ⟩
    step as ⟨ _i1 ⟩
    step as ⟨ y1 ⟩
    step as ⟨ x1 ⟩
    exact reverse_low_bits_loop.spec iter1 x1 y1
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_U8_next_none
    rw [hnone]; simp
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

@[step]
theorem reverse_low_bits.spec (x : Std.U16) (d : Std.U8) :
    frodokem.reverse_low_bits x d ⦃ fun _ => True ⦄ := by
  unfold frodokem.reverse_low_bits
  exact reverse_low_bits_loop.spec _ x 0#u16

/- ## Value-level specs (`.val`): bit-reversal semantics

These are required by the Pack/Unpack `spec_gen_val` companions to
characterize the bits produced by the two reversal helpers.

Note we use `@[step]` registration so that `step with reverse_*_bits.val`
fires inside the spec_val proofs in Pack/Unpack. The earlier
`reverse_*_bits.spec` lemmas remain (they have `True` post and don't
conflict; the val versions strictly subsume them). -/

/- BV helper: shift composition. Used in reverse_byte_bits_loop.val. -/
private theorem bv_ushiftRight_comp_8 (x : BitVec 8) (a b : Nat) :
    (x >>> a) >>> b = x >>> (a + b) := by
  ext i; simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

/- BV helper: one step of the reverse-byte invariant. bv_decide handles it. -/
private theorem bv_reverse_shift_step_8 (x : BitVec 8) (n : Nat) (hn : n < 8) :
    ((x.reverse >>> (8 - n)) <<< 1) ||| ((x >>> n) &&& 1) =
      x.reverse >>> (7 - n) := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n' <;>
    first | bv_decide | (exfalso; scalar_tac)

/- Value-level spec for `reverse_byte_bits_loop`.

Invariant: `x.bv = x0.bv >>> n`, `y.bv = x0.bv.reverse >>> (8 - n)`.
At loop exit: `result.bv = x0.bv.reverse`. -/
private theorem reverse_byte_bits_loop.val
    (iter : core.ops.range.Range Std.I32) (x y x0 : Std.U8)
    (hstart : 0 ≤ iter.start.val)
    (hend : iter.«end».val = 8)
    (n : Nat) (hn : n = iter.start.val.toNat) (hn_le : n ≤ 8)
    (hx : x.bv = x0.bv >>> n)
    (hy : y.bv = x0.bv.reverse >>> (8 - n)) :
    frodokem.reverse_byte_bits_loop iter x y
      ⦃ fun result => result.bv = x0.bv.reverse ⦄ := by
  rw [frodokem.reverse_byte_bits_loop.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_I32_next_some
    rw [hsome]; simp only []
    step as ⟨ i, _, hi_bv ⟩
    step as ⟨ i1, _, hi1_bv ⟩
    step as ⟨ y1, _, hy1_bv ⟩
    step as ⟨ x1, _, hx1_bv ⟩
    have hn_lt : n < 8 := by scalar_tac
    have hx1 : x1.bv = x0.bv >>> (n + 1) := by
      simp only [hx1_bv, hx, bv_ushiftRight_comp_8]
    have hy1 : y1.bv = x0.bv.reverse >>> (8 - (n + 1)) := by
      simp only [hy1_bv, hi_bv, hi1_bv, hy, hx]
      have h7n : 7 - n = 8 - (n + 1) := by omega
      rw [← h7n]
      have h1bv : (1#u8).bv = (1 : BitVec 8) := by rfl
      rw [h1bv]
      exact bv_reverse_shift_step_8 x0.bv n hn_lt
    exact reverse_byte_bits_loop.val iter1 x1 y1 x0
      (by scalar_tac) (by scalar_tac)
      (n + 1) (by rw [hstart']; scalar_tac) (by scalar_tac) hx1 hy1
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_I32_next_none
    rw [hnone]; simp
    rw [hy]; have hn8 : n = 8 := by scalar_tac
    subst hn8; simp
  termination_by (iter.«end».val - iter.start.val).toNat
  decreasing_by agrind

@[step]
theorem reverse_byte_bits.val (x : Std.U8) :
    frodokem.reverse_byte_bits x
      ⦃ fun result => result.bv = x.bv.reverse ⦄ := by
  unfold frodokem.reverse_byte_bits
  have h0 : (0#u8).bv = x.bv.reverse >>> (8 - 0) := by simp; ext i; simp
  exact reverse_byte_bits_loop.val _ x 0#u8 x
    (by scalar_tac) (by scalar_tac)
    0 (by scalar_tac) (by scalar_tac) (by simp) h0

/- Pointwise identity for the reverse_low_bits inductive step. -/
private theorem reverseLowBits_inv_step_16 (x0 y x : BitVec 16)
    (n : Nat) (hn : n < 16)
    (hinv : ∀ k, y.getLsbD k = (decide (k < n) && x0.getLsbD (n - 1 - k)))
    (hx : x = x0 >>> n) :
    ∀ k, ((y <<< 1) ||| (x &&& 1)).getLsbD k =
      (decide (k < n + 1) && x0.getLsbD (n + 1 - 1 - k)) := by
  intro k
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, hx]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk16 : k < 16
    · simp [hk0, hk16, hinv (k - 1)]
      by_cases hkn : k ≤ n
      · have h1 : (k - 1 < n) ↔ (k ≤ n) := by omega
        have h2 : n - 1 - (k - 1) = n + 1 - 1 - k := by omega
        simp [h1, hkn, h2]
      · have h1 : ¬ (k - 1 < n) := by omega
        simp [h1, hkn]
    · simp [hk0, hk16]; omega

/- Value-level spec for `reverse_low_bits_loop`.

Invariant: `x.bv = x0.bv >>> n`,
           `y.bv.getLsbD k = (k < n && x0.bv.getLsbD (n-1-k))`.
At loop exit (iter.end = d): the same with `n := d`. -/
private theorem reverse_low_bits_loop.val
    (iter : core.ops.range.Range Std.U8) (x y x0 : Std.U16)
    (hstart : 0 ≤ iter.start.val)
    (hend : iter.«end».val ≤ 16)
    (n : Nat) (hn : n = iter.start.val) (hn_le : n ≤ iter.«end».val)
    (hx : x.bv = x0.bv >>> n)
    (hinv : ∀ k, y.bv.getLsbD k = (decide (k < n) && x0.bv.getLsbD (n - 1 - k))) :
    frodokem.reverse_low_bits_loop iter x y
      ⦃ fun result =>
        ∀ k, result.bv.getLsbD k =
          (decide (k < iter.«end».val) && x0.bv.getLsbD (iter.«end».val - 1 - k)) ⦄ := by
  rw [frodokem.reverse_low_bits_loop.eq_def]
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_U8_next_some
    rw [hsome]; simp only []
    step as ⟨ i, _, hi_bv ⟩
    step as ⟨ i1, _, hi1_bv ⟩
    step as ⟨ y1, _, hy1_bv ⟩
    step as ⟨ x1, _, hx1_bv ⟩
    have hn_lt : n < 16 := by scalar_tac
    have hx1 : x1.bv = x0.bv >>> (n + 1) := by
      simp only [hx1_bv, hx]; ext i
      simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
    have hinv1 : ∀ k, y1.bv.getLsbD k =
        (decide (k < n + 1) && x0.bv.getLsbD (n + 1 - 1 - k)) := by
      intro k
      simp only [hy1_bv, hi_bv, hi1_bv]
      have h1bv : (1#u16).bv = (1 : BitVec 16) := by rfl
      rw [h1bv]
      exact reverseLowBits_inv_step_16 x0.bv y.bv x.bv n hn_lt
        (fun k => by rw [hinv k]) hx k
    have hend_eq : iter1.«end».val = iter.«end».val := by rw [hend']
    rw [← hend_eq]
    exact reverse_low_bits_loop.val iter1 x1 y1 x0
      (by scalar_tac) (by scalar_tac)
      (n + 1) (by rw [hstart']; scalar_tac) (by rw [hend_eq]; scalar_tac) hx1 hinv1
  · push Not at h
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_U8_next_none
    rw [hnone]; simp only []
    have : n = iter.«end».val := by scalar_tac
    subst this; exact hinv
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind

@[step]
theorem reverse_low_bits.val (x : Std.U16) (d : Std.U8) (hd : d.val ≤ 16) :
    frodokem.reverse_low_bits x d
      ⦃ fun result =>
        ∀ k, result.bv.getLsbD k =
          (decide (k < d.val) && x.bv.getLsbD (d.val - 1 - k)) ⦄ := by
  unfold frodokem.reverse_low_bits
  have h0 : ∀ k, (0#u16).bv.getLsbD k = (decide (k < 0) && x.bv.getLsbD (0 - 1 - k)) := by
    intro k; simp
  exact reverse_low_bits_loop.val _ x 0#u16 x
    (by scalar_tac) (by scalar_tac)
    0 (by scalar_tac) (by scalar_tac) (by simp) h0

end Properties.FrodoKEM
