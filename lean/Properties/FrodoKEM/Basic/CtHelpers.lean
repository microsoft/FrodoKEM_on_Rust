/-
  Basic/CtHelpers.lean — constant-time helpers from `frodokem/mod.rs`.

  Covers `ct_equal_u16` (L548–568) and `ct_select_bytes` (L572–579)
  plus the little-endian byte ↔ u16 utilities `bytes_to_u16_le_into`
  (L56) and `u16_to_bytes_le_into` (L67).

  ## Functions

  | Rust | Lean |
  |---|---|
  | `ct_equal_u16(a, b) -> u8` | `0xFF` iff `a = b` pointwise, else `0x00` |
  | `ct_select_bytes(dst, a, b, mask)` | `dst[i] = if mask = 0xFF then a[i] else b[i]` |
  | `bytes_to_u16_le_into(dst, src)` | `dst[i] = (src[2i] : u16) | (src[2i+1] : u16) << 8` |
  | `u16_to_bytes_le_into(dst, src)` | `dst[2i] = src[i] & 0xFF`, `dst[2i+1] = src[i] >> 8` |

  ## Postconditions and proof shape

  All four are simple per-cell maps, with a `_loop.spec` carrying the
  structural invariant and a leaf wrapper providing full FC.

  ### `ct_equal_u16`

  ### `ct_select_bytes`

  Postcondition: for `mask ∈ {0x00, 0xFF}`, `dst'[i] = if mask = 0xFF
  then a[i] else b[i]`.  Outside `{0x00, 0xFF}` the function still
  runs but the byte-level select degenerates to a bitwise blend; we
  state the spec only for the constant-time-clean case
  `mask ∈ {0x00, 0xFF}` (this is the only call pattern in Decaps).

  ### `bytes_to_u16_le_into` / `u16_to_bytes_le_into`

  Direct LE pair roundtrip, corresponding to `Spec.bytesToU16Vec`
  and its inverse.
-/
import Properties.FrodoKEM.Basic.Params
import Properties.FrodoKEM.Basic.Bytes
import Properties.Iterators

open Aeneas Aeneas.Std Result
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/- ## `ct_equal_u16` -/

private lemma U16.eq_xor (x y : Std.U16) : x ^^^ y = 0#u16 ↔ x = y := by bv_tac 16

private lemma U16.eq_or (x y : Std.U16) :
    (x ||| y = 0#u16) = (x = 0#u16 ∧ y = 0#u16) := by bv_tac 16

/-- Generalised loop spec for `ct_equal_u16_loop`: for any starting
`diff` and position `iter.start`, the loop accumulates the XOR of all
remaining pairs into `diff`.  The invariant is the iff
`diff = 0 ↔ ∀ j < iter.start, a.val[j] = b.val[j]`. -/
private theorem ct_equal_u16_loop.spec_gen
    (a b : Slice Std.U16) (diff : Std.U16)
    (h_len : a.length = b.length)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = a.length)
    (h_inv : diff = 0#u16 ↔ ∀ j, (hj : j < iter.start.val) →
        a.val[j]'(by grind) = b.val[j]'(by grind)) :
    frodokem.ct_equal_u16_loop iter a b diff
      ⦃ res =>
          res = 0#u16 ↔ ∀ j, (hj : j < a.length) →
            a.val[j]'(by grind) = b.val[j]'(by grind) ⦄ := by
  unfold frodokem.ct_equal_u16_loop
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _i, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, h_i1 ⟩
    step as ⟨ i2, h_i2 ⟩
    step as ⟨ i3, h_i3 ⟩
    step as ⟨ diff1, h_diff1 ⟩
    have h_inv' : diff1 = 0#u16 ↔ ∀ j, (hj : j < iter.start.val + 1) →
        a.val[j]'(by grind) = b.val[j]'(by grind) := by
      rw [show diff1 = diff ||| (i1 ^^^ i2) by bv_tac 16]
      constructor
      · rw [U16.eq_or, U16.eq_xor]; grind
      · grind
    exact ct_equal_u16_loop.spec_gen a b diff1 h_len iter1
      (by rw [hstart', hend']; scalar_tac)
      (by rw [hend']; exact h_iter_end)
      ⟨fun hdiff j hj => (h_inv'.mp hdiff) j (by rw [hstart'] at hj; exact hj),
       fun hall => h_inv'.mpr fun j hj =>
         hall j (by rw [hstart']; scalar_tac)⟩
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    constructor
    · intro hdiff j hj
      exact (h_inv.mp hdiff) j (by scalar_tac)
    · intro hall
      exact h_inv.mpr (fun j hj => hall j (by scalar_tac))
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `ct_equal_u16_loop`** — entry version with `diff = 0`. -/
@[step]
theorem ct_equal_u16_loop.spec
    (a b : Slice Std.U16) (h_len : a.length = b.length) :
    frodokem.ct_equal_u16_loop
        { start := 0#usize, «end» := a.len } a b 0#u16
      ⦃ res => res = 0#u16 ↔ a = b ⦄ := by
  apply WP.spec_mono
  · exact ct_equal_u16_loop.spec_gen a b 0#u16 h_len
      { start := 0#usize, «end» := a.len } (by simp) rfl
      (by simp)
  · intro res h_iff
    constructor
    · intro hall
      apply Subtype.ext
      apply List.ext_getElem (by simp_all)
      intro i h1 _
      exact h_iff.mp hall i (by simp_all)
    · intro h_eq
      exact h_iff.mpr (fun j _ => by simp_all)

open Classical in
/-- **Spec for `ct_equal_u16`** — constant-time equality on slices of `U16`.

Result is `0xFF` iff `a = b`, else `0x00`. -/
@[step]
theorem ct_equal_u16.spec
    (a b : Slice Std.U16)
    (h_len : a.length = b.length) :
    frodokem.ct_equal_u16 a b
      ⦃ r => r = (if a = b then 0xFF#u8 else 0x00#u8) ⦄ := by
  unfold frodokem.ct_equal_u16
  have h_eq : Slice.len a = Slice.len b := by unfold Slice.len; congr 1
  step  -- massert
  step as ⟨ diff, h_diff ⟩
  step as ⟨ i1, h_i1 ⟩
  step as ⟨ i2, h_i2 ⟩
  step as ⟨ i3, h_i3 ⟩
  by_cases hab : a = b
  · simp only [hab, ite_true]
    have hdiff : diff = 0#u16 := h_diff.mpr hab
    subst hdiff; subst h_i1; subst h_i2
    have h_cast_bv : (UScalar.cast UScalarTy.U8 i3).bv = i3.bv.zeroExtend 8 := rfl
    simp only [UScalar.eq_equiv_bv_eq, h_cast_bv]
    bv_tac 32
  · simp only [hab, ite_false]
    have hdiff : diff ≠ 0#u16 := fun h => hab (h_diff.mp h)
    subst h_i1; subst h_i2
    have h_cast_bv : (UScalar.cast UScalarTy.U8 i3).bv = i3.bv.zeroExtend 8 := rfl
    simp only [UScalar.eq_equiv_bv_eq, h_cast_bv]
    bv_tac 32

/- ## `ct_select_bytes` -/

/-- Per-cell semantics of `ct_select_bytes`'s loop body. -/
private def ctSelectByte (mask nmask a b : Std.U8) : Std.U8 :=
  (a &&& mask) ||| (b &&& nmask)

private lemma ctSelectByte_collapse (mask : Std.U8)
    (hmask : mask = 0x00#u8 ∨ mask = 0xFF#u8)
    (a b : Std.U8) :
    ctSelectByte mask (~~~ mask) a b = (if mask = 0xFF#u8 then a else b) := by
  rcases hmask with rfl | rfl
  · simp [ctSelectByte]; bv_tac 8
  · simp [ctSelectByte]; bv_tac 8

/-- Generalised loop spec for `ct_select_bytes_loop` — accumulator on
`dst` with per-cell predicate `dst[k] = ctSelectByte mask nmask a[k] b[k]`
for visited cells and `dst[k] = dst0[k]` for the rest. -/
private theorem ct_select_bytes_loop.spec_gen
    (dst dst0 a b : Slice Std.U8) (mask nmask : Std.U8)
    (h_da : dst.length = a.length) (h_db : dst.length = b.length)
    (h_dd0 : dst.length = dst0.length)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = dst.length)
    (h_done : ∀ j, (hj : j < iter.start.val) →
        dst.val[j]'(by grind) = ctSelectByte mask nmask
          (a.val[j]'(by grind)) (b.val[j]'(by grind)))
    (h_rest : ∀ j, (hj : iter.start.val ≤ j ∧ j < dst.length) →
        dst.val[j]'(by grind) = dst0.val[j]'(by grind)) :
    frodokem.ct_select_bytes_loop iter dst a b mask nmask
      ⦃ res =>
          ∃ (h_len : res.length = dst0.length),
          ∀ j, (hj : j < res.length) →
            res.val[j]'(by grind) = ctSelectByte mask nmask
              (a.val[j]'(by grind)) (b.val[j]'(by grind)) ⦄ := by
  unfold frodokem.ct_select_bytes_loop
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _i, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, h_i1 ⟩
    step as ⟨ i2, h_i2 ⟩
    step as ⟨ i3, h_i3 ⟩
    step as ⟨ i4, h_i4 ⟩
    step as ⟨ i5, h_i5 ⟩
    step as ⟨ s, h_s ⟩
    have h_s_len : s.length = dst.length := by grind
    have h_done' : ∀ j, (hj : j < iter.start.val + 1) →
        s.val[j]'(by grind) = ctSelectByte mask nmask
          (a.val[j]'(by grind)) (b.val[j]'(by grind)) := by
      intro j hj
      by_cases hji : j = iter.start.val
      · have h_or := h_rest iter.start.val ⟨le_refl _, by scalar_tac⟩
        subst hji
        grind [ctSelectByte]
      · have hj' : j < iter.start.val := by scalar_tac
        have := h_done j hj'
        grind [ctSelectByte]
    have h_rest' : ∀ j, (hj : iter.start.val + 1 ≤ j ∧ j < dst.length) →
        s.val[j]'(by grind) = dst0.val[j]'(by grind) := by
      intro j hj
      have := h_rest j ⟨by scalar_tac, hj.2⟩
      grind
    exact ct_select_bytes_loop.spec_gen s dst0 a b mask nmask
      (by grind) (by grind) (by grind) iter1
      (by rw [hstart', hend']; scalar_tac)
      (by rw [hend']; grind)
      (fun j hj => h_done' j (by rw [hstart'] at hj; exact hj))
      (fun j hj => h_rest' j ⟨by rw [hstart'] at hj; exact hj.1,
                              by rw [h_s_len] at hj; exact hj.2⟩)
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨h_dd0, fun j hj => h_done j (by scalar_tac)⟩
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `ct_select_bytes_loop`** — entry version. -/
@[step]
theorem ct_select_bytes_loop.spec
    (dst a b : Slice Std.U8) (mask nmask : Std.U8)
    (h_da : dst.length = a.length) (h_db : dst.length = b.length) :
    frodokem.ct_select_bytes_loop
        { start := 0#usize, «end» := dst.len } dst a b mask nmask
      ⦃ res =>
          ∃ (h_len : res.length = dst.length),
          ∀ j, (hj : j < res.length) →
            res.val[j]'(by grind) = ctSelectByte mask nmask
              (a.val[j]'(by grind)) (b.val[j]'(by grind)) ⦄ := by
  exact ct_select_bytes_loop.spec_gen dst dst a b mask nmask
    h_da h_db rfl
    { start := 0#usize, «end» := dst.len }
    (by simp) rfl
    (fun j hj => by simp at hj)
    (fun j _ => rfl)

/-- **Spec for `ct_select_bytes`** — constant-time byte-wise select. -/
@[step]
theorem ct_select_bytes.spec
    (dst a b : Slice Std.U8) (mask : Std.U8)
    (h_da : dst.length = a.length)
    (h_db : dst.length = b.length)
    (h_mask : mask = 0x00#u8 ∨ mask = 0xFF#u8) :
    frodokem.ct_select_bytes dst a b mask
      ⦃ dst' =>
          dst'.length = dst.length ∧
          dst'.val = (if mask = 0xFF#u8 then a.val else b.val) ⦄ := by
  unfold frodokem.ct_select_bytes
  have h_eq1 : Slice.len dst = Slice.len a := by unfold Slice.len; congr 1
  have h_eq2 : Slice.len dst = Slice.len b := by unfold Slice.len; congr 1
  step  -- massert 1
  step  -- massert 2
  step as ⟨ nmask, h_nmask ⟩
  step as ⟨ res, h_len, h_all ⟩
  refine ⟨h_len, ?_⟩
  have h_nmask' : nmask = ~~~ mask := h_nmask
  apply List.ext_getElem
  · simp_all
    rcases h_mask with rfl | rfl
    · simp_all; grind
    · simp_all
  intro i h1 h2
  have hi_dst : i < dst.length := by simp_all
  have hi_a : i < a.length := by grind
  have hi_b : i < b.length := by grind
  rw [h_all i (by simp_all), h_nmask', ctSelectByte_collapse mask h_mask]
  rcases h_mask with rfl | rfl <;> simp

/- ## LE byte ↔ u16 conversions

Adapted from Son's Add/Sub pattern: a private `spec_gen` lemma
carrying the loop invariant (rows below `iter.start` are filled
according to the LE pair formula; rows at/above `iter.start` retain
`dst0`), then a leaf `@[step]` wrapper instantiating the entry
iterator. The Aeneas-stdlib bridge `U16_from_le_bytes_pair_val` (in
`Basic/Bytes.lean`) reduces the per-cell BitVec post to the pure Nat
form `lo.val + 256 * hi.val`. -/

private theorem bytes_to_u16_le_into_loop.spec_gen
    (dst dst0 : Slice Std.U16) (src : Slice Std.U8)
    (h_dst0 : dst.length = dst0.length)
    (h_src : src.length = 2 * dst.length)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = dst.length)
    (h_done : ∀ j (hj : j < iter.start.val),
      (dst[j]'(by scalar_tac)).val =
        (src[2*j]'(by scalar_tac)).val +
        256 * (src[2*j+1]'(by scalar_tac)).val)
    (h_rest : ∀ j (hj : iter.start.val ≤ j ∧ j < dst.length),
      dst[j]'hj.2 = dst0[j]'(by scalar_tac)) :
    frodokem.bytes_to_u16_le_into_loop iter dst src
      ⦃ res =>
          ∃ h_len : res.length = dst0.length,
          ∀ j (hj : j < res.length),
            (res[j]'hj).val =
              (src[2*j]'(by scalar_tac)).val +
              256 * (src[2*j+1]'(by scalar_tac)).val ⦄ := by
  unfold frodokem.bytes_to_u16_le_into_loop
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _i, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, h_i1 ⟩         -- 2 * i
    step as ⟨ i2, h_i2 ⟩         -- src[i1]
    step as ⟨ i3, h_i3 ⟩         -- i1 + 1
    step as ⟨ i4, h_i4 ⟩         -- src[i3]
    step as ⟨ i5, h_i5_val ⟩     -- u16 from le bytes [i2, i4]
    step as ⟨ s, h_s ⟩            -- dst[i] ← i5
    have h_s_len : s.length = dst.length := by grind
    have h_done' : ∀ j (hj : j < iter.start.val + 1),
        (s[j]'(by grind)).val =
          (src[2*j]'(by scalar_tac)).val +
          256 * (src[2*j+1]'(by scalar_tac)).val := by
      intro j hj
      by_cases hji : j = iter.start.val
      · -- new cell: dst[iter.start] gets i5, identified via the bridge
        have h_i5_eq : i5.val = (core.num.U16.from_le_bytes
                  (Array.make 2#usize [i2, i4])).val := by
          show i5.bv.toNat = _; rw [h_i5_val]; rfl
        have h_i5_form : i5.val = i2.val + 256 * i4.val := by
          rw [h_i5_eq, U16_from_le_bytes_pair_val]
        have h_i1_eq : i1.val = 2 * j := by scalar_tac
        have h_i3_eq : i3.val = 2 * j + 1 := by scalar_tac
        have h_i2_eq : i2 = src[2*j]'(by scalar_tac) := by have := h_i2; grind
        have h_i4_eq : i4 = src[2*j+1]'(by scalar_tac) := by have := h_i4; grind
        subst hji
        have := h_s; grind
      · have hj' : j < iter.start.val := by scalar_tac
        have := h_done j hj'
        have hs_j : s.val[j]'(by grind) = dst.val[j]'(by grind) := by
          have := h_s; grind
        grind
    have h_rest' : ∀ j (hj : iter.start.val + 1 ≤ j ∧ j < dst.length),
        s[j]'(by grind) = dst0[j]'(by scalar_tac) := by
      intro j hj
      have hs_j : s.val[j]'(by grind) = dst.val[j]'(by grind) := by
        have := h_s; grind
      have := h_rest j ⟨by scalar_tac, hj.2⟩
      grind
    exact bytes_to_u16_le_into_loop.spec_gen s dst0 src
      (by rw [h_s_len]; exact h_dst0)
      (by rw [h_s_len]; exact h_src)
      iter1 (by rw [hstart', hend']; scalar_tac)
      (by rw [hend', h_s_len]; exact h_iter_end)
      (fun j hj => h_done' j (by rw [hstart'] at hj; exact hj))
      (fun j hj => h_rest' j ⟨by rw [hstart'] at hj; exact hj.1,
                              by rw [h_s_len] at hj; exact hj.2⟩)
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨h_dst0, fun j hj => h_done j (by scalar_tac)⟩
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `bytes_to_u16_le_into_loop`** — leaf wrapper around
`spec_gen` for entry iterator `[0, dst.length)`. -/
@[step]
theorem bytes_to_u16_le_into_loop.spec
    (dst : Slice Std.U16) (src : Slice Std.U8)
    (h_src : src.length = 2 * dst.length) :
    frodokem.bytes_to_u16_le_into_loop
        { start := 0#usize, «end» := dst.len } dst src
      ⦃ res =>
          ∃ h_len : res.length = dst.length,
          ∀ j (hj : j < res.length),
            (res[j]'hj).val =
              (src[2*j]'(by scalar_tac)).val +
              256 * (src[2*j+1]'(by scalar_tac)).val ⦄ := by
  exact bytes_to_u16_le_into_loop.spec_gen dst dst src rfl h_src
    { start := 0#usize, «end» := dst.len } (by simp) rfl
    (fun j hj => by simp at hj) (fun j _ => rfl)

/-- **Spec for `bytes_to_u16_le_into`** — little-endian u16 view.

Preconditions: `src.length = 2 * dst.length`.

Postcondition: for every `i < dst.length`,
`dst'[i].val = src[2i].val + 256 * src[2i+1].val`. -/
@[step]
theorem bytes_to_u16_le_into.spec
    (dst : Slice Std.U16) (src : Slice Std.U8)
    (h_len : src.length = 2 * dst.length) :
    frodokem.bytes_to_u16_le_into dst src
      ⦃ dst' =>
          ∃ (h_len_dst : dst'.length = dst.length),
          ∀ i : ℕ, (hi : i < dst'.length) →
            (dst'.val[i]).val =
              (src.val[2*i]'(by scalar_tac)).val +
              256 * (src.val[2*i+1]'(by scalar_tac)).val ⦄ := by
  unfold frodokem.bytes_to_u16_le_into
  step as ⟨ right_val, h_rv ⟩  -- 2#usize * dst.len
  have h_eq : Slice.len src = right_val := by
    apply UScalar.eq_of_val_eq
    rw [h_rv]; show src.length = 2 * dst.length; exact h_len
  step  -- massert
  step*

private theorem u16_to_bytes_le_into_loop.spec_gen
    (dst dst0 : Slice Std.U8) (src : Slice Std.U16)
    (h_dst0 : dst.length = dst0.length)
    (h_dst_len : dst.length = 2 * src.length)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = src.length)
    (h_done : ∀ j (hj : j < iter.start.val),
      (dst[2*j]'(by scalar_tac)).val = (src[j]'(by scalar_tac)).val % 256 ∧
      (dst[2*j+1]'(by scalar_tac)).val = (src[j]'(by scalar_tac)).val / 256)
    (h_rest_above : ∀ k (hk : 2 * iter.start.val ≤ k ∧ k < dst.length),
      dst[k]'hk.2 = dst0[k]'(by scalar_tac)) :
    frodokem.u16_to_bytes_le_into_loop iter dst src
      ⦃ res =>
          ∃ h_len : res.length = dst0.length,
          ∀ j (hj : j < src.length),
            (res[2*j]'(by scalar_tac)).val = (src[j]'hj).val % 256 ∧
            (res[2*j+1]'(by scalar_tac)).val = (src[j]'hj).val / 256 ⦄ := by
  unfold frodokem.u16_to_bytes_le_into_loop
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _i, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, h_i1 ⟩          -- src[i]
    step as ⟨ b, h_b ⟩            -- to_le_bytes
    step as ⟨ i2, h_i2 ⟩          -- b[0]
    step as ⟨ i3, h_i3 ⟩          -- 2 * i
    step as ⟨ dst1, h_dst1 ⟩      -- dst[i3] ← i2
    step as ⟨ i4, h_i4 ⟩          -- b[1]
    step as ⟨ i5, h_i5 ⟩          -- i3 + 1
    step as ⟨ s, h_s ⟩             -- dst1[i5] ← i4
    have h_dst1_len : dst1.length = dst.length := by grind
    have h_s_len : s.length = dst.length := by grind
    have h_i2_val : i2.val = (src[iter.start.val]'(by scalar_tac)).val % 256 := by
      have := U16_to_le_bytes_lo_val i1 b h_b
      grind
    have h_i4_val : i4.val = (src[iter.start.val]'(by scalar_tac)).val / 256 := by
      have := U16_to_le_bytes_hi_val i1 b h_b
      grind
    have h_done' : ∀ j (hj : j < iter.start.val + 1),
        (s[2*j]'(by scalar_tac)).val = (src[j]'(by scalar_tac)).val % 256 ∧
        (s[2*j+1]'(by scalar_tac)).val = (src[j]'(by scalar_tac)).val / 256 := by
      intro j hj
      by_cases hji : j = iter.start.val
      · -- new cells: dst[2*iter.start] = i2, dst[2*iter.start+1] = i4
        have h_s_2j : s.val[2*j]'(by scalar_tac) = i2 := by
          have h_dst1_at : dst1.val[2*j]'(by scalar_tac) = i2 := by
            have := h_dst1; grind
          have := h_s; grind
        have h_s_2j1 : s.val[2*j+1]'(by scalar_tac) = i4 := by
          have := h_s; grind
        have h_i2_eq : i2.val = (src[j]'(by scalar_tac)).val % 256 := by
          have := h_i2_val; grind
        have h_i4_eq : i4.val = (src[j]'(by scalar_tac)).val / 256 := by
          have := h_i4_val; grind
        subst hji
        refine ⟨?_, ?_⟩
        · grind
        · grind
      · have hj' : j < iter.start.val := by scalar_tac
        have h_indices_lt : 2*j+1 < 2 * iter.start.val := by scalar_tac
        have hs_2j : s.val[2*j]'(by grind) = dst.val[2*j]'(by grind) := by
          have := h_s; have := h_dst1; grind
        have hs_2j1 : s.val[2*j+1]'(by grind) = dst.val[2*j+1]'(by grind) := by
          have := h_s; have := h_dst1; grind
        have := h_done j hj'
        refine ⟨?_, ?_⟩
        · show (s.val[2*j]'(by grind)).val = _; rw [hs_2j]; exact this.1
        · show (s.val[2*j+1]'(by grind)).val = _; rw [hs_2j1]; exact this.2
    have h_rest_above' : ∀ k (hk : 2 * (iter.start.val + 1) ≤ k ∧ k < dst.length),
        s[k]'(by grind) = dst0[k]'(by scalar_tac) := by
      intro k hk
      have hs_k : s.val[k]'(by grind) = dst.val[k]'(by grind) := by
        have h_k_ne_2i : k ≠ 2 * iter.start.val := by scalar_tac
        have h_k_ne_2i1 : k ≠ 2 * iter.start.val + 1 := by scalar_tac
        have := h_s; have := h_dst1; grind
      have := h_rest_above k ⟨by scalar_tac, hk.2⟩
      grind
    exact u16_to_bytes_le_into_loop.spec_gen s dst0 src
      (by rw [h_s_len]; exact h_dst0)
      (by rw [h_s_len]; exact h_dst_len)
      iter1 (by rw [hstart', hend']; scalar_tac)
      (by rw [hend']; exact h_iter_end)
      (fun j hj => h_done' j (by rw [hstart'] at hj; exact hj))
      (fun k hk => h_rest_above' k ⟨by rw [hstart'] at hk; scalar_tac,
                                     by rw [h_s_len] at hk; exact hk.2⟩)
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨h_dst0, fun j hj => h_done j (by scalar_tac)⟩
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `u16_to_bytes_le_into_loop`** — leaf wrapper. -/
@[step]
theorem u16_to_bytes_le_into_loop.spec
    (dst : Slice Std.U8) (src : Slice Std.U16)
    (h_dst_len : dst.length = 2 * src.length) :
    frodokem.u16_to_bytes_le_into_loop
        { start := 0#usize, «end» := src.len } dst src
      ⦃ res =>
          ∃ h_len : res.length = dst.length,
          ∀ j (hj : j < src.length),
            (res[2*j]'(by scalar_tac)).val = (src[j]'hj).val % 256 ∧
            (res[2*j+1]'(by scalar_tac)).val = (src[j]'hj).val / 256 ⦄ := by
  exact u16_to_bytes_le_into_loop.spec_gen dst dst src rfl h_dst_len
    { start := 0#usize, «end» := src.len } (by simp) rfl
    (fun j hj => by simp at hj) (fun k _ => rfl)

/-- **Spec for `bytes_to_u16_le`** — allocating wrapper around
`bytes_to_u16_le_into`.

Allocates a fresh `Vec U16` of length `src.length / 2` and parses
LE pairs into it.  Used in the decaps decryption block to
materialise
the secret matrix `S` from its serialised byte form.

Preconditions: `src.length` is even (else `massert` traps).

Postcondition: the result has length `src.length / 2` and each cell
holds the LE16 of the corresponding byte pair. -/
@[step]
theorem bytes_to_u16_le.spec
    (src : Slice Std.U8)
    (h_even : src.length % 2 = 0) :
    frodokem.bytes_to_u16_le src
      ⦃ dst' =>
          ∃ (h_len_dst : dst'.val.length = src.length / 2),
          ∀ i : ℕ, (hi : i < dst'.val.length) →
            (dst'.val[i]).val =
              (src.val[2*i]'(by scalar_tac)).val +
              256 * (src.val[2*i+1]'(by scalar_tac)).val ⦄ := by
  unfold frodokem.bytes_to_u16_le
  step as ⟨ rem, h_rem ⟩          -- src.len % 2
  have h_rem_zero : rem = 0#usize := by
    apply UScalar.eq_of_val_eq
    show rem.val = 0; rw [h_rem]; exact h_even
  step                              -- massert (rem = 0)
  step as ⟨ n, h_n ⟩               -- src.len / 2
  step as ⟨ v, h_v_val, h_v_len ⟩  -- alloc.vec.from_elem
  simp only [alloc.vec.Vec.deref_mut, lift]
  step*

/-- **Spec for `u16_to_bytes_le_into`** — little-endian byte flatten.

Postcondition: for every `i < src.length`,
`dst'[2i] = (src[i] & 0xFF)` and `dst'[2i+1] = (src[i] >> 8)`. -/
@[step]
theorem u16_to_bytes_le_into.spec
    (dst : Slice Std.U8) (src : Slice Std.U16)
    (h_len : dst.length = 2 * src.length) :
    frodokem.u16_to_bytes_le_into dst src
      ⦃ dst' =>
          ∃ (h_len_dst : dst'.length = dst.length),
          ∀ i : ℕ, (h : i < src.length) →
            (dst'.val[2*i]'(by scalar_tac)).val =
              (src.val[i]).val % 256 ∧
            (dst'.val[2*i+1]'(by scalar_tac)).val =
              (src.val[i]).val / 256 ⦄ := by
  unfold frodokem.u16_to_bytes_le_into
  step as ⟨ right_val, h_rv ⟩  -- 2#usize * src.len
  have h_eq : Slice.len dst = right_val := by
    apply UScalar.eq_of_val_eq
    rw [h_rv]; show dst.length = 2 * src.length; exact h_len
  step  -- massert
  step as ⟨ dst', h_dst'_len, h_dst'_post ⟩
  refine ⟨h_dst'_len, ?_⟩
  intro i hi
  exact h_dst'_post i hi

end Properties.FrodoKEM
