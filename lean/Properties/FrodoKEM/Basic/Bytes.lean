/-
  FrodoKEM byte bridges and small loop helpers — sub-file of
  `Properties/FrodoKEM/Basic`.

  Carries:
  * `arrayToSpecBytes` / `sliceToSpecBytes` / `sliceWindowToSpecBytes`
    — byte conversions between Aeneas `Array U8 n#usize` / `Slice U8`
    and `Spec.𝔹 n`.
  * `bytesToU16LE_get` / `u16LEToBytes_get` — pointwise specifications
    for FrodoKEM's `bytes_to_u16_le_into` / `u16_to_bytes_le_into` byte
    swaps.
  * `Vector_get_ofFn` and `List.forIn'_id_invariant{,_indexed}` —
    generic loop helpers kept locally for a self-contained proof.

  Imports no Mathlib — keep it that way so consumers that only need byte
  bridges don't pay the ZMod load cost.
-/
import Code
import Spec.FrodoKEM.Spec
import Properties.SliceToSpec

open Aeneas Aeneas.Std Result
open scoped Spec.Notations
open Aeneas.Notations.SRRange

namespace Properties.FrodoKEM

open Spec
open Spec.FrodoKEM
open frodokem

/-! ## `arrayToSpecBytes` / `sliceToSpecBytes`

Self-contained byte conversion definitions for FrodoKEM. -/

-- Byte bridges are now in `Properties.SliceToSpec` (imported above).
-- (Resolves FEED FRODOKEM-0002.)
open Properties

/- ── Recovered bridge lemmas (forward-ported from Lean 4.30 finished proofs) ── -/

/-- Proof-irrelevance for `Slice.toSpec`: changing the length parameter
(and proof) when `n = m` gives the same underlying array. -/
theorem _root_.Aeneas.Std.Slice.toSpec_cast_eq
    (s : Slice U8) (n m : ℕ) (hn : s.length = n) (hm : s.length = m)
    (h_eq : n = m) :
    (s.toSpec n hn).cast h_eq = s.toSpec m hm := by
  apply Vector.ext; intro i hi
  simp [Slice.toSpec, sliceToSpecBytes, Vector.getElem_cast, Vector.getElem_ofFn]

/-- `Spec.slice` commutes with `Vector.cast`: slicing a cast vector
equals casting the slice (with adjusted bound proof). -/
theorem _root_.Spec.slice_cast {α : Type*} {n m : ℕ} (v : Vector α n)
    (h : n = m) (off len : ℕ) (h₁ : off + len ≤ n) :
    Spec.slice (v.cast h) off len (by omega) =
      (Spec.slice v off len h₁).cast (by omega) := by
  apply Vector.ext; intro i hi
  simp [Spec.slice, Vector.getElem_cast, Vector.getElem_ofFn]

/-- SHAKE output dimension normalization at the Vector level.
Given `s.toSpec n hn = Vector.cast h (SHAKE sl input bits)`, and `n = m`,
produces `s.toSpec m hm = Vector.cast h' (SHAKE sl input bits)`.

This avoids the `Fin`-domain mismatch that `rw` hits when the `toSpec` proof
argument depends on the dimension being rewritten. -/
theorem _root_.Aeneas.Std.Slice.toSpec_recast
    (s : Aeneas.Std.Slice U8) {n m k : ℕ}
    (hn : s.length = n) (hm : s.length = m) (h_nm : n = m)
    {v : Vector (BitVec 8) k} (h_cast : k = n)
    (h_eq : s.toSpec n hn = v.cast h_cast) :
    s.toSpec m hm = v.cast (by omega) := by
  have := Slice.toSpec_cast_eq s n m hn hm h_nm
  rw [← this, h_eq]; simp [Vector.cast_cast]

/-- Two `Slice.toSpec` calls at propositionally-equal dimensions produce
the same underlying array. This sidesteps the `Fin`-domain mismatch that
blocks `rw` / `exact` when the proof argument to `toSpec` depends on the
dimension parameter. -/
theorem _root_.Aeneas.Std.Slice.toSpec_toArray_eq
    (s : Aeneas.Std.Slice U8) (n m : ℕ) (hn : s.length = n) (hm : s.length = m)
    (h_nm : n = m) :
    (s.toSpec n hn).toArray = (s.toSpec m hm).toArray := by
  have := Slice.toSpec_cast_eq s n m hn hm h_nm
  rw [← this]; simp [Vector.toArray_cast]

/-- Two `Vector.cast ⋯ (SHAKE sl input bits)` calls with propositionally-equal
input and bit-length index into the same element at every position. This is
the element-level bridge for SHAKE dimension normalization: instead of
rewriting under dependent types (which hits the Fin-domain motive error),
we compare at a single index. -/
theorem _root_.Spec.FrodoKEM.SHAKE_getElem_cast_eq
    {sl : Spec.FrodoKEM.SecurityLevel}
    {n₁ n₂ m₁ m₂ : ℕ}
    {input₁ : 𝔹 n₁} {input₂ : 𝔹 n₂}
    (hn : n₁ = n₂) (hm : m₁ = m₂)
    (h_in : input₁.toArray = input₂.toArray)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {hc₁ : k₁ < m₁ / 8} {hc₂ : k₂ < m₂ / 8} :
    (Spec.FrodoKEM.SHAKE sl input₁ m₁)[k₁] =
    (Spec.FrodoKEM.SHAKE sl input₂ m₂)[k₂] := by
  subst hn; subst hm; subst hk
  have := Vector.toArray_inj.mp h_in
  subst this; rfl

/-- `Sample sl (slice (Vector.cast h (SHAKE ...)) off len _)` is invariant
under propositional changes to the SHAKE dimensions and input.
The `Vector.cast` maps `𝔹 (m/8)` to `𝔹 t`, so the slice operates on length `t`. -/
theorem _root_.Spec.FrodoKEM.Sample_slice_SHAKE_cast_eq
    {sl : Spec.FrodoKEM.SecurityLevel}
    {n₁ n₂ m₁ m₂ t₁ t₂ : ℕ}
    {input₁ : 𝔹 n₁} {input₂ : 𝔹 n₂}
    (hn : n₁ = n₂) (hm : m₁ = m₂)
    (h_in : input₁.toArray = input₂.toArray)
    {off : ℕ}
    {hv₁ : m₁ / 8 = t₁} {hv₂ : m₂ / 8 = t₂}
    {hc₁ : off + 2 ≤ t₁} {hc₂ : off + 2 ≤ t₂} :
    Spec.FrodoKEM.Sample sl
      (Spec.slice (Vector.cast hv₁ (Spec.FrodoKEM.SHAKE sl input₁ m₁)) off 2 hc₁) =
    Spec.FrodoKEM.Sample sl
      (Spec.slice (Vector.cast hv₂ (Spec.FrodoKEM.SHAKE sl input₂ m₂)) off 2 hc₂) := by
  subst hn; subst hm
  have h_t : t₁ = t₂ := by rw [← hv₁, ← hv₂]
  subst h_t
  have := Vector.toArray_inj.mp h_in
  subst this; rfl

/-- Window + drop decomposition: if the first `n1` bytes of `s` (via
`toSpecWindow`) equal `a`, and the remaining bytes equal `b.val`,
then `s.toSpec = (a ‖ b.toSpec).cast(...)`.

Used in Encaps FC composition to decompose `rest2.toSpec` into
`Pack(C) ‖ salt.toSpec`. -/
theorem _root_.Aeneas.Std.Slice.toSpec_of_window_and_drop
    {s : Slice U8} {b : Slice U8} {n1 n2 : ℕ}
    (h_s : s.length = n1 + n2) (h_b : b.length = n2)
    (a : 𝔹 n1)
    (h_window : s.toSpecWindow 0 n1 (by omega) = a)
    (h_drop : List.drop n1 s.val = b.val) :
    s.toSpec (n1 + n2) h_s = (a ‖ b.toSpec n2 h_b).cast rfl := by
  /- Strategy: both sides are Vector Byte (n1 + n2). Use Vector.toArray_inj
     to reduce to Array equality, then ext at the Array level. -/
  rw [Vector.cast_rfl]
  apply Vector.ext; intro i hi
  simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn,
    Slice.toSpecWindow, sliceWindowToSpecBytes, Nat.zero_add] at h_window ⊢
  /- The ‖ is Vector.append. Unfold it to get at the Array representation -/
  show (s.val[i]'(by agrind)).bv =
    (a ++ (Vector.ofFn fun (j : Fin n2) => (b.val[j.val]'(by agrind)).bv))[i]
  rw [Vector.getElem_append]
  split
  · -- i < n1: use h_window
    rename_i h_lt
    /- h_window : Vector.ofFn (fun i => (s.val[i]).bv) = a
       Need: (s.val[i]).bv = a[i] -/
    have : a[i] = (Vector.ofFn (n := n1) fun (j : Fin n1) => (s.val[j.val]'(by agrind)).bv)[i] := by
      rw [h_window]
    rw [this, Vector.getElem_ofFn]
  · -- i ≥ n1: use h_drop
    rename_i h_ge
    simp only [Vector.getElem_ofFn]
    show (s.val[i]'(by agrind)).bv = (b.val[i - n1]'(by agrind)).bv
    congr 1
    rw [show s.val[i] = (List.drop n1 s.val)[i - n1] from by
      rw [List.getElem_drop]; congr 1; omega]
    simp [h_drop]

/- ## FrodoKEM u16-LE byte bridges

`bytes_to_u16_le_into dst src` writes the little-endian byte pairs of
`src` (of length `2*n`) into the `n`-cell `dst` u16 buffer.
`u16_to_bytes_le_into` is its inverse.  Used to flatten the S^T matrix
of u16 secret-key coefficients into the byte secret key (§7.1) and
to re-inflate it on decapsulation.

These are the only byte conversions specific to FrodoKEM; the matrix-
of-coefficients packing (`Pack` / `Unpack`) uses the big-endian
bit-level `bitsToBytesBE` / `bytesToBitsBE` defined in
`Spec/FrodoKEM/Spec.lean` §6.2. -/


/-! ### Concatenation bridge for split_at_mut_back chains

The Aeneas-stdlib `core.slice.Slice.split_at_mut` post gives a
`split_at_mut_back : Slice α × Slice α → Slice α` together with a
witness `↑(split_at_mut_back (a, b)) = ↑a ++ ↑b`.  Lifting that to
the spec-bit representation yields the canonical concatenation
bridge used in every top-level FC composition (KeyGen, Encaps,
Decaps): the reconstructed buffer's `.toSpec` is the concatenation
of the two halves' `.toSpec`s, up to a length cast.

Same shape as `sliceToSpecBytes_append2_toArray` in
`Shake/SharedSecret.lean`, but lifted to `Vector` form (not just
`.toArray`) for direct rewriting inside `KeyGen.lean`'s FC equation. -/

private theorem sliceToSpecBytes_concat_toArray
    {s a b : Slice U8} {n_a n_b : ℕ}
    (h_a : a.length = n_a) (h_b : b.length = n_b)
    (h_concat : s.val = a.val ++ b.val)
    {n : ℕ} (h_n : s.length = n) (h_sum : n = n_a + n_b) :
    (sliceToSpecBytes s n h_n).toArray =
      (sliceToSpecBytes a n_a h_a ‖ sliceToSpecBytes b n_b h_b).toArray := by
  subst h_sum
  apply Array.toList_inj.mp
  show (Vector.ofFn _).toArray.toList = _
  rw [show ((sliceToSpecBytes a n_a h_a) ‖ sliceToSpecBytes b n_b h_b).toArray =
           (sliceToSpecBytes a n_a h_a).toArray ++ (sliceToSpecBytes b n_b h_b).toArray
         from rfl]
  rw [Array.toList_append]
  simp only [sliceToSpecBytes, Vector.toArray_ofFn, Array.toList_ofFn]
  -- Goal: List.ofFn (s, n_a+n_b) = List.ofFn (a, n_a) ++ List.ofFn (b, n_b)
  -- Split via h_concat: s.val[i] = (a.val ++ b.val)[i]
  apply List.ext_getElem
  · simp
  · intro i hi_lhs hi_rhs
    rw [List.getElem_ofFn]
    have h_s_len : s.val.length = n_a + n_b := by
      rw [show s.val.length = s.length from rfl, h_n]
    have h_a_len : a.val.length = n_a := by
      rw [show a.val.length = a.length from rfl, h_a]
    have hi_n : i < n_a + n_b := by simp at hi_lhs; exact hi_lhs
    show (↑s : List U8)[i].bv = _
    rw [show (↑s : List U8)[i] = (a.val ++ b.val)[i]'(by rw [← h_concat, h_s_len]; exact hi_n)
        from by congr 1]
    by_cases h : i < n_a
    · rw [List.getElem_append_left (by rw [h_a_len]; exact h)]
      rw [List.getElem_append_left (by simp; exact h), List.getElem_ofFn]
    · push Not at h
      rw [List.getElem_append_right (by rw [h_a_len]; exact h)]
      rw [List.getElem_append_right (by simp; exact h), List.getElem_ofFn]
      simp [h_a_len]

/-- Concatenation bridge: if `s.val = a.val ++ b.val` and
`s.length = n_a + n_b`, then `s.toSpec` is the `Vector` concatenation
of `a.toSpec` and `b.toSpec` (cast to the joint length).

Used in `KeyGen.lean`'s FC composition to bridge `split_at_mut_back`
reconstructions to the spec-side `pk = seedA ‖ b` and
`sk = s ‖ pk ‖ encodeSignedMatrix ‖ pkh` concatenations.  Mirrors
Son's `back_chain_2_val` / `back_chain_3_val` helpers in
`FrodoKEM_on_Rust/lean/Properties/KeyGen.lean`. -/
theorem _root_.Aeneas.Std.Slice.toSpec_concat
    {s a b : Slice U8} {n_a n_b : ℕ}
    (h_a : a.length = n_a) (h_b : b.length = n_b)
    (h_concat : s.val = a.val ++ b.val)
    {n : ℕ} (h_n : s.length = n) (h_sum : n = n_a + n_b) :
    s.toSpec n h_n =
      (a.toSpec n_a h_a ‖ b.toSpec n_b h_b).cast h_sum.symm := by
  apply Vector.toArray_inj.mp
  rw [Vector.toArray_cast]
  exact sliceToSpecBytes_concat_toArray h_a h_b h_concat h_n h_sum

/-- 4-way concatenation bridge: if `s.val = a.val ++ b.val ++ c.val ++ d.val`
and `s.length = n_a + n_b + n_c + n_d`, then `s.toSpec` is the (left-
associative) 4-way `Vector` concatenation of the component `toSpec`s
(cast to the joint length).

Derived by composing `Slice.toSpec_concat` three times via intermediate
slices `cd = c ++ d` and `bcd = b ++ (c ++ d)`, then bridging
right-assoc → left-assoc on the result via `Array.append_assoc`.

Used in `KeyGen.lean`'s SK closure (matches spec
`sk := s ‖ pk ‖ encodeSignedMatrix p ST ‖ pkh`) and mirrors Son's
`Slice.toSK_of_four_concat` helper (`FrodoKEM_on_Rust/lean/BridgeLemmas.lean`
L888-957). -/
theorem _root_.Aeneas.Std.Slice.toSpec_concat4
    {s a b c d : Slice U8} {n_a n_b n_c n_d : ℕ}
    (h_a : a.length = n_a) (h_b : b.length = n_b)
    (h_c : c.length = n_c) (h_d : d.length = n_d)
    (h_concat : s.val = a.val ++ b.val ++ c.val ++ d.val)
    {n : ℕ} (h_n : s.length = n) (h_sum : n = n_a + n_b + n_c + n_d) :
    s.toSpec n h_n =
      (a.toSpec n_a h_a ‖ b.toSpec n_b h_b ‖
        c.toSpec n_c h_c ‖ d.toSpec n_d h_d).cast h_sum.symm := by
  have h_total_le : (a.val ++ b.val ++ c.val ++ d.val).length ≤ Usize.max := by
    rw [← h_concat]; exact s.property
  have h_cd_le : (c.val ++ d.val).length ≤ Usize.max := by
    simp only [List.length_append] at h_total_le ⊢; omega
  have h_bcd_le : (b.val ++ (c.val ++ d.val)).length ≤ Usize.max := by
    simp only [List.length_append] at h_total_le ⊢; omega
  let cd : Slice U8 := ⟨c.val ++ d.val, h_cd_le⟩
  let bcd : Slice U8 := ⟨b.val ++ (c.val ++ d.val), h_bcd_le⟩
  have h_cd_len : cd.length = n_c + n_d := by
    show (c.val ++ d.val).length = n_c + n_d
    simp only [List.length_append]
    rw [show (↑c : List U8).length = n_c from h_c,
        show (↑d : List U8).length = n_d from h_d]
  have h_bcd_len : bcd.length = n_b + (n_c + n_d) := by
    show (b.val ++ (c.val ++ d.val)).length = n_b + (n_c + n_d)
    simp only [List.length_append]
    rw [show (↑b : List U8).length = n_b from h_b,
        show (↑c : List U8).length = n_c from h_c,
        show (↑d : List U8).length = n_d from h_d]
  have h_s_concat : s.val = a.val ++ bcd.val := by
    show s.val = a.val ++ (b.val ++ (c.val ++ d.val))
    rw [h_concat, List.append_assoc, List.append_assoc]
  have h_s_step1 : s.toSpec n h_n =
      (a.toSpec n_a h_a ‖ bcd.toSpec (n_b + (n_c + n_d)) h_bcd_len).cast
        (show n_a + (n_b + (n_c + n_d)) = n by omega) :=
    Slice.toSpec_concat h_a h_bcd_len h_s_concat h_n (by omega)
  rw [h_s_step1]
  have h_bcd_concat : bcd.val = b.val ++ cd.val := rfl
  have h_bcd_step :
      bcd.toSpec (n_b + (n_c + n_d)) h_bcd_len =
      (b.toSpec n_b h_b ‖ cd.toSpec (n_c + n_d) h_cd_len).cast rfl :=
    Slice.toSpec_concat h_b h_cd_len h_bcd_concat h_bcd_len rfl
  rw [h_bcd_step]
  have h_cd_concat : cd.val = c.val ++ d.val := rfl
  have h_cd_step :
      cd.toSpec (n_c + n_d) h_cd_len =
      (c.toSpec n_c h_c ‖ d.toSpec n_d h_d).cast rfl :=
    Slice.toSpec_concat h_c h_d h_cd_concat h_cd_len rfl
  rw [h_cd_step]
  apply Vector.toArray_inj.mp
  simp only [Vector.toArray_cast]
  rw [show ((a.toSpec n_a h_a ‖ b.toSpec n_b h_b ‖
             c.toSpec n_c h_c ‖ d.toSpec n_d h_d)).toArray =
          (((a.toSpec n_a h_a).toArray ++ (b.toSpec n_b h_b).toArray) ++
            (c.toSpec n_c h_c).toArray) ++ (d.toSpec n_d h_d).toArray from rfl]
  rw [show ((a.toSpec n_a h_a ‖ ((b.toSpec n_b h_b ‖
             ((c.toSpec n_c h_c ‖ d.toSpec n_d h_d).cast rfl)).cast rfl))).toArray =
          (a.toSpec n_a h_a).toArray ++ ((b.toSpec n_b h_b).toArray ++
            ((c.toSpec n_c h_c).toArray ++ (d.toSpec n_d h_d).toArray)) from rfl]
  rw [Array.append_assoc, Array.append_assoc]

/-- Take bridge: if `sub.val = List.take n_sub s.val` and the lengths align,
then `sub.toSpec` equals `slice (s.toSpec) 0 n_sub`.  Used in
`KeyGen.lean` / `Encaps.lean` to bridge the Rust-side
`randomness_s_post3 : ↑randomness_s = List.take ↑i ↑rnd` chains to the
spec-side `slice (rnd.toSpec) 0 (bytesLensec p.sl)` calls. -/
theorem _root_.Aeneas.Std.Slice.toSpec_eq_slice_take
    {s sub : Slice U8} {n n_sub : ℕ}
    (h_s : s.length = n) (h_sub : sub.length = n_sub)
    (h_take : sub.val = List.take n_sub s.val)
    (h_le : 0 + n_sub ≤ n) :
    sub.toSpec n_sub h_sub = Spec.slice (s.toSpec n h_s) 0 n_sub h_le := by
  apply Vector.ext
  intro i hi
  simp only [sliceToSpecBytes, Vector.getElem_ofFn, Spec.slice, Nat.zero_add]
  show (↑sub : List U8)[i].bv = _
  have h_n_sub : sub.val.length = n_sub := by
    rw [show sub.val.length = sub.length from rfl, h_sub]
  have hi_s : i < s.val.length := by
    rw [show s.val.length = s.length from rfl, h_s]; omega
  rw [show (↑sub : List U8)[i] = (List.take n_sub (↑s : List U8))[i]'(by
        simp [hi_s]; omega) from by congr 1]
  rw [List.getElem_take]

/-- Drop bridge: dual of `toSpec_eq_slice_take`. -/
theorem _root_.Aeneas.Std.Slice.toSpec_eq_slice_drop
    {s sub : Slice U8} {n n_sub off : ℕ}
    (h_s : s.length = n) (h_sub : sub.length = n_sub)
    (h_drop : sub.val = List.drop off s.val)
    (h_le : off + n_sub ≤ n) :
    sub.toSpec n_sub h_sub = Spec.slice (s.toSpec n h_s) off n_sub h_le := by
  apply Vector.ext
  intro i hi
  simp only [sliceToSpecBytes, Vector.getElem_ofFn, Spec.slice]
  show (↑sub : List U8)[i].bv = _
  have h_n_sub : sub.val.length = n_sub := by
    rw [show sub.val.length = sub.length from rfl, h_sub]
  have hi_off : off + i < s.val.length := by
    rw [show s.val.length = s.length from rfl, h_s]; omega
  rw [show (↑sub : List U8)[i] = (List.drop off (↑s : List U8))[i]'(by
        simp; omega) from by congr 1]
  rw [List.getElem_drop]

/-- Take-after-drop bridge for `Slice.toSpec`: if `sub.val = take n_sub
(drop off s.val)` then `sub.toSpec n_sub _ = Spec.slice (s.toSpec n _)
off n_sub _`.

Used in KeyGen FC composition for inner sub-slices like `seed_se` which
arise as a `take` of an earlier `drop` (e.g., `seed_se` is the take of
length `bytesSeedSE p` of the drop of `bytesLensec p` of `rnd`). Direct
analogue of `Slice.toSpec_eq_slice_drop` / `Slice.toSpec_eq_slice_take`,
combining both projections. -/
theorem _root_.Aeneas.Std.Slice.toSpec_eq_slice_take_drop
    {s sub : Slice U8} {n n_sub off : ℕ}
    (h_s : s.length = n) (h_sub : sub.length = n_sub)
    (h_take_drop : sub.val = List.take n_sub (List.drop off s.val))
    (h_le : off + n_sub ≤ n) :
    sub.toSpec n_sub h_sub = Spec.slice (s.toSpec n h_s) off n_sub h_le := by
  apply Vector.ext
  intro i hi
  simp only [sliceToSpecBytes, Vector.getElem_ofFn, Spec.slice]
  have h_n_sub : sub.val.length = n_sub := by
    rw [show sub.val.length = sub.length from rfl, h_sub]
  have hi_sub : i < sub.val.length := by rw [h_n_sub]; exact hi
  have hi_off : off + i < s.val.length := by
    rw [show s.val.length = s.length from rfl, h_s]; omega
  show ((↑sub : List U8)[i]'hi_sub).bv = _
  rw [show (↑sub : List U8)[i]'hi_sub =
        (List.take n_sub (List.drop off (↑s : List U8)))[i]'(by
          rw [List.length_take, List.length_drop]; omega) from by congr 1]
  rw [List.getElem_take, List.getElem_drop]

/-- The byte-array view of `Slice.toSpec` is independent of the length
annotation: if both length proofs witness `s.length = n`, the resulting
arrays agree.  Used in KeyGen.lean's FC composition to bridge between
different but equal length annotations (e.g. `BYTES_SEED_A` vs `seed_a.length`). -/
theorem _root_.Aeneas.Std.Slice.toSpec_toArray_length_irrel
    {s : Slice U8} {n1 n2 : ℕ}
    (h1 : s.length = n1) (h2 : s.length = n2) (hn : n1 = n2) :
    (s.toSpec n1 h1).toArray = (s.toSpec n2 h2).toArray := by
  subst hn; rfl

/- ## FrodoKEM u16-LE byte bridges

`bytes_to_u16_le_into dst src` writes the little-endian byte pairs of
`src` (of length `2*n`) into the `n`-cell `dst` u16 buffer.
`u16_to_bytes_le_into` is its inverse.  Used to flatten the S^T matrix
of u16 secret-key coefficients into the byte secret key (§7.1) and
to re-inflate it on decapsulation.

These are the only byte conversions specific to FrodoKEM; the matrix-
of-coefficients packing (`Pack` / `Unpack`) uses the big-endian
bit-level `bitsToBytesBE` / `bytesToBitsBE` defined in
`Spec/FrodoKEM/Spec.lean` §6.2. -/

/-- Decode two consecutive bytes as a little-endian `U16`.  Mirrors
`u16::from_le_bytes([lo, hi])` in the Rust. -/
def u16OfLEBytes (lo hi : U8) : U16 :=
  -- Build via the U16-Nat coercion; the precise definition does not
  -- matter as long as `(u16OfLEBytes lo hi).val = lo.val + 256 * hi.val`.
  ⟨BitVec.append hi.bv lo.bv⟩

@[simp] theorem u16OfLEBytes_val (lo hi : U8) :
    (u16OfLEBytes lo hi).val = lo.val + 256 * hi.val := by
  unfold u16OfLEBytes; bvify 16; bv_tac 16

/-- Decompose a `U16` into its little-endian byte pair `(lo, hi)`. -/
def u16ToLEBytes (x : U16) : U8 × U8 :=
  (⟨(x.val % 256).toUInt8.toBitVec⟩, ⟨(x.val / 256).toUInt8.toBitVec⟩)

@[simp] theorem u16ToLEBytes_lo (x : U16) :
    (u16ToLEBytes x).1.val = x.val % 256 := by
  have h1 : (x.val % 256).toUInt8.toBitVec = BitVec.ofNat 8 (x.val % 256) := rfl
  show ((x.val % 256).toUInt8.toBitVec).toNat = x.val % 256
  bvify 8; rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

@[simp] theorem u16ToLEBytes_hi (x : U16) :
    (u16ToLEBytes x).2.val = (x.val / 256) % 256 := by
  have h1 : (x.val / 256).toUInt8.toBitVec = BitVec.ofNat 8 (x.val / 256) := rfl
  show ((x.val / 256).toUInt8.toBitVec).toNat = (x.val / 256) % 256
  bvify 8; rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

/-- Round-trip: `u16OfLEBytes ∘ u16ToLEBytes = id`. -/
theorem u16ToLEBytes_roundtrip (x : U16) :
    u16OfLEBytes (u16ToLEBytes x).1 (u16ToLEBytes x).2 = x := by
  apply UScalar.eq_of_val_eq
  simp only [u16OfLEBytes_val, u16ToLEBytes_lo, u16ToLEBytes_hi]
  have h_lt : x.val < 65536 := by
    have := x.hBounds; simp [UScalarTy.numBits] at this; exact this
  have h_div : x.val / 256 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]; exact h_lt
  rw [Nat.mod_eq_of_lt h_div, Nat.mod_add_div]

/-! ## Aeneas-stdlib bridges for `U16.from_le_bytes` / `U16.to_le_bytes`

The Aeneas-stdlib `step_spec`s give us the BV-form postcondition
`y.bv = (fromLEBytes (x.val.map U8.bv)).cast _` (and dually for
`to_le_bytes`).  The lemmas below extract the `.val`-form bridge that
matches `u16OfLEBytes_val`/`u16ToLEBytes_{lo,hi}`, so that the loop
proofs in `Basic/CtHelpers.lean` (and any downstream call site that
needs a Nat-level fact about the byte pair) can `simp`/`rw` directly. -/

/-- Bridge: `U16.from_le_bytes [lo, hi]` decoded back to `.val` is
`lo.val + 256 * hi.val`.  Pure Nat post; no BitVec.cast in sight. -/
@[simp] theorem U16_from_le_bytes_pair_val (lo hi : U8) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [lo, hi])).val
      = lo.val + 256 * hi.val := by
  show ((BitVec.fromLEBytes (List.map U8.bv (Array.make 2#usize [lo, hi]).val)).cast
            (by simp)).toNat
        = lo.val + 256 * hi.val
  rw [BitVec.toNat_cast]
  have h_list : List.map U8.bv (Array.make 2#usize [lo, hi]).val = [lo.bv, hi.bv] := rfl
  rw [h_list]
  have h_eq_append : BitVec.fromLEBytes [lo.bv, hi.bv] =
      (BitVec.append hi.bv lo.bv : BitVec 16).cast (by simp) := by
    unfold BitVec.fromLEBytes
    simp [BitVec.fromLEBytes]
    bv_decide
  rw [h_eq_append]
  show (hi.bv ++ lo.bv).toNat = lo.val + 256 * hi.val
  have h_app : (hi.bv ++ lo.bv) = (lo.bv.setWidth 16) + (hi.bv.setWidth 16) * 256#16 := by
    bv_decide
  rw [h_app]
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]
  have hb : lo.bv.toNat < 256 := lo.bv.isLt
  have ha : hi.bv.toNat < 256 := hi.bv.isLt
  have h_lt : hi.bv.toNat * 256 < 256 * 256 := Nat.mul_lt_mul_of_pos_right ha (by decide)
  rw [Nat.mod_eq_of_lt (by show lo.bv.toNat + hi.bv.toNat * 256 < 65536; omega)]
  show lo.bv.toNat + hi.bv.toNat * 256 = lo.val + 256 * hi.val
  unfold UScalar.val
  ring

/-- Specialised `BitVec.toLEBytes` for width 16: yields the two-byte
list `[setWidth 8 x, setWidth 8 (x >>> 8)]`.  Used by the two
`U16_to_le_bytes_*` bridges below. -/
theorem BitVec.toLEBytes_16_eq (x : BitVec 16) :
    x.toLEBytes = [x.setWidth 8, (x >>> 8).setWidth 8] := by
  unfold BitVec.toLEBytes
  simp [_root_.BitVec.toLEBytes]

/-- Bridge: the low byte of `U16.to_le_bytes x` has Nat value `x.val % 256`.
The array has fixed length 2, so the index bound is solved by `simp`. -/
theorem U16_to_le_bytes_lo_val (x : U16) (y : Array U8 2#usize)
    (h : y.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) :
    (y.val[0]'(by simp)).val = x.val % 256 := by
  have h_list : y.val = [(⟨x.bv.setWidth 8⟩ : U8), ⟨(x.bv >>> 8).setWidth 8⟩] := by
    rw [h, BitVec.toLEBytes_16_eq]; rfl
  rw [show (y.val[0]'(by simp)).val
        = (([(⟨x.bv.setWidth 8⟩ : U8), ⟨(x.bv >>> 8).setWidth 8⟩])[0]).val
        from by simp [h_list]]
  show ((x.bv.setWidth 8).toNat) = x.val % 256
  rw [BitVec.toNat_setWidth]; rfl

/-- Bridge: the high byte of `U16.to_le_bytes x` has Nat value `x.val / 256`. -/
theorem U16_to_le_bytes_hi_val (x : U16) (y : Array U8 2#usize)
    (h : y.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) :
    (y.val[1]'(by simp)).val = x.val / 256 := by
  have h_list : y.val = [(⟨x.bv.setWidth 8⟩ : U8), ⟨(x.bv >>> 8).setWidth 8⟩] := by
    rw [h, BitVec.toLEBytes_16_eq]; rfl
  rw [show (y.val[1]'(by simp)).val
        = (([(⟨x.bv.setWidth 8⟩ : U8), ⟨(x.bv >>> 8).setWidth 8⟩])[1]).val
        from by simp [h_list]]
  show ((x.bv >>> 8).setWidth 8).toNat = x.val / 256
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have hx : x.bv.toNat < 2^16 := x.bv.isLt
  show (x.bv.toNat >>> 8) % 256 = x.val / 256
  rw [Nat.shiftRight_eq_div_pow]
  show (x.val / 2^8) % 256 = x.val / 256
  rw [Nat.mod_eq_of_lt (by
    have : x.val / 256 < 65536 / 256 := Nat.div_lt_div_of_lt_of_dvd (by decide) hx
    simp at this; omega)]

/-! ## Small Vector helper (public — shared across files)

Element projection for `Vector.ofFn`. -/

@[grind =]
theorem Vector_get_ofFn {n : Nat} {α : Type*} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  obtain ⟨i, hi⟩ := i; show (Vector.ofFn f)[i] = _; rw [Vector.getElem_ofFn]

/-! ## `forIn'` invariant helper

Invariant lemma for `List.forIn'`, sufficient for the FrodoKEM matrix
and packing loops. -/

theorem List.forIn'_id_invariant {α β : Type} (xs : List α) (init : β)
    (body : (a : α) → a ∈ xs → β → Id (ForInStep β))
    (P : β → Prop) (hInit : P init)
    (hStep : ∀ a (h : a ∈ xs) b, P b →
      ∃ b', body a h b = pure (ForInStep.yield b') ∧ P b') :
    P (Id.run (forIn' xs init body)) := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons x xs ih =>
    simp only [List.forIn'_cons, Id.run, Bind.bind]
    obtain ⟨b', hb'_eq, hb'_P⟩ := hStep x (.head _) init hInit
    change P (Id.run (body x _ init >>= fun x => match x with
      | .done b => pure b | .yield b => forIn' xs b _))
    rw [hb'_eq]; simp only [Bind.bind, Id.run]
    exact ih b' (fun a' m b => body a' (.tail _ m) b) hb'_P
      (fun a ha b hb => hStep a (.tail _ ha) b hb)

/-! ## §6.2 `bitsToBytesBE` byte/bit characterization

These are pure spec-level lemmas (no reference to Aeneas) that give a
point-wise form for the big-endian bit-to-byte packing used by
FrodoKEM §6.2 / §6.4 (Pack/Unpack).  Mirror of the SHA3
`bitsToBytes_byte_getLsbD` pattern but adapted to FrodoKEM's
MSB-first ordering and `forIn'` definition shape.

The two layers:
* `byteFromBitsBE_getLsbD` characterizes the inner 8-step byte builder
  (cell value as a Byte; bit `k` = source bit at offset `7 - k`).
* `bitsToBytesBE_getLsbD` lifts to the outer byte selection: byte `i`
  of the output Vector, bit `k`, equals input bit `b[8*i + (7 - k)]`. -/

/-- Closed-form `Byte` from 8 input bits in MSB-first order. -/
def byteFromBitsBE (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Byte :=
  ((b0.toNat * 2^7 + b1.toNat * 2^6 + b2.toNat * 2^5 + b3.toNat * 2^4
    + b4.toNat * 2^3 + b5.toNat * 2^2 + b6.toNat * 2^1 + b7.toNat * 2^0 : ℕ) : Byte)

/-- Bit `k` (LSB-first) of `byteFromBitsBE b0..b7` is `b[7-k]`. -/
theorem byteFromBitsBE_getLsbD
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Fin 8) :
    (byteFromBitsBE b0 b1 b2 b3 b4 b5 b6 b7).getLsbD k.val =
      (match k.val with
       | 0 => b7
       | 1 => b6
       | 2 => b5
       | 3 => b4
       | 4 => b3
       | 5 => b2
       | 6 => b1
       | _ => b0) := by
  fin_cases k <;> revert b0 b1 b2 b3 b4 b5 b6 b7 <;> decide

/-- The inner 8-step byte builder of `bitsToBytesBE` equals `byteFromBitsBE`
applied to the eight source bits in order. -/
theorem bitsToBytesBE_inner_byte
    {ℓ : ℕ} (b : BitString (8 * ℓ)) (i : ℕ) (hi : i < ℓ) :
    (Id.run do
      let mut byte : Byte := 0
      for hj : j in [0 : 8] do
        byte := byte + ((b[8 * i + j]).toNat * 2 ^ (7 - j) : Byte)
      byte)
    = byteFromBitsBE
        (b[8 * i + 0]'(by have := i.zero_le; grind))
        (b[8 * i + 1]'(by grind))
        (b[8 * i + 2]'(by grind))
        (b[8 * i + 3]'(by grind))
        (b[8 * i + 4]'(by grind))
        (b[8 * i + 5]'(by grind))
        (b[8 * i + 6]'(by grind))
        (b[8 * i + 7]'(by grind)) := by
  simp only [_root_.Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range',
             Aeneas.SRRange.size, pure_bind, List.forIn'_pure_yield_eq_foldl,
             show ((8 - 0 + 1 - 1) / 1 : ℕ) = 8 from rfl,
             show (List.range' 0 8) = [0,1,2,3,4,5,6,7] from rfl,
             List.attach, List.attachWith, List.pmap,
             List.foldl_cons, List.foldl_nil, byteFromBitsBE, Nat.add_zero]
  push_cast; ring

/-- Generic indexed invariant for `Id`-monadic `forIn'` over a list.

Strengthens `List.forIn'_id_invariant` by tracking the list of items already
*consumed* (i.e., processed by the body).  The invariant `P consumed b` may
depend on the prefix consumed so far. -/
theorem List.forIn'_id_invariant_indexed {α β : Type} :
    ∀ (xs : List α) (init : β)
      (body : (a : α) → a ∈ xs → β → Id (ForInStep β))
      (P : List α → β → Prop)
      (_hInit : P [] init)
      (_hStep : ∀ (consumed : List α) (a : α) (h : a ∈ xs) (b : β),
        P consumed b →
        ∃ b', body a h b = pure (ForInStep.yield b') ∧ P (consumed ++ [a]) b'),
      P xs (Id.run (forIn' xs init body)) := by
  intro xs
  suffices h_aux :
      ∀ (consumed : List α) (rest : List α)
        (h_full : ∀ a, a ∈ rest → a ∈ consumed ++ rest)
        (init : β)
        (body : (a : α) → a ∈ consumed ++ rest → β → Id (ForInStep β))
        (P : List α → β → Prop),
        P consumed init →
        (∀ (c : List α) (a : α) (h : a ∈ consumed ++ rest) (b : β),
          P c b →
          ∃ b', body a h b = pure (ForInStep.yield b') ∧ P (c ++ [a]) b') →
        P (consumed ++ rest)
          (Id.run (forIn' rest init (fun a h r => body a (h_full a h) r))) by
    intro init body P hInit hStep
    have := h_aux [] xs (by intro a ha; simpa) init body P hInit hStep
    simpa using this
  intro consumed rest
  induction rest generalizing consumed with
  | nil => intro _ init body P hInit _; simpa using hInit
  | cons x xs ih =>
    intro h_full init body P hInit hStep
    simp only [List.forIn'_cons, Id.run, Bind.bind]
    have hx_mem : x ∈ consumed ++ x :: xs := h_full x List.mem_cons_self
    obtain ⟨b', hb'_eq, hb'_P⟩ := hStep consumed x hx_mem init hInit
    change P _ (Id.run (body x _ init >>= fun r => match r with
      | .done b => pure b | .yield b => forIn' xs b _))
    rw [hb'_eq]; simp only [Bind.bind, Id.run]
    have h_full' : ∀ a, a ∈ xs → a ∈ (consumed ++ [x]) ++ xs := by
      intro a ha; rw [List.append_assoc]; simp; exact Or.inr (Or.inr ha)
    have := ih (consumed ++ [x]) h_full'
      b' (fun a h r => body a (by rw [List.append_assoc] at h; simpa using h) r)
      P hb'_P
      (fun c a h b hP => by
        have h' : a ∈ consumed ++ x :: xs := by
          rw [List.append_assoc] at h; simpa using h
        exact hStep c a h' b hP)
    convert this using 1 <;> first | (rw [List.append_assoc]; rfl) | rfl

set_option maxHeartbeats 1000000 in
/-- **Byte-level `getLsbD` for `bitsToBytesBE`**: the `k`-th LSB of byte `i`
of `bitsToBytesBE b` is exactly the input bit at position `8*i + (7-k)`. -/
theorem bitsToBytesBE_getLsbD
    {ℓ : ℕ} (b : BitString (8 * ℓ)) (i : ℕ) (hi : i < ℓ)
    (k : ℕ) (hk : k < 8) :
    ((bitsToBytesBE b)[i]'hi).getLsbD k =
      b[8 * i + (7 - k)]'(by
        have : 8 * i + (7 - k) < 8 * ℓ := by grind
        exact this) := by
  have h_bound_byte : ∀ k0 : ℕ, k0 < 8 → 8 * i + k0 < 8 * ℓ := by intros; grind
  -- Step 1: characterize byte i of bitsToBytesBE as byteFromBitsBE applied to
  -- the 8 source bits b[8i+0]..b[8i+7].
  have h_byte_eq : (bitsToBytesBE b)[i]'hi = byteFromBitsBE
        (b[8 * i + 0]'(h_bound_byte 0 (by decide)))
        (b[8 * i + 1]'(h_bound_byte 1 (by decide)))
        (b[8 * i + 2]'(h_bound_byte 2 (by decide)))
        (b[8 * i + 3]'(h_bound_byte 3 (by decide)))
        (b[8 * i + 4]'(h_bound_byte 4 (by decide)))
        (b[8 * i + 5]'(h_bound_byte 5 (by decide)))
        (b[8 * i + 6]'(h_bound_byte 6 (by decide)))
        (b[8 * i + 7]'(h_bound_byte 7 (by decide))) := by
    unfold bitsToBytesBE
    simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size,
               bind_pure]
    have hsz : (ℓ - 0 + 1 - 1) / 1 = ℓ := by grind
    have h_inv := List.forIn'_id_invariant_indexed
      (List.range' 0 ((ℓ - 0 + 1 - 1) / 1))
      (Vector.replicate ℓ (0 : Byte))
      (fun (a : ℕ) (h : a ∈ List.range' 0 ((ℓ - 0 + 1 - 1) / 1))
           (r : Vector Byte ℓ) => do
        let r_1 ← forIn' (List.range' 0 ((8 - 0 + 1 - 1) / 1)) (0 : Byte)
                    (fun (a_1 : ℕ) (_ : a_1 ∈ List.range' 0 ((8 - 0 + 1 - 1) / 1))
                         (r : Byte) => do
                      pure PUnit.unit
                      pure (ForInStep.yield
                        (r + (b[8 * a + a_1].toNat * 2 ^ (7 - a_1) : Byte))))
        pure PUnit.unit
        pure (ForInStep.yield (r.set a r_1 (by
          have hm := h; rw [hsz] at hm; rw [List.mem_range'_1] at hm; grind))))
      (P := fun consumed bytes =>
        i ∈ consumed →
        bytes[i]'hi = byteFromBitsBE
          (b[8 * i + 0]'(h_bound_byte 0 (by decide)))
          (b[8 * i + 1]'(h_bound_byte 1 (by decide)))
          (b[8 * i + 2]'(h_bound_byte 2 (by decide)))
          (b[8 * i + 3]'(h_bound_byte 3 (by decide)))
          (b[8 * i + 4]'(h_bound_byte 4 (by decide)))
          (b[8 * i + 5]'(h_bound_byte 5 (by decide)))
          (b[8 * i + 6]'(h_bound_byte 6 (by decide)))
          (b[8 * i + 7]'(h_bound_byte 7 (by decide))))
      (by intro h; exact absurd h (List.not_mem_nil))
      (by
        intro consumed a h_a_mem bytes hIH
        have h_a_lt : a < ℓ := by
          have hm := h_a_mem; rw [hsz] at hm; rw [List.mem_range'_1] at hm; grind
        -- Compute the new bytes value (the body's resulting state).
        refine ⟨bytes.set a
          (Id.run do
            let mut byte : Byte := 0
            for hj : j in [0 : 8] do
              byte := byte + ((b[8 * a + j]).toNat * 2 ^ (7 - j) : Byte)
            byte)
          h_a_lt, ?_, ?_⟩
        · -- body application = pure (yield (bytes.set a inner_byte))
          rfl
        · intro h_i_mem
          rw [show ((bytes.set a _ _)[i]'hi : Byte) = _ from
            Vector.getElem_set (i := a) (j := i) _ _]
          by_cases h_ai : a = i
          · subst h_ai
            simp only []
            exact bitsToBytesBE_inner_byte b a hi
          · simp only [if_neg h_ai]
            have h_i_in_consumed : i ∈ consumed := by
              rcases List.mem_append.mp h_i_mem with h | h
              · exact h
              · exfalso; exact h_ai (List.mem_singleton.mp h).symm
            exact hIH h_i_in_consumed)
    have h_i_in_xs : i ∈ List.range' 0 ((ℓ - 0 + 1 - 1) / 1) := by
      rw [hsz, List.mem_range'_1]; grind
    exact h_inv h_i_in_xs
  -- Step 2: apply the 8-bit characterization.
  rw [h_byte_eq]
  have h_bit := byteFromBitsBE_getLsbD
        (b[8 * i + 0]'(h_bound_byte 0 (by decide)))
        (b[8 * i + 1]'(h_bound_byte 1 (by decide)))
        (b[8 * i + 2]'(h_bound_byte 2 (by decide)))
        (b[8 * i + 3]'(h_bound_byte 3 (by decide)))
        (b[8 * i + 4]'(h_bound_byte 4 (by decide)))
        (b[8 * i + 5]'(h_bound_byte 5 (by decide)))
        (b[8 * i + 6]'(h_bound_byte 6 (by decide)))
        (b[8 * i + 7]'(h_bound_byte 7 (by decide)))
        ⟨k, hk⟩
  rw [h_bit]
  rcases k with _|_|_|_|_|_|_|_|_ <;> first | rfl | (exfalso; grind)

end Properties.FrodoKEM

namespace Properties.FrodoKEM

open Spec Spec.FrodoKEM Aeneas.Std

/-! ## §6.2 `bytesToBitsBE` byte/bit characterization

Companion of `bitsToBytesBE_getLsbD`: a closed form for individual
bits of `bytesToBitsBE bytes` in terms of `bytes[p/8].toNat.testBit`.
Used by Unpack to bridge the spec's BitString to per-cell bit access. -/

/-- After the 8-step `Vector.set` chain produced by one outer iteration
of `bytesToBitsBE`, the bit at position `p` equals
`byte.toNat.testBit (7 - p%8)` when `p/8 = a`, and is unchanged otherwise. -/
private theorem bytesToBitsBE_chain_pt
    {ℓ : ℕ} (b_init : BitString (8 * ℓ)) (byte : Byte) (a : ℕ) (ha : a < ℓ)
    (p : ℕ) (hp : p < 8 * ℓ) :
    (b_init
        |>.set (8 * a + 7) (decide (byte % 2 ≠ 0)) (by grind)
        |>.set (8 * a + 6) (decide (byte / 2 % 2 ≠ 0)) (by grind)
        |>.set (8 * a + 5) (decide (byte / 2 / 2 % 2 ≠ 0)) (by grind)
        |>.set (8 * a + 4) (decide (byte / 2 / 2 / 2 % 2 ≠ 0)) (by grind)
        |>.set (8 * a + 3) (decide (byte / 2 / 2 / 2 / 2 % 2 ≠ 0)) (by grind)
        |>.set (8 * a + 2) (decide (byte / 2 / 2 / 2 / 2 / 2 % 2 ≠ 0)) (by grind)
        |>.set (8 * a + 1) (decide (byte / 2 / 2 / 2 / 2 / 2 / 2 % 2 ≠ 0)) (by grind)
        |>.set (8 * a + 0) (decide (byte / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 ≠ 0))
            (by grind))[p]'hp =
      (if p / 8 = a then byte.toNat.testBit (7 - p % 8) else b_init[p]'hp) := by
  simp only [Vector.getElem_set]
  by_cases hpa : p / 8 = a
  · rw [if_pos hpa]
    have hpm_lt : p % 8 < 8 := Nat.mod_lt _ (by decide)
    have h_eq : ∀ j : ℕ, j < 8 → ((8 * a + j = p) ↔ (j = p % 8)) := by grind
    have heq0 := h_eq 0 (by decide)
    have heq1 := h_eq 1 (by decide)
    have heq2 := h_eq 2 (by decide)
    have heq3 := h_eq 3 (by decide)
    have heq4 := h_eq 4 (by decide)
    have heq5 := h_eq 5 (by decide)
    have heq6 := h_eq 6 (by decide)
    have heq7 := h_eq 7 (by decide)
    have h_bridge : byte.toNat.testBit (7 - p % 8) = byte.getLsbD (7 - p % 8) := by
      rw [BitVec.getLsbD]
    rw [h_bridge]
    -- Enumerate p % 8 ∈ {0,1,...,7} without `interval_cases` (Mathlib-only).
    have hpm_eq : p % 8 = 0 ∨ p % 8 = 1 ∨ p % 8 = 2 ∨ p % 8 = 3 ∨
                  p % 8 = 4 ∨ p % 8 = 5 ∨ p % 8 = 6 ∨ p % 8 = 7 := by grind
    rcases hpm_eq with h_pm | h_pm | h_pm | h_pm | h_pm | h_pm | h_pm | h_pm
    all_goals (
      rw [h_pm] at heq0 heq1 heq2 heq3 heq4 heq5 heq6 heq7
      simp only [heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7, h_pm]
      simp
      bv_decide)
  · rw [if_neg hpa]
    have h_neq : ∀ m : ℕ, m < 8 → ¬ (8 * a + m = p) := by grind
    rw [if_neg (h_neq 0 (by decide)), if_neg (h_neq 1 (by decide)),
        if_neg (h_neq 2 (by decide)), if_neg (h_neq 3 (by decide)),
        if_neg (h_neq 4 (by decide)), if_neg (h_neq 5 (by decide)),
        if_neg (h_neq 6 (by decide)), if_neg (h_neq 7 (by decide))]

set_option maxHeartbeats 1000000 in
/-- **Position-wise characterization of `bytesToBitsBE`**: the bit at
position `p` of `bytesToBitsBE bytes` is `bytes[p/8].toNat.testBit (7 - p%8)`.

This is the dual of `bitsToBytesBE_getLsbD`, used by Unpack to express
per-cell `b[(i*n2+j)*D sl + k]` reads in closed form. -/
theorem bytesToBitsBE_getElem
    {ℓ : ℕ} (bytes : 𝔹 ℓ) (p : ℕ) (hp : p < 8 * ℓ) :
    (Spec.FrodoKEM.bytesToBitsBE bytes)[p]'hp =
      (bytes[p / 8]'(by
        rw [Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 8)]
        rw [Nat.mul_comm] at hp; exact hp)).toNat.testBit (7 - p % 8) := by
  have h_p_div : p / 8 < ℓ := by
    rw [Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 8)]
    rw [Nat.mul_comm] at hp; exact hp
  -- Bounds for inner-loop position writes.
  have h_bound_inner : ∀ a : ℕ, a < ℓ → ∀ j : ℕ, j < 8 → 8 * a + (7 - j) < 8 * ℓ := by
    intros; grind
  -- Unfold the spec.
  unfold Spec.FrodoKEM.bytesToBitsBE
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, bind_pure]
  have hsz : (ℓ - 0 + 1 - 1) / 1 = ℓ := by grind
  -- Outer indexed invariant: after consuming the first `consumed.length` outer
  -- iterations, the bit at every position `q` whose byte index lies in the
  -- consumed prefix matches the closed form.
  have h_inv := List.forIn'_id_invariant_indexed
    (List.range' 0 ((ℓ - 0 + 1 - 1) / 1))
    (Vector.replicate (8 * ℓ) false)
    (fun (a : ℕ) (h : a ∈ List.range' 0 ((ℓ - 0 + 1 - 1) / 1))
         (r : BitString (8 * ℓ)) => do
      let r_1 ← forIn' (List.range' 0 ((8 - 0 + 1 - 1) / 1))
                       (⟨r, bytes[a]'(by
                          have hm := h; rw [hsz] at hm; rw [List.mem_range'_1] at hm; grind)⟩ :
                          MProd (BitString (8 * ℓ)) Byte)
                       (fun (j : ℕ) (hj : j ∈ List.range' 0 ((8 - 0 + 1 - 1) / 1))
                            (s : MProd (BitString (8 * ℓ)) Byte) => do
                         pure PUnit.unit
                         pure (ForInStep.yield
                           ⟨s.fst.set (8 * a + (7 - j))
                              ((s.snd % 2 : Byte) ≠ (0 : Byte))
                              (by
                                have h_j_lt : j < 8 := by
                                  have := hj; rw [List.mem_range'_1] at this; grind
                                have h_a_lt : a < ℓ := by
                                  have hm := h; rw [hsz] at hm
                                  rw [List.mem_range'_1] at hm; grind
                                exact h_bound_inner a h_a_lt j h_j_lt),
                            s.snd / 2⟩))
      pure PUnit.unit
      pure (ForInStep.yield r_1.fst))
    (P := fun consumed b =>
      ∀ q (hq : q < 8 * ℓ),
        q / 8 ∈ consumed →
        b[q]'hq = (bytes[q / 8]'(by
          have h_div : q / 8 < ℓ := by
            rw [Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 8)]
            rw [Nat.mul_comm] at hq; exact hq
          exact h_div)).toNat.testBit (7 - q % 8))
    (by intro q hq h; exact absurd h List.not_mem_nil)
    (by
      intro consumed a h_a_mem b hIH
      have h_a_lt : a < ℓ := by
        have hm := h_a_mem; rw [hsz] at hm; rw [List.mem_range'_1] at hm; grind
      -- Compute the result of the inner 8-step loop: an explicit chain of
      -- `Vector.set` applications (the same chain analysed by `bytesToBitsBE_chain_pt`).
      refine ⟨?_, ?_, ?_⟩
      · exact b
            |>.set (8 * a + 7) (decide (bytes[a]'h_a_lt % 2 ≠ 0)) (by grind)
            |>.set (8 * a + 6) (decide (bytes[a]'h_a_lt / 2 % 2 ≠ 0)) (by grind)
            |>.set (8 * a + 5) (decide (bytes[a]'h_a_lt / 2 / 2 % 2 ≠ 0)) (by grind)
            |>.set (8 * a + 4) (decide (bytes[a]'h_a_lt / 2 / 2 / 2 % 2 ≠ 0)) (by grind)
            |>.set (8 * a + 3) (decide (bytes[a]'h_a_lt / 2 / 2 / 2 / 2 % 2 ≠ 0)) (by grind)
            |>.set (8 * a + 2) (decide (bytes[a]'h_a_lt / 2 / 2 / 2 / 2 / 2 % 2 ≠ 0)) (by grind)
            |>.set (8 * a + 1) (decide (bytes[a]'h_a_lt / 2 / 2 / 2 / 2 / 2 / 2 % 2 ≠ 0))
                (by grind)
            |>.set (8 * a + 0) (decide (bytes[a]'h_a_lt / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 ≠ 0))
                (by grind)
      · -- body app = pure (yield chain_result)
        simp only [Bind.bind, pure, Pure.pure]
        rfl
      · -- Invariant maintained on `consumed ++ [a]`.
        intro q hq hq_mem
        -- Apply `bytesToBitsBE_chain_pt` to characterize the chain at q.
        rw [bytesToBitsBE_chain_pt b _ a h_a_lt q hq]
        by_cases hqa : q / 8 = a
        · simp [hqa]
        · rw [if_neg hqa]
          have hq_in_consumed : q / 8 ∈ consumed := by
            rcases List.mem_append.mp hq_mem with h | h
            · exact h
            · exfalso; exact hqa (List.mem_singleton.mp h)
          exact hIH q hq hq_in_consumed)
  -- Apply at our target p.
  have h_p_in : p / 8 ∈ List.range' 0 ((ℓ - 0 + 1 - 1) / 1) := by
    rw [hsz, List.mem_range'_1]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Nat.zero_add]; exact h_p_div
  exact h_inv p hp h_p_in

end Properties.FrodoKEM
