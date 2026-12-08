import Properties.FrodoKEM.Basic
import Properties.FrodoKEM.Basic.CtHelpers
-- Decaps does not import Encaps. The parallel cascade is kept for
-- readability, but no Encaps declaration is consumed at the `@[step]`
-- level. The re-encryption phase is walked inline via stdlib step specs
-- (`shake_and_sample`, `mul_add_sa_plus_e`, `unpack`, `mul_add_sb_plus_e`,
-- `encode2`, `add`, `ct_equal_u16`) — no proof-local helper axiom is
-- consumed.
import Properties.FrodoKEM.Encoding.Unpack
import Properties.FrodoKEM.Encoding.Encode2
import Properties.FrodoKEM.Encoding.Decode2
import Properties.FrodoKEM.Matrix.MulBs
import Properties.FrodoKEM.Matrix.Sub
import Properties.FrodoKEM.Matrix.Add
import Properties.FrodoKEM.Matrix.MulAddSaPlusE
import Properties.FrodoKEM.Matrix.MulAddSbPlusE
import Properties.FrodoKEM.Shake.PkhMsgSalt
import Properties.FrodoKEM.Shake.AndSample
import Properties.FrodoKEM.Shake.SharedSecret
import Properties.Iterators
import Properties.Stdlib

open Aeneas Aeneas.Std Result
open Spec
open Spec.Notations
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/-! ## Fold decomposition of `frodokem_decaps`

The function has 3 nested `match cf with` gates (one per `ensure_len!`
in Rust). We use `afterLets` + `branch 0` to navigate through all 3
gates into the innermost Continue branch, extracting it as `decaps_body`.
We then cascade-decompose `decaps_body` into 6 semantic phases.

### Top level (frodokem_decaps.fold)

The fold theorem expresses `frodokem_decaps` as the 3 validation
gates with `decaps_body` in the innermost Continue branch.

### Inner body (decaps_body.fold)

* **`decaps_parse`** (13 pos) — parse CT → (ct_12, salt), parse SK →
  (s_sec, pk, s_bytes, pkh), split pk → (seed_a, pk_b).
* **`decaps_decrypt`** (25 pos) — unpack ct_12, bytes_to_u16_le(s_bytes),
  frodo_mul_bs, frodo_sub, frodo_decode, wipe s_mat, wipe m_mat.
* **`reencrypt_derive`** (20 pos) — shake_pkh_msg_salt → seedSE'‖k',
  shake_and_sample → sample buffer, allocate split buffer.
* **`reencrypt_encrypt`** (23 pos) — split sp/ep/epp, mul_add_sa_plus_e,
  decaps_loop0 (mask Bpp), unpack pk_b, mul_add_sb_plus_e, encode2, add,
  wipe up/ut, decaps_loop1 (mask Cp — deferred mod-q reduction sink).
* **`decaps_compare`** (3 pos) — ct_equal_u16(×2), mask.
* **`decaps_derive_ss`** (13 pos) — ct_select_bytes, wipe t,
  shake_shared_secret, wipe seedse_kp, wipe kbar.

After `rw [frodokem_decaps.fold]` then `rw [decaps_body.fold]`, the
parent proof is a 6-step pipeline (plus the 3 validation gates). -/

-- Step 1: extract the inner body past the 3 nested validation gates.
#decompose frodokem.frodokem_decaps frodokem_decaps.fold
  afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 full))))) => decaps_body

-- Step 2: decompose the inner body into 6 phases.
#decompose decaps_body decaps_body.fold
  letRange 0 13 => decaps_parse
  letRange 1 25 => decaps_decrypt
  letRange 2 20 => reencrypt_derive
  letRange 3 23 => reencrypt_encrypt
  letRange 4 3  => decaps_compare
  letRange 5 13 => decaps_derive_ss

/-! ## Shared post predicates

Decaps mirror of the post-predicate helpers in `Encaps.lean`.
No "weak form" / sorry-laden version is needed here: decaps has
no randomness split, so the post can reference the spec input
chunks (`ct_chunk`, `sk_chunk`) directly. -/

/-- Core success post: `ss' = Decapsulate p ct sk` byte-equality.
Used by `frodokem_decaps.spec` and `decaps_body.spec`. -/
def DecapsOkPost (p : Spec.FrodoKEM.Params)
    (ciphertext secret_key : Slice Std.U8) (ss' : Slice Std.U8) : Prop :=
  ∃ (h_ss' : ss'.length = ssLen p)
    (h_ct_pre : ciphertext.length = ctLen p)
    (h_sk_pre : secret_key.length = skLen p),
    let ct_chunk : 𝔹 (ctLen p) :=
      ciphertext.toSpec (ctLen p) h_ct_pre
    let sk_chunk : 𝔹 (skLen p) :=
      secret_key.toSpec (skLen p) h_sk_pre
    let ss_spec := Spec.FrodoKEM.Decapsulate p ct_chunk sk_chunk
    ss_spec = ss'.toSpec (ssLen p) h_ss'

/-! ## Spec-level intermediate helpers

These capture the intermediate computations of `Decapsulate` §7.3
at a type level that avoids the `Unpack`/`Decode`/`SampleMatrix`
autoparam issues in theorem statements. -/

/-! ### Bridge lemmas for `decaps_decrypt` (signed-decode bridge)

`u16ToZq` of a raw little-endian U16 value equals `decodeSignedEntry`,
because both reduce to `w mod 2^D` in `ZMod (q sl)` (the signed branch
`-(2^16 - w)` equals `w` mod `2^D` since `2^16 ≡ 0`). -/

set_option maxHeartbeats 4000000 in
/-- **Bridge 1 core**: two `Unpack` cells are equal when the underlying
    bit-blocks of the two byte-vectors agree at the (matching) flat index.
    Used to relate `Unpack(ct_12)` flat blocks to `Unpack(c1)`/`Unpack(c2)`. -/
theorem Unpack_block_eq (sl : SecurityLevel) {n1 n2 m1 m2 : ℕ}
    (o1 : 𝔹 (D sl * n1 * n2 / 8)) (o2 : 𝔹 (D sl * m1 * m2 / 8))
    (h8₁ : 8 ∣ D sl * n1 * n2) (h8₂ : 8 ∣ D sl * m1 * m2)
    (i j i' j' : ℕ) (hi : i < n1) (hj : j < n2) (hi' : i' < m1) (hj' : j' < m2)
    (hbits : ∀ t, t < D sl →
      (Vector.cast (Nat.mul_div_cancel' h8₁) (Spec.FrodoKEM.bytesToBitsBE o1))[(i*n2+j) * D sl + t]! =
      (Vector.cast (Nat.mul_div_cancel' h8₂) (Spec.FrodoKEM.bytesToBitsBE o2))[(i'*m2+j') * D sl + t]!) :
    ((Spec.FrodoKEM.Unpack sl o1 h8₁)[i]'hi)[j]'hj =
      ((Spec.FrodoKEM.Unpack sl o2 h8₂)[i']'hi')[j']'hj' := by
  rw [Unpack_getElem sl o1 h8₁ i j hi hj, Unpack_getElem sl o2 h8₂ i' j' hi' hj']
  congr 1
  congr 1
  funext b x_2
  have htlt : x_2.val < D sl := by have := (List.mem_range'_1.mp x_2.property).2; omega
  have hp1 : (i*n2+j) * D sl + x_2.val < D sl * n1 * n2 :=
    Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ hi hj htlt
  have hp2 : (i'*m2+j') * D sl + x_2.val < D sl * m1 * m2 :=
    Spec.FrodoKEM.Bounds.composite_idx_lt _ _ _ _ _ _ hi' hj' htlt
  have hbb := hbits x_2.val htlt
  rw [getElem!_pos (Vector.cast (Nat.mul_div_cancel' h8₁) (Spec.FrodoKEM.bytesToBitsBE o1))
        ((i*n2+j) * D sl + x_2.val) hp1,
      getElem!_pos (Vector.cast (Nat.mul_div_cancel' h8₂) (Spec.FrodoKEM.bytesToBitsBE o2))
        ((i'*m2+j') * D sl + x_2.val) hp2] at hbb
  rw [hbb]

set_option maxHeartbeats 4000000 in
theorem bytesToBitsBE_slice_prefix (sl : SecurityLevel) {N n : ℕ}
    (o : 𝔹 (D sl * nbar * N / 8))
    (h8N : 8 ∣ D sl * nbar * N) (h8n : 8 ∣ D sl * nbar * n)
    (hnN : n ≤ N)
    (hc1 : 0 + (D sl * nbar * n / 8) ≤ D sl * nbar * N / 8)
    (p : ℕ) (hp : p < D sl * nbar * n) :
    (Vector.cast (Nat.mul_div_cancel' h8n)
        (Spec.FrodoKEM.bytesToBitsBE (Spec.slice o 0 (D sl * nbar * n / 8) hc1)))[p]! =
      (Vector.cast (Nat.mul_div_cancel' h8N) (Spec.FrodoKEM.bytesToBitsBE o))[p]! := by
  have hmodn := Nat.dvd_iff_mod_eq_zero.mp h8n
  have hmodN := Nat.dvd_iff_mod_eq_zero.mp h8N
  have hle : D sl * nbar * n ≤ D sl * nbar * N := Nat.mul_le_mul_left _ hnN
  have hpN : p < D sl * nbar * N := lt_of_lt_of_le hp hle
  rw [getElem!_pos (Vector.cast (Nat.mul_div_cancel' h8n)
        (Spec.FrodoKEM.bytesToBitsBE (Spec.slice o 0 (D sl * nbar * n / 8) hc1))) p hp,
      getElem!_pos (Vector.cast (Nat.mul_div_cancel' h8N)
        (Spec.FrodoKEM.bytesToBitsBE o)) p hpN]
  rw [Vector.getElem_cast, Vector.getElem_cast]
  rw [bytesToBitsBE_getElem _ _ (by omega), bytesToBitsBE_getElem _ _ (by omega)]
  congr 2
  have hpdiv : p / 8 < D sl * nbar * n / 8 := by omega
  simp [Spec.slice, Vector.getElem_ofFn]

set_option maxHeartbeats 4000000 in
theorem unpack_take_eq (sl : SecurityLevel) {N n : ℕ}
    (s1 bp : Slice Std.U16) (o : 𝔹 (D sl * nbar * N / 8))
    (h8N : 8 ∣ D sl * nbar * N) (h8n : 8 ∣ D sl * nbar * n)
    (hnN : n ≤ N) (hNpos : 0 < N)
    (hc1 : 0 + (D sl * nbar * n / 8) ≤ D sl * nbar * N / 8)
    (h_s1 : s1.length = nbar * N)
    (h_unpack : toMatrixQ sl (sliceToMatrixU16 s1 h_s1) = Spec.FrodoKEM.Unpack sl o h8N)
    (h_bp : bp.length = nbar * n)
    (h_take : bp.val = s1.val.take (nbar * n)) :
    toMatrixQ sl (sliceToMatrixU16 bp h_bp) =
      Spec.FrodoKEM.Unpack sl (Spec.slice o 0 (D sl * nbar * n / 8) hc1) h8n := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have hm : i * n + j < nbar * n := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n j nbar hi hj
  have hmN : i * n + j < nbar * N := lt_of_lt_of_le hm (Nat.mul_le_mul_left _ hnN)
  have hI : (i*n+j) / N < nbar := by rw [Nat.div_lt_iff_lt_mul hNpos]; exact hmN
  have hJ : (i*n+j) % N < N := Nat.mod_lt _ hNpos
  have hdecomp : ((i*n+j) / N) * N + ((i*n+j) % N) = i*n+j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [toMatrixQ_getElem, sliceToMatrixU16_getElem _ _ _ hm]
  have hB2 : i*n+j < s1.val.length := by rw [show s1.val.length = nbar*N from h_s1]; exact hmN
  have hbp_eq : bp.val[i*n+j]! = s1.val[i*n+j]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, h_take,
        List.getElem?_take_of_lt hm]
  rw [getElem!_pos bp.val (i*n+j) (by rw [show bp.val.length = nbar*n from h_bp]; exact hm)] at hbp_eq
  rw [getElem!_pos s1.val (i*n+j) hB2] at hbp_eq
  rw [hbp_eq]
  have hcell : ((Spec.FrodoKEM.Unpack sl o h8N)[(i*n+j)/N]'hI)[(i*n+j)%N]'hJ =
      u16ToZq sl (s1.val[i*n+j]'hB2) := by
    rw [← h_unpack, toMatrixQ_getElem]
    simp only [hdecomp]
    rw [sliceToMatrixU16_getElem _ _ _ hmN]
  rw [← hcell]
  apply Unpack_block_eq sl o (Spec.slice o 0 (D sl * nbar * n / 8) hc1) h8N h8n
    ((i*n+j)/N) ((i*n+j)%N) i j hI hJ hi hj
  intro t ht
  rw [show ((i*n+j)/N)*N + (i*n+j)%N = i*n+j from hdecomp]
  have hbd : (i*n+j) * D sl + t < D sl * nbar * n := by
    calc (i*n+j)*D sl + t < ((i*n+j)+1) * D sl := by ring_nf; omega
      _ ≤ nbar*n * D sl := Nat.mul_le_mul_right _ (by omega)
      _ = D sl * nbar * n := by ring
  exact (bytesToBitsBE_slice_prefix sl o h8N h8n hnN hc1 ((i*n+j) * D sl + t) hbd).symm

set_option maxHeartbeats 4000000 in
theorem unpack_drop_eq (sl : SecurityLevel) {N n b : ℕ}
    (s1 c_mat : Slice Std.U16) (o : 𝔹 (D sl * nbar * N / 8))
    (h8N : 8 ∣ D sl * nbar * N) (h8b : 8 ∣ D sl * nbar * b)
    (h8n : 8 ∣ D sl * nbar * n)
    (hsum : n + b = N) (hNpos : 0 < N)
    (hc2 : (D sl * nbar * n / 8) + (D sl * nbar * b / 8) ≤ D sl * nbar * N / 8)
    (h_s1 : s1.length = nbar * N)
    (h_unpack : toMatrixQ sl (sliceToMatrixU16 s1 h_s1) = Spec.FrodoKEM.Unpack sl o h8N)
    (h_cm : c_mat.length = nbar * b)
    (h_drop : c_mat.val = s1.val.drop (nbar * n)) :
    toMatrixQ sl (sliceToMatrixU16 c_mat h_cm) =
      Spec.FrodoKEM.Unpack sl
        (Spec.slice o (D sl * nbar * n / 8) (D sl * nbar * b / 8) hc2) h8b := by
  have hmodn := Nat.dvd_iff_mod_eq_zero.mp h8n
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have hmb : i * b + j < nbar * b := Spec.FrodoKEM.Bounds.idx_mul_add_lt i b j nbar hi hj
  -- The o-flat index for c_mat[i*b+j] = s1[nbar*n + i*b+j]
  set M := nbar * n + (i * b + j) with hMdef
  have hMN : M < nbar * N := by
    rw [hMdef, ← hsum]; calc nbar*n + (i*b+j) < nbar*n + nbar*b := by omega
      _ = nbar*(n+b) := by ring
  have hI : M / N < nbar := by rw [Nat.div_lt_iff_lt_mul hNpos]; exact hMN
  have hJ : M % N < N := Nat.mod_lt _ hNpos
  have hdecomp : (M / N) * N + (M % N) = M := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [toMatrixQ_getElem, sliceToMatrixU16_getElem _ _ _ hmb]
  -- c_mat[i*b+j] = s1[nbar*n + i*b+j] = s1[M]
  have hB2 : M < s1.val.length := by rw [show s1.val.length = nbar*N from h_s1]; exact hMN
  have hcm_eq : c_mat.val[i*b+j]! = s1.val[M]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, h_drop,
        List.getElem?_drop]
  rw [getElem!_pos c_mat.val (i*b+j) (by rw [show c_mat.val.length = nbar*b from h_cm]; exact hmb)] at hcm_eq
  rw [getElem!_pos s1.val M hB2] at hcm_eq
  rw [hcm_eq]
  have hcell : ((Spec.FrodoKEM.Unpack sl o h8N)[M/N]'hI)[M%N]'hJ =
      u16ToZq sl (s1.val[M]'hB2) := by
    rw [← h_unpack, toMatrixQ_getElem]
    simp only [hdecomp]
    rw [sliceToMatrixU16_getElem _ _ _ hMN]
  rw [← hcell]
  apply Unpack_block_eq sl o (Spec.slice o (D sl * nbar * n / 8) (D sl * nbar * b / 8) hc2) h8N h8b
    (M/N) (M%N) i j hI hJ hi hj
  intro t ht
  rw [show (M/N)*N + M%N = M from hdecomp, hMdef]
  set R := (i*b+j) * D sl + t with hRdef
  have hbdL : (nbar*n + (i*b+j)) * D sl + t < D sl * nbar * N := by
    calc (nbar*n+(i*b+j))*D sl + t < (nbar*n+(i*b+j)+1)*D sl := by ring_nf; omega
      _ ≤ nbar*N * D sl := by
          apply Nat.mul_le_mul_right; rw [← hsum]
          calc nbar*n+(i*b+j)+1 ≤ nbar*n + nbar*b := by omega
            _ = nbar*(n+b) := by ring
      _ = D sl * nbar * N := by ring
  have hbdR : R < D sl * nbar * b := by
    rw [hRdef]
    calc (i*b+j)*D sl + t < ((i*b+j)+1)*D sl := by ring_nf; omega
      _ ≤ nbar*b*D sl := Nat.mul_le_mul_right _ (by omega)
      _ = D sl * nbar * b := by ring
  rw [getElem!_pos (Vector.cast (Nat.mul_div_cancel' h8N) (Spec.FrodoKEM.bytesToBitsBE o))
        ((nbar*n + (i*b+j)) * D sl + t) hbdL,
      getElem!_pos (Vector.cast (Nat.mul_div_cancel' h8b)
        (Spec.FrodoKEM.bytesToBitsBE
          (Spec.slice o (D sl*nbar*n/8) (D sl*nbar*b/8) hc2))) R hbdR]
  rw [Vector.getElem_cast, Vector.getElem_cast]
  rw [bytesToBitsBE_getElem _ _ (by omega), bytesToBitsBE_getElem _ _ (by omega)]
  have hmodc1 : (D sl * nbar * n) % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8n
  have hLeq : (nbar*n + (i*b+j)) * D sl + t = D sl*nbar*n + R := by rw [hRdef]; ring
  have hdiv8 : ((nbar*n + (i*b+j)) * D sl + t) / 8 = D sl*nbar*n/8 + R/8 := by rw [hLeq]; omega
  have hmod8 : ((nbar*n + (i*b+j)) * D sl + t) % 8 = R % 8 := by rw [hLeq]; omega
  congr 2
  · -- bytes equal: o[L/8] = slice[R/8]
    simp only [Spec.slice, Vector.getElem_ofFn]
    fcongr 1


theorem u16ToZq_natCast (sl : SecurityLevel) (x : Std.U16) :
    u16ToZq sl x = ((x.val : ℕ) : ZMod (q sl)) := by
  unfold u16ToZq
  cases sl <;> simp [q, ZMod.cast, ZMod.val_natCast]

/-- `decodeSignedEntry sl bytes = (w : ZMod q)` where `w = bytes[0] + bytes[1]·256`
    is the raw little-endian 16-bit value. The signed branch collapses because
    `2^16 ≡ 0 (mod 2^D)`. -/
theorem decodeSignedEntry_eq_natCast (sl : SecurityLevel) (bytes : 𝔹 2) :
    decodeSignedEntry sl bytes =
      (((bytes[0]).val + (bytes[1]).val * 256 : ℕ) : ZMod (q sl)) := by
  have hb0 : (bytes[0]).val < 256 := (bytes[0]).isLt
  have hb1 : (bytes[1]).val < 256 := (bytes[1]).isLt
  have h2 : ((2 : ZMod (q sl)) ^ 16) = 0 := by cases sl <;> decide
  simp only [decodeSignedEntry]
  split_ifs with h
  · push_cast; ring
  · push_cast; rw [h2]; ring

set_option maxHeartbeats 4000000 in
/-- Cell formula for `decodeSignedMatrix`: cell `(i,j)` decodes the 2-byte
    little-endian signed entry at offset `2*(i*n2+j)`. -/
theorem decodeSignedMatrix_getElem (sl : SecurityLevel) {n1 n2 : ℕ}
    (data : 𝔹 (2 * n1 * n2)) (i j : ℕ) (hi : i < n1) (hj : j < n2) :
    ((decodeSignedMatrix sl data)[i]'hi)[j]'hj =
      decodeSignedEntry sl (Spec.slice data (2 * (i * n2 + j)) 2 (by
        have := Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 j n1 hi hj; grind)) := by
  unfold decodeSignedMatrix
  simp only [_root_.Id.run, Aeneas.SRRange.forIn'_eq_forIn'_range',
             Aeneas.SRRange.size, bind_pure, pure_bind,
             List.forIn'_pure_yield_eq_foldl, Spec.FrodoKEM.MatrixQ.update,
             Nat.div_one, tsub_zero, add_tsub_cancel_right]
  simp only [pure]
  have h_outer_bound : ∀ x ∈ List.range' 0 n1, x < n1 := by
    intro x hx; have := List.mem_range'_1.mp hx; grind
  have h_inner_bound : ∀ x ∈ List.range' 0 n2, x < n2 := by
    intro x hx; have := List.mem_range'_1.mp hx; grind
  have h_i_mem : i ∈ List.range' 0 n1 := by apply List.mem_range'_1.mpr; grind
  have h_j_mem : j ∈ List.range' 0 n2 := by apply List.mem_range'_1.mpr; grind
  rw [encode_triple_foldl_get (n := n1) (m := n2) i j hi hj
        h_outer_bound h_inner_bound h_i_mem h_j_mem
        (g := fun (x : {a // a ∈ List.range' 0 n1}) (x_1 : {a // a ∈ List.range' 0 n2}) =>
          decodeSignedEntry sl (Spec.slice data (2 * (x.val * n2 + x_1.val)) 2 (by
            have hx := h_outer_bound _ x.property
            have hx1 := h_inner_bound _ x_1.property
            have := Spec.FrodoKEM.Bounds.idx_mul_add_lt x.val n2 x_1.val n1 hx hx1; grind)))]

set_option maxHeartbeats 2000000 in
/-- **Bridge 3 (matrix)**: the U16 matrix produced by `bytes_to_u16_le`
    (raw little-endian) projects via `toMatrixQ` to `decodeSignedMatrix`. -/
theorem bytes_to_u16_le_toMatrixQ (sl : SecurityLevel) {n1 n2 : ℕ}
    (s_bytes : Slice Std.U8) (result : Slice Std.U16)
    (h_sb : s_bytes.length = 2 * n1 * n2)
    (h_res : result.length = n1 * n2)
    (h_elem : ∀ k, k < n1 * n2 →
      (result.val[k]!).val = (s_bytes.val[2*k]!).val + 256 * (s_bytes.val[2*k+1]!).val) :
    toMatrixQ sl (sliceToMatrixU16 result h_res) =
      decodeSignedMatrix sl (s_bytes.toSpec (2 * n1 * n2) h_sb) := by
  have hsb_len : s_bytes.val.length = 2 * n1 * n2 := h_sb
  have hres_len : result.val.length = n1 * n2 := h_res
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have hk_lt : i * n2 + j < n1 * n2 :=
    Spec.FrodoKEM.Bounds.idx_mul_add_lt i n2 j n1 hi hj
  have h2k : 2 * (i*n2+j) < 2*n1*n2 := by
    rw [show (2:ℕ)*n1*n2 = 2*(n1*n2) from by ring]; omega
  have h2k1 : 2 * (i*n2+j) + 1 < 2*n1*n2 := by
    rw [show (2:ℕ)*n1*n2 = 2*(n1*n2) from by ring]; omega
  rw [toMatrixQ_getElem, sliceToMatrixU16_getElem _ _ _ hk_lt, u16ToZq_natCast]
  rw [decodeSignedMatrix_getElem sl _ i j hi hj, decodeSignedEntry_eq_natCast]
  -- Convert []' to []! to use h_elem
  rw [show (result.val[i*n2+j]'(by rw [hres_len]; exact hk_lt)) = result.val[i*n2+j]! from
        (getElem!_pos result.val (i*n2+j) (by rw [hres_len]; exact hk_lt)).symm]
  rw [h_elem (i*n2+j) hk_lt]
  congr 1
  have hslice0 : (Spec.slice (s_bytes.toSpec (2*n1*n2) h_sb) (2*(i*n2+j)) 2 (by grind))[0].val
      = (s_bytes.val[2*(i*n2+j)]!).val := by
    rw [getElem!_pos s_bytes.val (2*(i*n2+j)) (by rw [hsb_len]; exact h2k)]
    simp [Spec.slice, Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn]
  have hslice1 : (Spec.slice (s_bytes.toSpec (2*n1*n2) h_sb) (2*(i*n2+j)) 2 (by grind))[1].val
      = (s_bytes.val[2*(i*n2+j)+1]!).val := by
    rw [getElem!_pos s_bytes.val (2*(i*n2+j)+1) (by rw [hsb_len]; exact h2k1)]
    simp [Spec.slice, Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn]
  rw [hslice0, hslice1]; ring

set_option maxHeartbeats 2000000 in
/-- **Bridge 2 (mul_bs matrix)**: `frodo_mul_bs(b, s)` projects via `toMatrixQ`
    to the matrix product `toMatrixQ(b) · toMatrixQ(s)ᵀ`. With `b = B'` and
    `s = Sᵀ`, this is `B' · S`. Parallels `frodo_sub_spec_ext`. -/
theorem frodo_mul_bs_toMatrixQ (p : Spec.FrodoKEM.Params)
    (out b s : Slice Std.U16)
    (h_out : out.length = nbar * nbar)
    (h_b : b.length = nbar * n p.sl)
    (h_s : s.length = nbar * n p.sl) :
    frodokem.frodo_mul_bs p.Inst out b s
      ⦃ out' => ∃ (h_len : out'.length = nbar * nbar),
          toMatrixQ p.sl (sliceToMatrixU16 out' h_len) =
            (toMatrixQ p.sl (sliceToMatrixU16 b h_b)) *
              (toMatrixQ p.sl (sliceToMatrixU16 s h_s))ᵀ ⦄ := by
  step with frodo_mul_bs.spec p out b s h_out h_b h_s as ⟨ out', h_out'_len, h_cells ⟩
  refine ⟨h_out'_len, ?_⟩
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have hnbar : nbar = 8 := nbar_eq_8
  have hk : i * nbar + j < nbar * nbar := Spec.FrodoKEM.Bounds.idx_mul_add_lt i nbar j nbar hi hj
  have hk_out : i * nbar + j < out'.length := by rw [h_out'_len]; exact hk
  rw [toMatrixQ_getElem, sliceToMatrixU16_getElem _ _ _ hk]
  have hc := h_cells (i * nbar + j) hk
  have hdiv : (i * nbar + j) / nbar = i := by rw [hnbar]; omega
  have hmod : (i * nbar + j) % nbar = j := by rw [hnbar]; omega
  simp only [hdiv, hmod] at hc
  have hconv : out'.val[i*nbar+j]'(by
      rw [show out'.val.length = out'.length from rfl, h_out'_len]; exact hk)
      = out'[i*nbar+j]'hk_out := rfl
  rw [hconv, hc, MatrixQ_mul_getElem]
  unfold dotZqFull
  apply Finset.sum_congr rfl
  intro k _
  rw [MatrixQ_transpose_getElem]
  rfl

/-- The decoded message `u'` from §7.3 step 8:
    u' = bitsToBytes(Decode(C - B' * S)).
    Takes `ct_12` (c1‖c2 portion of CT) and `s_bytes` (S^T portion of SK). -/
noncomputable def decapsDecodeMsg (p : Spec.FrodoKEM.Params)
    (ct_12 : 𝔹 (c1Len p + c2Len p)) (s_bytes : 𝔹 (stLen p)) : 𝔹 (ssLen p) :=
  let ST := decodeSignedMatrix p s_bytes
  let S := STᵀ
  let c1 := Spec.slice ct_12 0 (c1Len p)
  let c2 := Spec.slice ct_12 (c1Len p) (c2Len p)
  let B' := Unpack p.sl c1
  let C := Unpack p.sl c2
  let M := C - B' * S
  bitsToBytes ((Decode p M).cast (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))

/-- The re-derived key `k'` from §7.3 step 9:
    k' = slice(SHAKE(pkh ‖ u' ‖ salt), lenSE/8, ssLen). -/
noncomputable def decapsK' (p : Spec.FrodoKEM.Params)
    (pkh : 𝔹 (ssLen p)) (u' : 𝔹 (ssLen p)) (salt : 𝔹 (lensalt p / 8)) :
    𝔹 (ssLen p) :=
  let input : 𝔹 (ssLen p + ssLen p + lensalt p / 8) := pkh ‖ u' ‖ salt
  let hash_out := SHAKE p.sl input (lenSE p + lensec p)
  Spec.slice hash_out (lenSE p / 8) (ssLen p) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind)

/-- The final shared secret from §7.3 step 13:
    ss = SHAKE(ct ‖ kHat) where kHat = if B'=B'' ∧ C=C' then k' else s. -/
noncomputable def decapsSS (p : Spec.FrodoKEM.Params)
    (ct : 𝔹 (ctLen p)) (kHat : 𝔹 (ssLen p)) : 𝔹 (ssLen p) :=
  let input : 𝔹 (ctLen p + ssLen p) := ct ‖ kHat
  (SHAKE p.sl input (lensec p)).cast (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> simp [lensec, ssLen])

/-- seedSE' from §7.3 step 9: first half of SHAKE(pkh ‖ u' ‖ salt). -/
noncomputable def decapsSeedSE' (p : Spec.FrodoKEM.Params)
    (pkh : 𝔹 (ssLen p)) (u' : 𝔹 (ssLen p)) (salt : 𝔹 (lensalt p / 8)) :
    𝔹 (lenSE p / 8) :=
  let input : 𝔹 (ssLen p + ssLen p + lensalt p / 8) := pkh ‖ u' ‖ salt
  let hash_out := SHAKE p.sl input (lenSE p + lensec p)
  Spec.slice hash_out 0 (lenSE p / 8) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind)

/-- The SHAKE random tape `r` from §7.3 step 10. -/
noncomputable def decapsTape (p : Spec.FrodoKEM.Params)
    (seedSE' : 𝔹 (lenSE p / 8)) :
    𝔹 (2 * (2 * n p * nbar + nbar * nbar)) :=
  let input : 𝔹 (1 + lenSE p / 8) := #v[(0x96 : Byte)] ‖ seedSE'
  (SHAKE p.sl input (16 * (2 * n p * nbar + nbar * nbar))).cast (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind)

/-- Re-encrypted B'' from §7.3 step 10:
    B'' = S' * A + E' where S', E' are sampled from `r`. -/
noncomputable def decapsB'' (p : Spec.FrodoKEM.Params)
    (seedA : 𝔹 16) (seedSE' : 𝔹 (lenSE p / 8)) :
    MatrixQ nbar (n p) (q p) :=
  let r := decapsTape p seedSE'
  let S' := SampleMatrix p.sl (Spec.slice r 0 (2 * nbar * n p) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))
  let E' := SampleMatrix p.sl (Spec.slice r (2 * nbar * n p) (2 * nbar * n p) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))
  let A := Gen p seedA
  S' * A + E'

/-- Re-encrypted C' from §7.3 step 10:
    C' = S' * B + E'' + Encode(u'). -/
noncomputable def decapsC' (p : Spec.FrodoKEM.Params)
    (b : 𝔹 (bLen p)) (seedSE' : 𝔹 (lenSE p / 8))
    (u' : 𝔹 (ssLen p)) :
    MatrixQ nbar nbar (q p) :=
  let r := decapsTape p seedSE'
  let S' := SampleMatrix p.sl (Spec.slice r 0 (2 * nbar * n p) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))
  let E'' := SampleMatrix p.sl (Spec.slice r (2 * 2 * nbar * n p) (2 * nbar * nbar) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))
  let B := Unpack p.sl b
  let V := S' * B + E''
  V + Encode p ((bytesToBits u').cast (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))

/-! ## Phase specs

Each fold helper gets an `@[local step]` theorem with a full
functional-correctness postcondition.  The postconditions mirror
the spec `Decapsulate` step-by-step. -/

/-! ### Sub-function spec: decaps_loop0 (QMASK masking of Bpp) -/

/-- **`frodokem_decaps_loop0`** — masks each element of `ep` (Bpp) with
    QMASK.  The masking is a no-op on the `toMatrixQ` projection (`u16ToZq`
    ignores bits above D), so the matrix-level value is preserved.

    FC: `ep'.length = ep.length` and the matrix-level projection is
    unchanged after masking. -/
@[step]
theorem frodokem_decaps_loop0.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (iter : core.ops.range.Range Std.Usize) (ep : Slice Std.U16)
    (h_end : iter.end.val ≤ ep.length) :
    frodokem.frodokem_decaps_loop0 p.Inst iter ep
    ⦃ ep' =>
      ep'.length = ep.length ∧
      -- Matrix-level: toMatrixQ is preserved (QMASK masking is a no-op on Zq)
      (∀ (h_ep : ep.length = nbar * n p.sl) (h_ep' : ep'.length = nbar * n p.sl),
        toMatrixQ p.sl (sliceToMatrixU16 ep' h_ep') =
          toMatrixQ p.sl (sliceToMatrixU16 ep h_ep)) ∧
      -- Preservation: indices before the cursor are untouched by this loop
      (∀ j, j < iter.start.val → ep'.val[j]! = ep.val[j]!) ∧
      -- Bound: every processed cell is masked to `< 2^D` (QMASK = 2^D - 1)
      (∀ k, iter.start.val ≤ k → k < iter.end.val → (ep'.val[k]!).val < 2 ^ D p.sl)
    ⦄ := by
  unfold frodokem.frodokem_decaps_loop0
  by_cases hlt : iter.start.val < iter.end.val
  · -- some: one iteration + recursive call
    let* ⟨ _i, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, h_i1 ⟩   -- index_usize
    step as ⟨ i2, h_i2 ⟩   -- QMASK
    step as ⟨ i3, h_i3 ⟩   -- AND
    step as ⟨ s, h_s ⟩     -- update
    -- Recursive call
    have h_iter1_end : iter1.end.val ≤ s.length := by rw [hend']; agrind
    step with frodokem_decaps_loop0.spec p h_std h_aes iter1 s h_iter1_end
    have h_s_len : s.length = ep.length := by rw [h_s, Slice.set_length]
    refine ⟨by rw [ep'_post1, h_s_len], ?_, ?_, ?_⟩
    · -- Matrix-level invariant
      intro h_ep h_ep'
      have h_s_shape : wfMatrixShape s nbar (n p.sl) := by
        show s.length = nbar * n p.sl; rw [h_s_len]; exact h_ep
      rw [ep'_post2 h_s_shape h_ep']
      apply Vector.ext; intro a ha
      apply Vector.ext; intro b hb
      have hk_lt : a * n p.sl + b < nbar * n p.sl :=
        Spec.FrodoKEM.Bounds.idx_mul_add_lt a (n p.sl) b nbar ha hb
      rw [toMatrixQ_getElem, toMatrixQ_getElem,
          sliceToMatrixU16_getElem _ _ _ hk_lt, sliceToMatrixU16_getElem _ _ _ hk_lt]
      have h_sval : s.val = ep.val.set iter.start.val i3 := by rw [h_s, Slice.set_val_eq]
      have hbound : a * n p.sl + b < (ep.val.set iter.start.val i3).length := by
        rw [List.length_set]; show a * n p.sl + b < ep.length; rw [h_ep]; exact hk_lt
      rw [show s.val[a * n p.sl + b] = (ep.val.set iter.start.val i3)[a * n p.sl + b]'hbound from by
        simp only [h_sval]]
      rw [List.getElem_set]
      split
      · rename_i h_eq
        have hi3 : i3 = i1 &&& i2 := UScalar.val_eq_imp_iff.mpr h_i3
        rw [hi3, h_i1]
        have h_idx : (↑ep : List U16)[iter.start.val]'(by rw [h_eq]; rw [← h_ep] at hk_lt; exact hk_lt) =
            (↑ep : List U16)[a * n p.sl + b]'(by rw [← h_ep] at hk_lt; exact hk_lt) := by
          congr 1
        rw [h_idx]
        exact u16ToZq_and_qmask p.sl _ i2 h_i2
      · rfl
    · -- Preservation: j < iter.start
      intro j hj
      have hj1 : j < iter1.start.val := by rw [hstart']; omega
      rw [ep'_post3 j hj1, h_s, Slice.set_val_eq]
      have hjne : j ≠ iter.start.val := by omega
      simp_lists [hjne]
    · -- Bound: iter.start ≤ k < iter.end
      intro k hk1 hk2
      by_cases hk_eq : k = iter.start.val
      · subst hk_eq
        rw [ep'_post3 iter.start.val (by rw [hstart']; omega), h_s, Slice.set_val_eq]
        have hstart_lt : iter.start.val < ep.val.length := by
          show iter.start.val < ep.length; agrind
        simp_lists
        have hi3 : i3 = i1 &&& i2 := UScalar.val_eq_imp_iff.mpr h_i3
        rw [hi3]
        exact U16.and_qmask_val_lt p.sl i1 i2 h_i2
      · have hk1' : iter1.start.val ≤ k := by rw [hstart']; omega
        have hk2' : k < iter1.end.val := by rw [hend']; exact hk2
        exact ep'_post4 k hk1' hk2'
  · -- none: loop terminates immediately
    have hge : iter.start.val ≥ iter.end.val := by grind
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only []
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro h_ep h_ep'; rfl
    · intro j hj; rfl
    · intro k hk1 hk2; omega
  termination_by iter.end.val - iter.start.val
  decreasing_by
    simp_all only []
    have := Slice.length_ineq ep
    grind

/-! ### Sub-function spec: decaps_loop1 (QMASK masking of Cp) -/

/-- **`frodokem_decaps_loop1`** — masks each element of `epp` (Cp) with
    QMASK.  Structurally identical to `frodokem_decaps_loop0`, but the
    matrix-preservation clause is stated at the `nbar × nbar` shape (Cp is
    a `NBAR × NBAR` matrix).  This is the reduction sink that re-establishes
    `< 2 ^ D` after `frodo_add` runs unreduced (deferred mod-q). -/
@[step]
theorem frodokem_decaps_loop1.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (iter : core.ops.range.Range Std.Usize) (ep : Slice Std.U16)
    (h_end : iter.end.val ≤ ep.length) :
    frodokem.frodokem_decaps_loop1 p.Inst iter ep
    ⦃ ep' =>
      ep'.length = ep.length ∧
      -- Matrix-level: toMatrixQ is preserved (QMASK masking is a no-op on Zq)
      (∀ (h_ep : ep.length = nbar * nbar) (h_ep' : ep'.length = nbar * nbar),
        toMatrixQ p.sl (sliceToMatrixU16 ep' h_ep') =
          toMatrixQ p.sl (sliceToMatrixU16 ep h_ep)) ∧
      -- Preservation: indices before the cursor are untouched by this loop
      (∀ j, j < iter.start.val → ep'.val[j]! = ep.val[j]!) ∧
      -- Bound: every processed cell is masked to `< 2^D` (QMASK = 2^D - 1)
      (∀ k, iter.start.val ≤ k → k < iter.end.val → (ep'.val[k]!).val < 2 ^ D p.sl)
    ⦄ := by
  unfold frodokem.frodokem_decaps_loop1
  by_cases hlt : iter.start.val < iter.end.val
  · -- some: one iteration + recursive call
    let* ⟨ _i, iter1, hsome, hstart', hend' ⟩ ← Aeneas.Std.IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, h_i1 ⟩   -- index_usize
    step as ⟨ i2, h_i2 ⟩   -- QMASK
    step as ⟨ i3, h_i3 ⟩   -- AND
    step as ⟨ s, h_s ⟩     -- update
    -- Recursive call
    have h_iter1_end : iter1.end.val ≤ s.length := by rw [hend']; agrind
    step with frodokem_decaps_loop1.spec p h_std h_aes iter1 s h_iter1_end
    have h_s_len : s.length = ep.length := by rw [h_s, Slice.set_length]
    refine ⟨by rw [ep'_post1, h_s_len], ?_, ?_, ?_⟩
    · -- Matrix-level invariant
      intro h_ep h_ep'
      have h_s_shape : wfMatrixShape s nbar nbar := by
        show s.length = nbar * nbar; rw [h_s_len]; exact h_ep
      rw [ep'_post2 h_s_shape h_ep']
      apply Vector.ext; intro a ha
      apply Vector.ext; intro b hb
      have hk_lt : a * nbar + b < nbar * nbar :=
        Spec.FrodoKEM.Bounds.idx_mul_add_lt a nbar b nbar ha hb
      rw [toMatrixQ_getElem, toMatrixQ_getElem,
          sliceToMatrixU16_getElem _ _ _ hk_lt, sliceToMatrixU16_getElem _ _ _ hk_lt]
      have h_sval : s.val = ep.val.set iter.start.val i3 := by rw [h_s, Slice.set_val_eq]
      have hbound : a * nbar + b < (ep.val.set iter.start.val i3).length := by
        rw [List.length_set]; show a * nbar + b < ep.length; rw [h_ep]; exact hk_lt
      rw [show s.val[a * nbar + b] = (ep.val.set iter.start.val i3)[a * nbar + b]'hbound from by
        simp only [h_sval]]
      rw [List.getElem_set]
      split
      · rename_i h_eq
        have hi3 : i3 = i1 &&& i2 := UScalar.val_eq_imp_iff.mpr h_i3
        rw [hi3, h_i1]
        have h_idx : (↑ep : List U16)[iter.start.val]'(by rw [h_eq]; rw [← h_ep] at hk_lt; exact hk_lt) =
            (↑ep : List U16)[a * nbar + b]'(by rw [← h_ep] at hk_lt; exact hk_lt) := by
          congr 1
        rw [h_idx]
        exact u16ToZq_and_qmask p.sl _ i2 h_i2
      · rfl
    · -- Preservation: j < iter.start
      intro j hj
      have hj1 : j < iter1.start.val := by rw [hstart']; omega
      rw [ep'_post3 j hj1, h_s, Slice.set_val_eq]
      have hjne : j ≠ iter.start.val := by omega
      simp_lists [hjne]
    · -- Bound: iter.start ≤ k < iter.end
      intro k hk1 hk2
      by_cases hk_eq : k = iter.start.val
      · subst hk_eq
        rw [ep'_post3 iter.start.val (by rw [hstart']; omega), h_s, Slice.set_val_eq]
        have hstart_lt : iter.start.val < ep.val.length := by
          show iter.start.val < ep.length; agrind
        simp_lists
        have hi3 : i3 = i1 &&& i2 := UScalar.val_eq_imp_iff.mpr h_i3
        rw [hi3]
        exact U16.and_qmask_val_lt p.sl i1 i2 h_i2
      · have hk1' : iter1.start.val ≤ k := by rw [hstart']; omega
        have hk2' : k < iter1.end.val := by rw [hend']; exact hk2
        exact ep'_post4 k hk1' hk2'
  · -- none: loop terminates immediately
    have hge : iter.start.val ≥ iter.end.val := by grind
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.IteratorRange_next_none
    rw [hnone]; simp only []
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro h_ep h_ep'; rfl
    · intro j hj; rfl
    · intro k hk1 hk2; omega
  termination_by iter.end.val - iter.start.val
  decreasing_by
    simp_all only []
    have := Slice.length_ineq ep
    grind

/-! ### Phase specs -/

/-- **`decaps_parse`** — parse CT into `(ct_12, salt)` and SK into
    `(s_sec, pk, s_bytes, pkh)`, then split pk into `(seed_a, pk_b)`.
    Returns `(ct_12, salt, BYTES_LENSEC, s_sec, N, s_bytes, pkh, seed_a, pk_b)`. -/
@[local step]
private theorem decaps_parse.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (ciphertext secret_key : Slice Std.U8)
    (h_ct : ciphertext.length = ctLen p)
    (h_sk : secret_key.length = skLen p) :
    decaps_parse p.Inst ciphertext secret_key
    ⦃ ct_12 salt i3 s_sec i5 s_bytes pkh seed_a pk_b =>
      -- Sizes
      i3.val = ssLen p ∧
      i5.val = n p ∧
      -- ct_12 = c1 ‖ c2 (first c1Len + c2Len bytes of CT)
      ct_12.length = c1Len p + c2Len p ∧
      ct_12.val = ciphertext.val.take (c1Len p + c2Len p) ∧
      -- salt = last lensalt/8 bytes of CT
      salt.length = lensalt p / 8 ∧
      salt.val = ciphertext.val.drop (c1Len p + c2Len p) ∧
      -- s_sec = first ssLen bytes of SK
      s_sec.length = ssLen p ∧
      s_sec.val = secret_key.val.take (ssLen p) ∧
      -- seed_a = first 16 bytes of pk (offset ssLen, length 16)
      seed_a.length = 16 ∧
      seed_a.val = (secret_key.val.drop (ssLen p)).take 16 ∧
      -- pk_b = next bLen bytes of pk
      pk_b.length = bLen p ∧
      pk_b.val = (secret_key.val.drop (ssLen p + 16)).take (bLen p) ∧
      -- s_bytes = S^T bytes
      s_bytes.length = stLen p ∧
      s_bytes.val = (secret_key.val.drop (ssLen p + pkLen p)).take (stLen p) ∧
      -- pkh = last ssLen bytes of SK
      pkh.length = ssLen p ∧
      pkh.val = (secret_key.val.drop (ssLen p + pkLen p + stLen p)).take (ssLen p)
    ⦄ := by
  unfold decaps_parse
  have h_refines : ParamsRefines p.Inst p := by
    rcases p with ⟨sl, var, prg⟩; cases h_std; cases h_aes
    cases sl <;> [exact .r640; exact .r976; exact .r1344]
  step*
  -- Close the big conjunction from step* hypotheses
  -- Most conjuncts follow from substing the Inst_*.spec_p equalities
  have h_nbar := NBAR_val
  have h_bsa := BYTES_SEED_A_val
  -- The goals are sizes (agrind) and byte equalities (list take/drop/slice)
  -- Sizes: bytesLensec = ssLen, ctLen = c1Len + c2Len + lensalt/8, etc.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ↑i3 = ssLen p.sl (i3 = bytesLensec = lensec/8 = ssLen)
  · simp only [ssLen, bytesLensec] at *; agrind
  -- 2. ↑i5 = n p.sl
  · agrind
  -- 3. ct_12.length = c1Len + c2Len
  · agrind
  -- 4. ↑ct_12 = List.take (c1Len + c2Len) ↑ciphertext
  · rw [ct_12_post3, i2_post, i_post, i1_post]
  -- 5. salt.length = lensalt p / 8
  · simp only [ctLen] at h_ct; agrind
  -- 6. ↑salt = List.drop (c1Len + c2Len) ↑ciphertext
  · rw [ct_12_post4, i2_post, i_post, i1_post]
  -- 7. s_sec.length = ssLen p.sl
  · simp only [ssLen, bytesLensec] at *; agrind
  -- 8. ↑s_sec = List.take (ssLen) ↑secret_key
  · simp only [ssLen, bytesLensec] at *; rw [s_sec_post3]; agrind
  -- 9. seed_a.length = 16
  · agrind
  -- 10. seed_a.val = (drop ssLen sk).take 16
  --     seed_a = take 16 (take pkLen (drop bytesLensec sk)), bytesLensec = ssLen, 16 ≤ pkLen
  · rw [seed_a_post3, pk_post3, s_sec_post4, List.take_take, i4_post]
    simp only [ssLen, bytesLensec] at i3_post ⊢
    rw [i3_post, h_bsa]
    have h_pk : (16 : ℕ) ≤ pkLen p.sl := by simp only [pkLen]; agrind
    rw [Nat.min_eq_left h_pk]
  -- 11. pk_b.length = bLen p.sl
  · agrind
  -- 12. pk_b.val = (drop (ssLen+16) sk).take bLen
  --     pk_b = drop 16 (take pkLen (drop ssLen sk))
  · rw [seed_a_post4, pk_post3, s_sec_post4, List.drop_take, List.drop_drop]
    simp only [ssLen, bytesLensec, pkLen, bLen, h_bsa] at *
    congr 2 <;> agrind
  -- 13. s_bytes.length = stLen p.sl
  · simp only [stLen] at *; agrind
  -- 14. s_bytes.val = (drop (ssLen+pkLen) sk).take stLen
  --     s_bytes = take s_bytes_len (drop pkLen (drop ssLen sk))
  · rw [s_bytes_post3, pk_post4, s_sec_post4, List.drop_drop]
    simp only [ssLen, bytesLensec, pkLen, stLen] at *
    congr 2 <;> agrind
  -- 15. pkh.length = ssLen p.sl
  · simp only [ssLen, bytesLensec, stLen, skLen, pkLen, bLen] at *; agrind
  -- 16. pkh.val = (drop (ssLen+pkLen+stLen) sk).take ssLen
  --     pkh = drop s_bytes_len (drop pkLen (drop ssLen sk)) = drop (stLen+pkLen+ssLen) sk
  · have h_drops : (pkh : List U8) = secret_key.val.drop (ssLen p.sl + pkLen p.sl + stLen p.sl) := by
      rw [s_bytes_post4, pk_post4, s_sec_post4, List.drop_drop, List.drop_drop]
      congr 1
      simp only [ssLen, bytesLensec, pkLen, stLen] at *
      agrind
    rw [h_drops, List.take_of_length_le]
    simp only [List.length_drop]
    simp only [ssLen, bytesLensec, stLen, skLen, pkLen, bLen] at *
    agrind

/-- `bitsToBytes` commutes with a `Vector.cast` that only adjusts the byte count. -/
theorem bitsToBytes_cast {ℓ ℓ' : ℕ} (h : 8*ℓ = 8*ℓ') (v : Vector Bool (8*ℓ)) :
    bitsToBytes (Vector.cast h v) = Vector.cast (show ℓ = ℓ' by omega) (bitsToBytes v) := by
  have hl : ℓ = ℓ' := by omega
  subst hl
  simp

/-- Two `SHAKE` calls with equal inputs and equal output-bit lengths produce
equal (cast) byte vectors. -/
theorem SHAKE_cast_eq_local
    (sl : SecurityLevel) {l1 l2 : ℕ}
    {A1 : 𝔹 l1} {A2 : 𝔹 l2} (h_A : A1.toArray = A2.toArray)
    {n1 n2 : ℕ} (h_n : n1 = n2)
    {m : ℕ} (h_cast1 : n1 / 8 = m) (h_cast2 : n2 / 8 = m) :
    (SHAKE sl A1 n1).cast h_cast1 = (SHAKE sl A2 n2).cast h_cast2 := by
  have h_l : l1 = l2 := by
    have h1 : A1.toArray.size = l1 := A1.size_toArray
    have h2 : A2.toArray.size = l2 := A2.size_toArray
    rw [h_A] at h1; rw [← h1, h2]
  subst h_l; subst h_n
  have : A1 = A2 := Vector.toArray_inj.mp h_A
  rw [this]


/-- **`decaps_decrypt`** — unpack ct_12 → split into (B', C_mat),
    decode S^T from s_bytes, compute M = S·B' - C, u' = Decode(M).
    Returns `(NBAR², B', C_mat, back_fn_up, u')`.

    FC: the decoded message `s10` equals the spec's intermediate `u'`
    from §7.3, step 8. The matrices `bp` and `c_mat` equal the spec's
    Unpack results. -/
@[local step]
private theorem decaps_decrypt.spec
    (p : Spec.FrodoKEM.Params)
    (ct_12 : Slice Std.U8) (i3 i5 : Usize) (s_bytes : Slice Std.U8)
    (h_ct12_len : ct_12.length = c1Len p + c2Len p)
    (h_i3 : i3.val = ssLen p) (h_i5 : i5.val = n p)
    (h_sbytes_len : s_bytes.length = stLen p) :
    decaps_decrypt p.Inst ct_12 i3 i5 s_bytes
    ⦃ i8 bp c_mat deref_mut_back1 s10 =>
      -- Structural
      i8.val = nbar * nbar ∧
      bp.length = n p * nbar ∧
      c_mat.length = nbar * nbar ∧
      s10.length = ssLen p ∧
      -- Back-fn contract: round-trip preserves data and length
      (alloc.vec.Vec.deref (deref_mut_back1 s10)).val = s10.val ∧
      (alloc.vec.Vec.deref (deref_mut_back1 s10)).length = s10.length ∧
      -- FC: bp = Unpack(c1), c_mat = Unpack(c2)
      ∃ (h_bp : bp.length = nbar * n p.sl)
        (h_c : c_mat.length = nbar * nbar),
        toMatrixQ p.sl (sliceToMatrixU16 bp h_bp) =
          Unpack p.sl (Spec.slice (ct_12.toSpec (c1Len p + c2Len p) h_ct12_len)
                         0 (c1Len p)) ∧
        toMatrixQ p.sl (sliceToMatrixU16 c_mat h_c) =
          Unpack p.sl (Spec.slice (ct_12.toSpec (c1Len p + c2Len p) h_ct12_len)
                         (c1Len p) (c2Len p)) ∧
        (∀ k (hk : k < nbar * n p.sl),
          (bp.val[k]'(by rw [show bp.val.length = bp.length from rfl, h_bp]; exact hk)).val < 2 ^ D p.sl) ∧
        (∀ k (hk : k < nbar * nbar),
          (c_mat.val[k]'(by rw [show c_mat.val.length = c_mat.length from rfl, h_c]; exact hk)).val < 2 ^ D p.sl) ∧
      -- FC: s10 = decoded message u'
      ∃ (h_s10 : s10.length = ssLen p),
        s10.toSpec (ssLen p) h_s10 =
          decapsDecodeMsg p (ct_12.toSpec (c1Len p + c2Len p) h_ct12_len)
                            (s_bytes.toSpec (stLen p) h_sbytes_len)
    ⦄ := by
  unfold decaps_decrypt
  have hnbar : nbar = 8 := nbar_eq_8
  have hNBAR : (frodokem.NBAR).val = 8 := NBAR_val
  -- prefix: i7, i8, i9, from_elem, deref_mut
  step as ⟨i7, h_i7⟩
  step as ⟨i8, h_i8⟩
  step as ⟨i9, h_i9⟩
  step as ⟨unpacked, h_unp, h_unp_len⟩
  step as ⟨s, deref_mut_back, h_s, h_s_len, h_back_val, h_back_len⟩
  -- length / divisibility facts for frodo_unpack
  have h_slen : s.length = nbar * (n p.sl + nbar) := by
    rw [h_s_len, h_unp_len, h_i9, h_i7, h_i8, hNBAR, h_i5, hnbar]; ring
  have h_inlen : ct_12.length = D p.sl * nbar * (n p.sl + nbar) / 8 := by
    rw [h_ct12_len]
    simp only [c1Len, c2Len, hnbar]
    have e1 : D p.sl * 8 * n p.sl / 8 = D p.sl * n p.sl := by
      rw [show D p.sl * 8 * n p.sl = 8 * (D p.sl * n p.sl) from by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
    have e2 : D p.sl * 8 * 8 / 8 = D p.sl * 8 := by
      rw [show D p.sl * 8 * 8 = 8 * (D p.sl * 8) from by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
    have e3 : D p.sl * 8 * (n p.sl + 8) / 8 = D p.sl * (n p.sl + 8) := by
      rw [show D p.sl * 8 * (n p.sl + 8) = 8 * (D p.sl * (n p.sl + 8)) from by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
    rw [e1, e2, e3]; ring
  have h_8 : 8 ∣ D p.sl * nbar * (n p.sl + nbar) := by
    rw [hnbar]; exact ⟨D p.sl * (n p.sl + 8), by ring⟩
  have h_n2pos : 0 < n p.sl + nbar := by rw [hnbar]; omega
  step with frodo_unpack.spec p s ct_12 nbar (n p.sl + nbar)
    (by rw [hnbar]; norm_num) h_n2pos h_slen h_inlen h_8
    as ⟨s1, h_s1len, h_s1up, h_s1bd⟩
  -- i10 = i5 * NBAR = nbar * n
  step as ⟨i10, h_i10⟩
  have h_i10val : i10.val = nbar * n p.sl := by rw [h_i10, hNBAR, h_i5, hnbar]; ring
  -- split_at (deref_mut_back s1).deref into bp, c_mat
  step as ⟨bp, c_mat, h_bp_len, h_cmat_len, h_bp_val, h_cmat_val⟩
  · -- precondition: i10 ≤ (deref_mut_back s1).deref.length
    rw [show (deref_mut_back s1).deref.length = s1.length from by
          rw [alloc.vec.Vec.deref]; exact h_back_len s1]
    rw [h_s1len, h_i10val, hnbar]; omega
  -- (deref_mut_back s1).deref.val = s1.val
  have h_src_val : (deref_mut_back s1).deref.val = s1.val := by
    rw [alloc.vec.Vec.deref]; exact h_back_val s1
  -- bytes_to_u16_le s_bytes
  step as ⟨s_mat, h_smat_len, h_smat_cell⟩
  -- to_slice_mut of m_mat (64-array)
  step as ⟨s3, to_slice_mut_back, h_s3_val, h_s3_back⟩
  have h_s3_len : s3.length = nbar * nbar := by
    rw [show s3.length = s3.val.length from rfl, h_s3_val, hnbar]; simp
  have h_bp_len' : bp.length = nbar * n p.sl := by rw [h_bp_len, h_i10val]
  have h_cmat_len' : c_mat.length = nbar * nbar := by
    rw [h_cmat_len, show (deref_mut_back s1).deref.length = s1.length from by
          rw [alloc.vec.Vec.deref]; exact h_back_len s1, h_s1len, h_i10val, hnbar]; omega
  have hsb2 : s_bytes.val.length = 2 * (nbar * n p.sl) := by
    rw [show s_bytes.val.length = s_bytes.length from rfl, h_sbytes_len]; simp only [stLen]; ring
  have hsm2 : s_mat.val.length = nbar * n p.sl := by
    rw [h_smat_len, show s_bytes.length = 2 * (nbar * n p.sl) from by
          rw [h_sbytes_len]; simp only [stLen]; ring, Nat.mul_div_cancel_left _ (by norm_num)]
  have h_smat_dlen : (s_mat.deref).length = nbar * n p.sl := by
    rw [show (s_mat.deref).length = s_mat.val.length from rfl, hsm2]
  -- s_mat matrix identity
  have hcell : ∀ k, k < nbar * n p.sl →
      ((s_mat.deref).val[k]!).val = (s_bytes.val[2*k]!).val + 256 * (s_bytes.val[2*k+1]!).val := by
    intro k hk
    have hk' : k < s_mat.val.length := by rw [hsm2]; exact hk
    have h2k : 2*k < s_bytes.val.length := by rw [hsb2]; omega
    have h2k1 : 2*k+1 < s_bytes.val.length := by rw [hsb2]; omega
    rw [show (s_mat.deref).val = s_mat.val from rfl,
        getElem!_pos s_mat.val k hk', getElem!_pos s_bytes.val (2*k) h2k,
        getElem!_pos s_bytes.val (2*k+1) h2k1]
    exact h_smat_cell k hk'
  have h_smat_mat : toMatrixQ p.sl (sliceToMatrixU16 (s_mat.deref) h_smat_dlen)
      = decodeSignedMatrix p.sl (s_bytes.toSpec (stLen p.sl) h_sbytes_len) :=
    bytes_to_u16_le_toMatrixQ p.sl (n1 := nbar) (n2 := n p.sl) s_bytes (s_mat.deref)
      h_sbytes_len h_smat_dlen hcell
  -- frodo_mul_bs : s5 = B' * S
  step with frodo_mul_bs_toMatrixQ p s3 bp (s_mat.deref) h_s3_len h_bp_len' h_smat_dlen
    as ⟨s5, h_s5len, h_s5mat⟩
  -- to_slice_mut : s6 = s5
  step as ⟨s6, to_slice_mut_back1, h_s6_val, h_s6_back⟩
  have h_s6_len : s6.length = nbar * nbar := by
    rw [show s6.length = s6.val.length from rfl, h_s6_val]; rw [hnbar]; simp
  -- frodo_sub : s7 = C - B'*S
  step with frodo_sub_spec_ext p s6 c_mat nbar nbar h_cmat_len' h_s6_len
    as ⟨s7, h_s7len, h_s7mat⟩
  -- from_elem up, deref_mut, to_slice, decode2, wipes
  step as ⟨up, h_up_val, h_up_len⟩
  step as ⟨s8, deref_mut_back1, h_s8_val, h_s8_len, h_dmb1_val, h_dmb1_len⟩
  step as ⟨s9, h_s9_val⟩
  have h_s9_len : s9.length = nbar * nbar := by
    rw [h_s9_val, Array.length_to_slice, hnbar]; rfl
  have h_s8_olen : s8.length = lensec p.sl / 8 := by
    rw [h_s8_len, h_up_len, h_i3]
  step with frodo_decode.spec p s8 s9 h_s9_len h_s8_olen as ⟨s10, h_s10_len, h_s10_dec⟩
  step*
  -- divisibility / bound facts for the Unpack bridges
  have h8n : 8 ∣ D p.sl * nbar * n p.sl := by rw [hnbar]; exact ⟨D p.sl * n p.sl, by ring⟩
  have h8b : 8 ∣ D p.sl * nbar * nbar := by rw [hnbar]; exact ⟨D p.sl * 8, by ring⟩
  have hnN : n p.sl ≤ n p.sl + nbar := by omega
  have hc1 : 0 + (D p.sl * nbar * n p.sl / 8) ≤ D p.sl * nbar * (n p.sl + nbar) / 8 := by
    simp only [hnbar, Nat.zero_add]
    rw [show D p.sl*8*n p.sl = 8*(D p.sl*n p.sl) from by ring,
        show D p.sl*8*(n p.sl+8) = 8*(D p.sl*(n p.sl+8)) from by ring,
        Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_add]
    omega
  have hc2 : (D p.sl*nbar*n p.sl/8) + (D p.sl*nbar*nbar/8) ≤ D p.sl*nbar*(n p.sl+nbar)/8 := by
    simp only [hnbar]
    rw [show D p.sl*8*n p.sl = 8*(D p.sl*n p.sl) from by ring,
        show D p.sl*8*8 = 8*(D p.sl*8) from by ring,
        show D p.sl*8*(n p.sl+8) = 8*(D p.sl*(n p.sl+8)) from by ring,
        Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_add]
  have h_take : bp.val = s1.val.take (nbar * n p.sl) := by
    rw [h_bp_val, h_src_val, h_i10val]
  have h_drop : c_mat.val = s1.val.drop (nbar * n p.sl) := by
    rw [h_cmat_val, h_src_val, h_i10val]
  -- bridge applications
  have hbridge_bp := unpack_take_eq p.sl s1 bp _ h_8 h8n hnN h_n2pos hc1
    h_s1len h_s1up h_bp_len' h_take
  have hbridge_cm := unpack_drop_eq p.sl s1 c_mat _ h_8 h8b h8n rfl h_n2pos hc2
    h_s1len h_s1up h_cmat_len' h_drop
  have hA : toMatrixQ p.sl (sliceToMatrixU16 bp h_bp_len') =
      Unpack p.sl (Spec.slice (ct_12.toSpec (c1Len p.sl + c2Len p.sl) h_ct12_len) 0 (c1Len p.sl) (by omega)) h8n := by
    rw [hbridge_bp]; fcongr 1
    apply Vector.ext; intro i hi
    simp [Spec.slice, Vector.getElem_ofFn, Slice.toSpec, sliceToSpecBytes]
  have hB : toMatrixQ p.sl (sliceToMatrixU16 c_mat h_cmat_len') =
      Unpack p.sl (Spec.slice (ct_12.toSpec (c1Len p.sl + c2Len p.sl) h_ct12_len) (c1Len p.sl) (c2Len p.sl) (by omega)) h8b := by
    rw [hbridge_cm]; fcongr 1
    apply Vector.ext; intro i hi
    simp [Spec.slice, Vector.getElem_ofFn, Slice.toSpec, sliceToSpecBytes]
  -- s9 / s7 and s6 / s5 value equalities → matrix equalities
  have h_s9val : s9.val = s7.val := by
    rw [h_s9_val, Array.val_to_slice, h_s6_back]
    exact Array.from_slice_val _ s7 (by rw [show s7.val.length = s7.length from rfl, h_s7len, hnbar]; rfl)
  have h_s6val : s6.val = s5.val := by
    rw [h_s6_val, h_s3_back]
    exact Array.from_slice_val _ s5 (by rw [show s5.val.length = s5.length from rfl, h_s5len, hnbar]; rfl)
  have stm9e : sliceToMatrixU16 s9 h_s9_len = sliceToMatrixU16 s7 h_s7len := by
    apply Vector.ext; intro k hk
    rw [sliceToMatrixU16_getElem _ _ _ hk, sliceToMatrixU16_getElem _ _ _ hk]
    simp only [h_s9val]
  have stm65e : sliceToMatrixU16 s6 h_s6_len = sliceToMatrixU16 s5 h_s5len := by
    apply Vector.ext; intro k hk
    rw [sliceToMatrixU16_getElem _ _ _ hk, sliceToMatrixU16_getElem _ _ _ hk]
    simp only [h_s6val]
  have stm9 : toMatrixQ p.sl (sliceToMatrixU16 s9 h_s9_len)
      = toMatrixQ p.sl (sliceToMatrixU16 s7 h_s7len) := by rw [stm9e]
  have stm65 : toMatrixQ p.sl (sliceToMatrixU16 s6 h_s6_len)
      = toMatrixQ p.sl (sliceToMatrixU16 s5 h_s5len) := by rw [stm65e]
  have h_M_final : toMatrixQ p.sl (sliceToMatrixU16 s9 h_s9_len) =
      Unpack p.sl (Spec.slice (ct_12.toSpec (c1Len p.sl + c2Len p.sl) h_ct12_len) (c1Len p.sl) (c2Len p.sl) (by omega)) h8b
      - Unpack p.sl (Spec.slice (ct_12.toSpec (c1Len p.sl + c2Len p.sl) h_ct12_len) 0 (c1Len p.sl) (by omega)) h8n
        * (decodeSignedMatrix p.sl (s_bytes.toSpec (stLen p.sl) h_sbytes_len))ᵀ := by
    rw [stm9, h_s7mat, stm65, h_s5mat, hA, hB, h_smat_mat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h_bp_len', h_cmat_len', hA, hB, ?_, ?_, h_s10_len, ?_⟩
  · rw [h_i8, hNBAR, hnbar]
  · rw [h_bp_len', Nat.mul_comm]
  · exact h_cmat_len'
  · rw [h_s10_len]
  · rw [alloc.vec.Vec.deref]; exact h_dmb1_val s10
  · rw [show (deref_mut_back1 s10).deref.length = (deref_mut_back1 s10).length from rfl]
    exact h_dmb1_len s10
  · -- bp cells < 2^D
    intro k hk
    have hk1 : k < s1.length := by rw [h_s1len, hnbar]; have := hk; rw [hnbar] at this; omega
    simp only [h_take, List.getElem_take]
    exact h_s1bd k hk1
  · -- c_mat cells < 2^D
    intro k hk
    have hk1 : nbar * n p.sl + k < s1.length := by
      rw [h_s1len, hnbar]; have := hk; rw [hnbar] at this; omega
    simp only [h_drop, List.getElem_drop]
    exact h_s1bd (nbar * n p.sl + k) hk1
  · -- message
    unfold decapsDecodeMsg
    simp only []
    rw [← h_M_final, ← h_s10_dec, Vector.cast_cast, bitsToBytes_cast,
        bitsToBytes_bytesToBits, Slice.toSpec_cast_eq]

/-- **`reencrypt_derive`** — SHAKE(pkh‖u'‖salt) → seedSE'‖k',
    shake_and_sample → sample buffer, prepare split buffer.

    FC: kp = k', and s19 contains the SampleMatrix tape from seedSE'. -/
@[local step]
private theorem reencrypt_derive.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (salt : Slice Std.U8) (i3 i5 : Usize) (pkh : Slice Std.U8)
    (i8 : Usize) (deref_mut_back1 : Slice Std.U8 → alloc.vec.Vec Std.U8)
    (s10 : Slice Std.U8)
    (h_i3 : i3.val = ssLen p) (h_i5 : i5.val = n p)
    (h_i8 : i8.val = nbar * nbar)
    (h_salt_len : salt.length = lensalt p / 8)
    (h_pkh_len : pkh.length = ssLen p)
    (h_s10_len : s10.length = ssLen p)
    (h_dmb1 : (deref_mut_back1 s10).val = s10.val) :
    reencrypt_derive p.Inst salt i3 i5 pkh i8 deref_mut_back1 s10
    ⦃ up1 _seedse_kp1 kp s19 _deref_mut_back4 i17 =>
      -- Structural
      kp.length = ssLen p ∧
      i17.val = n p * nbar ∧
      s19.length = 2 * n p * nbar + nbar * nbar ∧
      (alloc.vec.Vec.deref up1).length = ssLen p ∧
      (alloc.vec.Vec.deref up1).val = s10.val ∧
      -- FC: kp = k'
      ∃ (h_kp : kp.length = ssLen p),
        kp.toSpec (ssLen p) h_kp =
          decapsK' p (pkh.toSpec (ssLen p) h_pkh_len)
                     (s10.toSpec (ssLen p) h_s10_len)
                     (salt.toSpec (lensalt p / 8) h_salt_len) ∧
        ∃ (h_s19 : s19.length = 2 * n p * nbar + nbar * nbar),
          ∀ (k : ℕ) (hk : k < 2 * n p * nbar + nbar * nbar),
            u16ToZq p.sl (s19.val[k]'(by rw [show s19.val.length = s19.length from rfl, h_s19]; exact hk)) =
              Spec.FrodoKEM.Sample p.sl
                (Spec.slice (decapsTape p (decapsSeedSE' p (pkh.toSpec (ssLen p) h_pkh_len)
                                                            (s10.toSpec (ssLen p) h_s10_len)
                                                            (salt.toSpec (lensalt p / 8) h_salt_len)))
                  (2 * k) 2 (by have : k < 2 * n p * nbar + nbar * nbar := hk; omega))
    ⦄ := by
  unfold reencrypt_derive
  have hnbar : nbar = 8 := nbar_eq_8
  simp only [step_simps]
  let* ⟨ i11, i11_post ⟩ ← Inst_BYTES_SEED_SE.spec_p
  let* ⟨ i12, i12_post ⟩ ← Usize.add_spec
  · rw [i11_post, h_i3]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [bytesSeedSE, ssLen, lenSE, lensec] <;> scalar_tac
  let* ⟨ seedse_kp, seedse_kp_post1, seedse_kp_post2 ⟩ ← alloc.vec.from_elem_spec
  let* ⟨ s13, deref_mut_back2, s13_post1, s13_post2, s13_post3, s13_post4 ⟩ ← frodokem.alloc.vec.Vec.deref_mut.step.spec
  let* ⟨ s15, s15_post1, s15_post2 ⟩ ← shake_pkh_msg_salt.spec
  · rw [show (deref_mut_back1 s10).deref.length = (deref_mut_back1 s10).val.length from rfl, h_dmb1,
        show s10.val.length = s10.length from rfl, h_s10_len]
  let* ⟨ seed_se_p, kp, seed_se_p_post1, seed_se_p_post2, seed_se_p_post3, seed_se_p_post4 ⟩ ←
    core.slice.Slice.split_at.spec
  · rw [show (deref_mut_back2 s15).deref.length = (deref_mut_back2 s15).length from rfl, s13_post4 s15,
        s15_post1, s13_post2, seedse_kp_post2, i12_post, i11_post, h_i3]; omega
  let* ⟨ i13, i13_post ⟩ ← Usize.mul_spec
  · rw [h_i5]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [n] <;> scalar_tac
  let* ⟨ i14, i14_post ⟩ ← Usize.mul_spec
  let* ⟨ i15, i15_post ⟩ ← Usize.add_spec
  · rw [i13_post, i14_post, h_i5]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [n] <;> scalar_tac
  let* ⟨ i16, i16_post ⟩ ← Usize.add_spec
  · rw [i15_post, i13_post, i14_post, h_i5, h_i8, hnbar]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [n] <;> scalar_tac
  let* ⟨ t, t_post1, t_post2 ⟩ ← alloc.vec.from_elem_spec
  let* ⟨ s17, deref_mut_back3, s17_post1, s17_post2, s17_post3, s17_post4 ⟩ ← frodokem.alloc.vec.Vec.deref_mut.step.spec
  let* ⟨ s18, s18_post1, s18_post2, s18_post3 ⟩ ← shake_and_sample.spec
  · rw [s17_post2, t_post2, i16_post, i15_post, i13_post, i14_post, h_i5, h_i8, hnbar]
    rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [n] <;> scalar_tac
  let* ⟨ s19, deref_mut_back4, s19_post1, s19_post2, s19_post3, s19_post4 ⟩ ← frodokem.alloc.vec.Vec.deref_mut.step.spec
  let* ⟨ i17, i17_post ⟩ ← Usize.mul_spec
  have h_s16_len : (deref_mut_back2 s15).deref.length = i11.val + i3.val := by
    rw [show (deref_mut_back2 s15).deref.length = (deref_mut_back2 s15).length from rfl, s13_post4 s15,
        s15_post1, s13_post2, seedse_kp_post2, i12_post]
  have h_kp_len : kp.length = ssLen p := by
    rw [seed_se_p_post2, h_s16_len, h_i3]; omega
  have h_s19_len : s19.length = 2 * n p * nbar + nbar * nbar := by
    rw [s19_post2, s17_post4 s18, s18_post1, s17_post2, t_post2, i16_post, i15_post, i13_post, i14_post,
        h_i5, h_i8, show (frodokem.NBAR).val = 8 from NBAR_val, hnbar]; ring
  have h8SE : (8:ℕ) ∣ lenSE p :=
    Nat.dvd_of_mod_eq_zero (by rcases p with ⟨sl,v,pr⟩; cases v <;> cases sl <;> simp [lenSE])
  have h8sec : (8:ℕ) ∣ lensec p :=
    Nat.dvd_of_mod_eq_zero (by rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [lensec])
  have hbits : s13.length * 8 = lenSE p + lensec p := by
    rw [s13_post2, seedse_kp_post2, i12_post, i11_post, h_i3]
    show (lenSE p / 8 + lensec p / 8) * 8 = lenSE p + lensec p
    rw [Nat.add_mul, Nat.div_mul_cancel h8SE, Nat.div_mul_cancel h8sec]
  have hi11 : i11.val = lenSE p / 8 := i11_post
  have h_tlen : t.length = 2 * n p * nbar + nbar * nbar := by
    rw [t_post2, i16_post, i15_post, i13_post, i14_post, h_i5, h_i8,
        show (frodokem.NBAR).val = 8 from NBAR_val, hnbar]; ring
  have hmsg : (deref_mut_back1 s10).deref.toSpec (bytesLensec p.sl)
        (by rw [show (deref_mut_back1 s10).deref.length = (deref_mut_back1 s10).val.length from rfl,
                h_dmb1, show s10.val.length = s10.length from rfl, h_s10_len])
      = s10.toSpec (ssLen p) h_s10_len := by
    apply Vector.ext; intro i hi
    simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn,
      show (deref_mut_back1 s10).deref.val = (deref_mut_back1 s10).val from rfl, h_dmb1]
  have key : (SHAKE p.sl (pkh.toSpec (ssLen p) h_pkh_len ‖ s10.toSpec (ssLen p) h_s10_len ‖
              salt.toSpec (lensalt p / 8) h_salt_len) (s13.length * 8)).cast
        (show (s13.length * 8) / 8 = s13.length by omega)
      = (SHAKE p.sl (pkh.toSpec (ssLen p) h_pkh_len ‖ s10.toSpec (ssLen p) h_s10_len ‖
              salt.toSpec (lensalt p / 8) h_salt_len) (lenSE p + lensec p)).cast
        (show (lenSE p + lensec p) / 8 = s13.length by omega) :=
    SHAKE_cast_eq_local p.sl rfl hbits _ _
  -- seed_se_p = decapsSeedSE' (take of the shake output)
  have hseedlen : seed_se_p.length = bytesSeedSE p := by rw [seed_se_p_post1, i11_post]
  have hseed : seed_se_p.toSpec (bytesSeedSE p) hseedlen
      = decapsSeedSE' p (pkh.toSpec (ssLen p) h_pkh_len) (s10.toSpec (ssLen p) h_s10_len)
                       (salt.toSpec (lensalt p / 8) h_salt_len) := by
    have htd : seed_se_p.val = List.take (bytesSeedSE p) (List.drop 0 s15.val) := by
      rw [List.drop_zero, seed_se_p_post3,
          show (deref_mut_back2 s15).deref.val = (deref_mut_back2 s15).val from rfl, s13_post3 s15, i11_post]
    have h_le0 : 0 + bytesSeedSE p ≤ s13.length := by
      rw [Nat.zero_add, ← i11_post, s13_post2, seedse_kp_post2, i12_post]; omega
    rw [Slice.toSpec_eq_slice_take_drop s15_post1 hseedlen htd h_le0, s15_post2, hmsg,
        decapsSeedSE', key, Spec.slice_cast]
    · rfl
    · simp only [Nat.zero_add, bytesSeedSE]; omega
  refine ⟨h_kp_len, ?_, h_s19_len, ?_, ?_, h_kp_len, ?_, h_s19_len, ?_⟩
  · rw [i17_post, h_i5, show (frodokem.NBAR).val = 8 from NBAR_val, hnbar]
  · rw [show (deref_mut_back1 s10).deref.length = (deref_mut_back1 s10).val.length from rfl, h_dmb1,
        show s10.val.length = s10.length from rfl, h_s10_len]
  · rw [show (deref_mut_back1 s10).deref.val = (deref_mut_back1 s10).val from rfl, h_dmb1]
  · -- kp = decapsK'
    have h_le : i11.val + ssLen p ≤ s13.length := by
      rw [s13_post2, seedse_kp_post2, i12_post, h_i3]
    have hkpval : kp.val = List.drop i11.val s15.val := by
      rw [seed_se_p_post4,
          show (deref_mut_back2 s15).deref.val = (deref_mut_back2 s15).val from rfl, s13_post3 s15]
    rw [Slice.toSpec_eq_slice_drop s15_post1 h_kp_len hkpval h_le, s15_post2, hmsg, decapsK', key,
        Spec.slice_cast]
    · simp only [hi11]; rfl
    · rw [hi11]; simp only [ssLen]; omega
  · -- tape identity
    intro k hk
    have hval : (↑s19 : List U16) = ↑s18 := by rw [s19_post1]; exact s17_post3 s18
    have hk18 : k < s18.length := by rw [s18_post1, s17_post2, h_tlen]; exact hk
    simp only [hval]
    rw [s18_post2 k hk18]
    congr 1
    rw [hseed, decapsTape]
    apply Vector.ext; intro i hi
    simp only [Spec.slice, Vector.getElem_ofFn, Vector.getElem_cast]
    have keq := SHAKE_cast_eq_local p.sl
      (A1 := #v[U8.bv 150#u8] ‖ decapsSeedSE' p (pkh.toSpec (ssLen p) h_pkh_len)
                (s10.toSpec (ssLen p) h_s10_len) (salt.toSpec (lensalt p / 8) h_salt_len))
      (A2 := #v[(0x96 : Byte)] ‖ decapsSeedSE' p (pkh.toSpec (ssLen p) h_pkh_len)
                (s10.toSpec (ssLen p) h_s10_len) (salt.toSpec (lensalt p / 8) h_salt_len))
      rfl (show 2 * s17.length * 8 = 16 * (2 * n p * nbar + nbar * nbar) by rw [s17_post2, h_tlen]; ring)
      (h_cast1 := rfl)
      (h_cast2 := show (16 * (2 * n p * nbar + nbar * nbar)) / 8 = (2 * s17.length * 8) / 8 by
        rw [s17_post2, h_tlen]
        ring_nf)
    rw [Vector.cast_rfl] at keq
    rw [keq, Vector.getElem_cast]

/-- **`reencrypt_encrypt`** — split sp/ep/epp from sample buffer,
    mul_add_sa_plus_e, decaps_loop (QMASK), unpack pk_b,
    mul_add_sb_plus_e, encode2, add, wipe up/ut.

    FC: ep2 = B'' and epp2 = C'. The equalities reference `decapsB''`
    and `decapsC'` which are parameterized by `seedSE'`. The parent
    instantiates `seedSE'` from `reencrypt_derive.spec`'s tape equality. -/
@[local step]
private theorem reencrypt_encrypt.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (i5 : Usize) (seed_a pk_b : Slice Std.U8)
    (i8 : Usize)
    (up1 : alloc.vec.Vec Std.U8)
    (s19 : Slice Std.U16) (i17 : Usize)
    (seedSE' : 𝔹 (lenSE p / 8))
    (h_i5 : i5.val = n p)
    (h_i8 : i8.val = nbar * nbar)
    (h_i17 : i17.val = n p * nbar)
    (h_seed_a_len : seed_a.length = 16)
    (h_pk_b_len : pk_b.length = bLen p)
    (h_up1_len : (alloc.vec.Vec.deref up1).length = ssLen p)
    (h_s19_len : s19.length = 2 * n p * nbar + nbar * nbar)
    (h_tape : ∀ (k : ℕ) (hk : k < 2 * n p * nbar + nbar * nbar),
        u16ToZq p.sl (s19.val[k]'(by
          rw [show s19.val.length = s19.length from rfl, h_s19_len]; exact hk)) =
          Spec.FrodoKEM.Sample p.sl
            (Spec.slice (decapsTape p seedSE') (2 * k) 2 (by
              have : k < 2 * n p * nbar + nbar * nbar := hk; omega))) :
    reencrypt_encrypt p.Inst i5 seed_a pk_b i8 up1 s19 i17
    ⦃ sp _split_at_mut_back _split_at_mut_back1 ep2 epp2 =>
      -- Structural
      ep2.length = n p * nbar ∧
      epp2.length = nbar * nbar ∧
      sp.length = n p * nbar ∧
      -- FC: ep2 = B'' and epp2 = C' for the specific `seedSE'` that produced s19
      ∃ (h_ep2 : ep2.length = nbar * n p.sl)
        (h_epp2 : epp2.length = nbar * nbar),
        toMatrixQ p.sl (sliceToMatrixU16 ep2 h_ep2) =
          decapsB'' p (seed_a.toSpec 16 h_seed_a_len) seedSE' ∧
        toMatrixQ p.sl (sliceToMatrixU16 epp2 h_epp2) =
          decapsC' p (pk_b.toSpec (bLen p) h_pk_b_len) seedSE'
                     ((alloc.vec.Vec.deref up1).toSpec (ssLen p) h_up1_len) ∧
        (∀ k (hk : k < nbar * n p.sl),
          (ep2.val[k]'(by
            rw [show ep2.val.length = ep2.length from rfl, h_ep2]; exact hk)).val < 2 ^ D p.sl) ∧
        (∀ k (hk : k < nbar * nbar),
          (epp2.val[k]'(by
            rw [show epp2.val.length = epp2.length from rfl, h_epp2]; exact hk)).val < 2 ^ D p.sl)
    ⦄ := by
  unfold reencrypt_encrypt
  simp only [step_simps]
  have hnbar : nbar = 8 := nbar_eq_8
  have hNBAR : (frodokem.NBAR).val = 8 := NBAR_val
  let* ⟨ sp, rest2, split_at_mut_back, sp_post1, sp_post2, sp_post3, sp_post4, sp_post5 ⟩ ←
    core.slice.Slice.split_at_mut.spec
  let* ⟨ i18, i18_post ⟩ ← Usize.mul_spec
  · rw [h_i5, hNBAR]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp only [n] <;> scalar_tac
  let* ⟨ ep, epp, split_at_mut_back1, ep_post1, ep_post2, ep_post3, ep_post4, ep_post5 ⟩ ←
    core.slice.Slice.split_at_mut.spec
  · rw [sp_post2, h_s19_len, h_i17, i18_post, h_i5, hNBAR, hnbar]; omega
  let* ⟨ ep1, ep1_post1, ep1_post2 ⟩ ← frodo_mul_add_sa_plus_e.spec
  let* ⟨ i19, i19_post ⟩ ← Usize.mul_spec
  · rw [h_i5, hNBAR]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp only [n] <;> scalar_tac
  let* ⟨ ep2, ep2_post1, ep2_post2, ep2_post3, ep2_post4 ⟩ ← frodokem_decaps_loop0.spec
  let* ⟨ i20, i20_post ⟩ ← Usize.mul_spec
  · rw [h_i5, hNBAR]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp only [n] <;> scalar_tac
  let* ⟨ b_mat, b_mat_post1, b_mat_post2 ⟩ ← alloc.vec.from_elem_spec
  let* ⟨ s20, deref_mut_back5, s20_post1, s20_post2, s20_post3, s20_post4 ⟩ ← frodokem.alloc.vec.Vec.deref_mut.step.spec
  let* ⟨ s21, s21_post1, s21_post2, s21_post3 ⟩ ← frodo_unpack.spec
  · rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [n]
  let* ⟨ epp1, epp1_post1, epp1_post2 ⟩ ← frodo_mul_add_sb_plus_e.spec
  · rw [ep_post2, sp_post2, h_s19_len, h_i17, i18_post, h_i5, hNBAR, hnbar]; omega
  · rw [show (deref_mut_back5 s21).deref.length = (deref_mut_back5 s21).length from rfl, s20_post4 s21, s21_post1]
  let* ⟨ s23, to_slice_mut_back2, s23_post1, s23_post2 ⟩ ← Array.to_slice_mut_spec
  let* ⟨ s25, s25_post1, s25_post2 ⟩ ← frodo_encode.spec
  · rw [show s23.length = s23.val.length from rfl, s23_post1]; simp [hnbar]
  let* ⟨ s26, s26_post ⟩ ← Array.to_slice.step_spec
  let* ⟨ cp0, cp0_post1, cp0_post2 ⟩ ← frodo_add_spec_ext
  · rw [s26_post, Array.length_to_slice, hnbar]; rfl
  let* ⟨ _, __post1, __post2 ⟩ ← zeroize_vec_u8.spec
  let* ⟨ _, __post1 ⟩ ← zeroize_array_u16.spec
  -- Deferred mod-q sink: mask Cp (`cp0`, produced unreduced by `frodo_add`)
  -- with QMASK so the ciphertext comparison sees LOGQ-bit values.
  have h_cp0_len : cp0.length = nbar * nbar := cp0_post1
  let* ⟨ epp2, epp2_post1, epp2_post2, epp2_post3, epp2_post4 ⟩ ← frodokem_decaps_loop1.spec
  have hnbar : nbar = 8 := nbar_eq_8
  have hi17 : i17.val = nbar * n p.sl := by rw [h_i17]; ring
  have hi18 : i18.val = nbar * n p.sl := by
    rw [i18_post, h_i5, show (frodokem.NBAR).val = 8 from NBAR_val, hnbar]; ring
  have h_sp_len : sp.length = nbar * n p.sl := by rw [sp_post1, hi17]
  have hsp : ∀ (h : sp.length = nbar * n p.sl), toMatrixQ p.sl (sliceToMatrixU16 sp h)
      = SampleMatrix p.sl (Spec.slice (decapsTape p seedSE') 0 (2 * nbar * n p.sl)
          (by rw [hnbar]; ring_nf; omega)) := by
    intro h_sp_len
    apply toMatrixQ_eq_SampleMatrix
    intro k h_k
    have hk_sp : k < sp.val.length := by
      rw [show sp.val.length = sp.length from rfl, h_sp_len]; exact h_k
    have hk_s19 : k < s19.val.length := by
      rw [show s19.val.length = s19.length from rfl, h_s19_len, hnbar]
      have := h_k; rw [hnbar] at this; omega
    have hkval : sp.val[k]'hk_sp = s19.val[k]'hk_s19 := by
      simp only [sp_post3, List.getElem_take]
    rw [sliceToMatrixU16_getElem _ _ _ h_k, hkval,
        h_tape k (by rw [hnbar]; have := h_k; rw [hnbar] at this; omega), slice_slice]
    congr 1
    apply Vector.ext; intro i hi
    simp only [Spec.slice, Vector.getElem_ofFn]
    congr 1
    omega
  have h_ep_len : ep.length = nbar * n p.sl := by rw [ep_post1, hi18]
  have hep : ∀ (h : ep.length = nbar * n p.sl), toMatrixQ p.sl (sliceToMatrixU16 ep h)
      = SampleMatrix p.sl (Spec.slice (decapsTape p seedSE') (2 * nbar * n p.sl) (2 * nbar * n p.sl)
          (by rw [hnbar]; ring_nf; omega)) := by
    intro h_ep_len
    apply toMatrixQ_eq_SampleMatrix
    intro k h_k
    have hk_ep : k < ep.val.length := by
      rw [show ep.val.length = ep.length from rfl, h_ep_len]; exact h_k
    have hk_s19 : i17.val + k < s19.val.length := by
      rw [show s19.val.length = s19.length from rfl, h_s19_len, hi17, hnbar]
      have := h_k; rw [hnbar] at this; omega
    have hkval : ep.val[k]'hk_ep = s19.val[i17.val + k]'hk_s19 := by
      simp only [ep_post3, List.getElem_take, sp_post4, List.getElem_drop]
    rw [sliceToMatrixU16_getElem _ _ _ h_k, hkval,
        h_tape (i17.val + k) (by rw [hi17, hnbar]; have := h_k; rw [hnbar] at this; omega), slice_slice]
    congr 1
    apply Vector.ext; intro i hi
    simp only [Spec.slice, Vector.getElem_ofFn]
    congr 1
    rw [hi17]; ring
  have h_epp_len : epp.length = nbar * nbar := by
    rw [ep_post2, sp_post2, h_s19_len, hi17, hi18, hnbar]; ring_nf; omega
  have hepp : ∀ (h : epp.length = nbar * nbar), toMatrixQ p.sl (sliceToMatrixU16 epp h)
      = SampleMatrix p.sl (Spec.slice (decapsTape p seedSE') (2 * 2 * nbar * n p.sl) (2 * nbar * nbar)
          (by rw [hnbar]; ring_nf; omega)) := by
    intro h_epp_len
    apply toMatrixQ_eq_SampleMatrix
    intro k h_k
    have hk_epp : k < epp.val.length := by
      rw [show epp.val.length = epp.length from rfl, h_epp_len]; exact h_k
    have hk_s19 : i17.val + i18.val + k < s19.val.length := by
      rw [show s19.val.length = s19.length from rfl, h_s19_len, hi17, hi18, hnbar]
      have := h_k; rw [hnbar] at this; omega
    have hkval : epp.val[k]'hk_epp = s19.val[i17.val + i18.val + k]'hk_s19 := by
      simp only [ep_post4, List.getElem_drop, sp_post4]
      congr 1; omega
    rw [sliceToMatrixU16_getElem _ _ _ h_k, hkval,
        h_tape (i17.val + i18.val + k) (by rw [hi17, hi18, hnbar]; have := h_k; rw [hnbar] at this; omega),
        slice_slice]
    congr 1
    apply Vector.ext; intro i hi
    simp only [Spec.slice, Vector.getElem_ofFn]
    congr 1
    rw [hi17, hi18]; ring
  -- val-congruence: equal .val ⇒ equal toMatrixQ
  have stm_congr : ∀ {N1 N2 : ℕ} (a b : Slice Std.U16) (ha : a.length = N1 * N2) (hb : b.length = N1 * N2),
      a.val = b.val → toMatrixQ p.sl (sliceToMatrixU16 a ha) = toMatrixQ p.sl (sliceToMatrixU16 b hb) := by
    intro N1 N2 a b ha hb hval
    congr 1
    apply Vector.ext; intro k hk
    rw [sliceToMatrixU16_getElem _ _ _ hk, sliceToMatrixU16_getElem _ _ _ hk]
    simp only [hval]
  have hGen : Gen p (seed_a.toSpec 16 h_seed_a_len)
      = GenAES p.sl (seed_a.toSpec 16 h_seed_a_len) := by unfold Gen; rw [h_aes]
  have h_epp2_len : epp2.length = nbar * nbar := by rw [epp2_post1, h_cp0_len]
  refine ⟨by rw [ep2_post1, ep1_post1]; ring, h_epp2_len, by rw [sp_post1, hi17]; ring,
          by rw [ep2_post1, ep1_post1], h_epp2_len, ?_, ?_, ?_, ?_⟩
  · -- ep2 = B''
    rw [ep2_post2 ep1_post1 (by rw [ep2_post1, ep1_post1]), ep1_post2, hsp, hep, decapsB'', hGen]
    congr 2
  · -- epp2 = C' (the QMASK loop preserves toMatrixQ)
    rw [epp2_post2 cp0_post1 h_epp2_len]
    simp only [Slice.toMatrix] at cp0_post2
    rw [cp0_post2, epp1_post2, decapsC']
    rw [stm_congr (deref_mut_back5 s21).deref s21
          (by rw [show (deref_mut_back5 s21).deref.length = (deref_mut_back5 s21).length from rfl,
                  s20_post4 s21]; exact s21_post1) s21_post1
          (by rw [show (deref_mut_back5 s21).deref.val = (deref_mut_back5 s21).val from rfl, s20_post3 s21]),
        s21_post2,
        stm_congr s26 s25 (by rw [s26_post, Array.length_to_slice, hnbar]; rfl) s25_post1
          (by rw [s26_post, Array.val_to_slice, s23_post2]
              exact Array.from_slice_val _ s25
                (by rw [show s25.val.length = s25.length from rfl, s25_post1, hnbar]; rfl)), s25_post2, hsp, hepp]
    rw [Slice.toSpec_cast_eq]
    · apply Vector.ext; intro i hi
      apply Vector.ext; intro j hj
      simp only [MatrixQ_add_getElem]
      ring
    exact h_pk_b_len
  · -- ep2 cells < 2^D (from QMASK masking in the loop)
    intro k hk
    have hk' : k < i19.val := by
      rw [i19_post, h_i5, NBAR_val]; rw [hnbar] at hk; rw [Nat.mul_comm]; exact hk
    have hb : k < ep2.val.length := by
      rw [show ep2.val.length = ep2.length from rfl, ep2_post1, ep1_post1]; exact hk
    have hbnd := ep2_post4 k (Nat.zero_le k) hk'
    rw [getElem!_pos ep2.val k hb] at hbnd
    exact hbnd
  · -- epp2 cells < 2^D (from QMASK normalization)
    intro k hk
    have hk' : k < i8.val := by rw [h_i8]; exact hk
    have hb : k < epp2.val.length := by
      rw [show epp2.val.length = epp2.length from rfl, h_epp2_len]; exact hk
    have hbnd := epp2_post4 k (Nat.zero_le k) hk'
    rw [getElem!_pos epp2.val k hb] at hbnd
    exact hbnd

/-- **`decaps_compare`** — compare B' with B'' and C with C',
    compute mask_ok, wipe t (sample buffer).
    Returns `mask_ok : U8` (0xFF if equal, 0x00 if not). -/
@[local step]
private theorem decaps_compare.spec
    (p : Spec.FrodoKEM.Params)
    (bp c_mat : Slice Std.U16)
    (ep2 epp2 : Slice Std.U16)
    (h_bp_len : bp.length = n p * nbar)
    (h_c_mat_len : c_mat.length = nbar * nbar)
    (h_ep2_len : ep2.length = n p * nbar)
    (h_epp2_len : epp2.length = nbar * nbar) :
    decaps_compare bp c_mat ep2 epp2
    ⦃ mask_ok =>
      -- mask_ok = 0xFF iff B' == B'' and C == C'
      (mask_ok.val = 0xFF ↔ (bp.val = ep2.val ∧ c_mat.val = epp2.val)) ∧
      (mask_ok.val = 0x00 ↔ ¬(bp.val = ep2.val ∧ c_mat.val = epp2.val))
    ⦄ := by
  unfold decaps_compare
  step with ct_equal_u16.spec bp ep2 (by rw [h_bp_len, h_ep2_len]) as ⟨ eq_bp, h_eq_bp ⟩
  step with ct_equal_u16.spec c_mat epp2 (by rw [h_c_mat_len, h_epp2_len]) as ⟨ eq_c, h_eq_c ⟩
  step as ⟨ mask_ok, h_mask ⟩
  -- mask_ok = eq_bp &&& eq_c, eq_bp = if bp = ep2 then 0xFF else 0x00, etc.
  -- Slice equality bp = ep2 ↔ bp.val = ep2.val
  have h_bp_iff : (bp = ep2) ↔ (bp.val = ep2.val) := Subtype.ext_iff
  have h_c_iff : (c_mat = epp2) ↔ (c_mat.val = epp2.val) := Subtype.ext_iff
  subst h_eq_bp; subst h_eq_c
  constructor
  · -- mask_ok = 0xFF ↔ ...
    rw [← h_bp_iff, ← h_c_iff]
    by_cases hbp : bp = ep2 <;> by_cases hc : c_mat = epp2 <;>
      simp_all
  · rw [← h_bp_iff, ← h_c_iff]
    by_cases hbp : bp = ep2 <;> by_cases hc : c_mat = epp2 <;>
      simp_all

/-- **`decaps_derive_ss`** — select k' or s based on mask_ok,
    compute ss = SHAKE(ct ‖ kbar), wipe seedse_kp and kbar.

    FC: `ss'` is the SHAKE-derived shared secret from ct and kHat.
    The full equality to `Decapsulate` is composed by the parent. -/
@[local step]
private theorem decaps_derive_ss.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (shared_secret ciphertext : Slice Std.U8) (i3 : Usize)
    (s_sec : Slice Std.U8) (seedse_kp1 : alloc.vec.Vec Std.U8)
    (kp : Slice Std.U8)
    (deref_mut_back4 : Slice Std.U16 → alloc.vec.Vec Std.U16)
    (sp : Slice Std.U16)
    (split_at_mut_back split_at_mut_back1 : Slice Std.U16 × Slice Std.U16 → Slice Std.U16)
    (ep2 epp2 : Slice Std.U16)
    (mask_ok : Std.U8)
    (h_i3 : i3.val = ssLen p)
    (h_ss_len : shared_secret.length = ssLen p)
    (h_ct_len : ciphertext.length = ctLen p)
    (h_s_sec_len : s_sec.length = ssLen p)
    (h_kp_len : kp.length = ssLen p)
    (h_mask : mask_ok.val = 0xFF ∨ mask_ok.val = 0x00) :
    decaps_derive_ss p.Inst shared_secret ciphertext i3 s_sec seedse_kp1 kp
      deref_mut_back4 sp split_at_mut_back split_at_mut_back1 ep2 epp2 mask_ok
    ⦃ err ss' =>
      err = core.result.Result.Ok () ∧
      ss'.length = ssLen p ∧
      -- FC: ss' = decapsSS(ct, kHat)
      ∃ (h_ss' : ss'.length = ssLen p),
        (mask_ok.val = 0xFF →
          ss'.toSpec (ssLen p) h_ss' =
            decapsSS p (ciphertext.toSpec (ctLen p) h_ct_len)
                       (kp.toSpec (ssLen p) h_kp_len)) ∧
        (mask_ok.val = 0x00 →
          ss'.toSpec (ssLen p) h_ss' =
            decapsSS p (ciphertext.toSpec (ctLen p) h_ct_len)
                       (s_sec.toSpec (ssLen p) h_s_sec_len))
    ⦄ := by
  unfold decaps_derive_ss
  have h_mask' : mask_ok = 0x00#u8 ∨ mask_ok = 0xFF#u8 := by
    rcases h_mask with h | h
    · right; apply Std.UScalar.eq_of_val_eq; rw [h]; rfl
    · left; apply Std.UScalar.eq_of_val_eq; rw [h]; rfl
  step as ⟨kbar, h_kbar_val, h_kbar_len⟩
  step as ⟨s31, deref_mut_back6, h_s31_val, h_s31_len, h_dmb6_val, h_dmb6_len⟩
  have h_da : s31.length = kp.length := by rw [h_s31_len, h_kbar_len, h_i3, h_kp_len]
  have h_db : s31.length = s_sec.length := by rw [h_s31_len, h_kbar_len, h_i3, h_s_sec_len]
  step with ct_select_bytes.spec s31 kp s_sec mask_ok h_da h_db h_mask' as
    ⟨kbar_selected, h_s32_len, h_s32_val⟩
  step with zeroize_vec_u16.spec
  have h_s33_len : (deref_mut_back6 kbar_selected).deref.length = bytesLensec p.sl := by
    rw [show (deref_mut_back6 kbar_selected).deref.length =
        (deref_mut_back6 kbar_selected).length from rfl,
        h_dmb6_len kbar_selected, h_s32_len, h_s31_len, h_kbar_len, h_i3]
  step with shake_shared_secret.spec p h_std shared_secret ciphertext
    ((deref_mut_back6 kbar_selected).deref)
    h_ss_len h_ct_len h_s33_len as ⟨ss', h_ss'_len, h_ss'_eq⟩
  step*
  have hlen8 : shared_secret.length * 8 = lensec p := by
    rw [h_ss_len]; rcases p with ⟨sl,v,pr⟩; cases sl <;> simp [ssLen, lensec]
  have h_ss'_ss : ss'.length = ssLen p := h_ss'_len.trans h_ss_len
  refine ⟨h_ss'_ss, h_ss'_ss, ?_, ?_⟩
  · -- mask = 0xFF: kHat = kp
    intro hmask255
    have hmEq : mask_ok = 0xFF#u8 := Std.UScalar.eq_of_val_eq (by rw [hmask255]; rfl)
    have hk : (deref_mut_back6 kbar_selected).deref.toSpec (bytesLensec p.sl) h_s33_len
        = kp.toSpec (ssLen p) h_kp_len := by
      apply Vector.ext; intro i hi
      simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn,
        show (deref_mut_back6 kbar_selected).deref.val =
          (deref_mut_back6 kbar_selected).val from rfl,
        h_dmb6_val kbar_selected, h_s32_val, hmEq, if_pos]
    rw [← Slice.toSpec_cast_eq ss' shared_secret.length (ssLen p) h_ss'_len h_ss'_ss h_ss_len,
        h_ss'_eq, Vector.cast_cast, decapsSS]
    apply SHAKE_cast_eq_local
    · rw [hk]
    · exact hlen8
  · -- mask = 0x00: kHat = s_sec
    intro hmask0
    have hmEq : mask_ok = 0x00#u8 := Std.UScalar.eq_of_val_eq (by rw [hmask0]; rfl)
    have hne : ¬ (mask_ok = 0xFF#u8) := by rw [hmEq]; decide
    have hk : (deref_mut_back6 kbar_selected).deref.toSpec (bytesLensec p.sl) h_s33_len
        = s_sec.toSpec (ssLen p) h_s_sec_len := by
      apply Vector.ext; intro i hi
      simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn,
        show (deref_mut_back6 kbar_selected).deref.val =
          (deref_mut_back6 kbar_selected).val from rfl,
        h_dmb6_val kbar_selected, h_s32_val, if_neg hne]
    rw [← Slice.toSpec_cast_eq ss' shared_secret.length (ssLen p) h_ss'_len h_ss'_ss h_ss_len,
        h_ss'_eq, Vector.cast_cast, decapsSS]
    apply SHAKE_cast_eq_local
    · rw [hk]
    · exact hlen8

/-- `u16ToZq` is injective on values below `2^D` (where `q = 2^D`). -/
theorem u16ToZq_inj (sl : SecurityLevel) (x y : Std.U16)
    (hx : x.val < 2 ^ D sl) (hy : y.val < 2 ^ D sl)
    (h : u16ToZq sl x = u16ToZq sl y) : x = y := by
  rw [u16ToZq_natCast, u16ToZq_natCast, ZMod.natCast_eq_natCast_iff] at h
  apply Std.UScalar.eq_of_val_eq
  have hq : q sl = 2 ^ D sl := rfl
  rw [hq] at h
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

/-- **Compare bridge**: two length-`r*c` U16 slices whose cells are all `< 2^D`
project to the same `MatrixQ` iff their underlying values are equal. The `←`
direction is structural; the `→` direction uses `u16ToZq` injectivity. Used to
bridge the implementation's byte-level ciphertext comparison to the spec's
matrix comparison (`B' == B''`, `C == C'`) in `decaps_body`. -/
theorem toMatrixQ_eq_iff_val (sl : SecurityLevel) {r c : ℕ} (hc : 0 < c)
    (a b : Slice Std.U16) (ha : a.length = r * c) (hb : b.length = r * c)
    (hba : ∀ k (hk : k < r * c),
      (a.val[k]'(by rw [show a.val.length = a.length from rfl, ha]; exact hk)).val < 2 ^ D sl)
    (hbb : ∀ k (hk : k < r * c),
      (b.val[k]'(by rw [show b.val.length = b.length from rfl, hb]; exact hk)).val < 2 ^ D sl) :
    toMatrixQ sl (sliceToMatrixU16 a ha) = toMatrixQ sl (sliceToMatrixU16 b hb) ↔ a.val = b.val := by
  constructor
  · intro h
    apply List.ext_getElem
    · rw [show a.val.length = a.length from rfl, ha, show b.val.length = b.length from rfl, hb]
    · intro k hk1 _
      have hk : k < r * c := by rwa [show a.val.length = a.length from rfl, ha] at hk1
      have hi : k / c < r := by rw [Nat.div_lt_iff_lt_mul hc]; rwa [Nat.mul_comm] at hk ⊢
      have hj : k % c < c := Nat.mod_lt _ hc
      have hkij : (k / c) * c + (k % c) = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hcell : ((toMatrixQ sl (sliceToMatrixU16 a ha))[k / c]'hi)[k % c]'hj
          = ((toMatrixQ sl (sliceToMatrixU16 b hb))[k / c]'hi)[k % c]'hj := by rw [h]
      rw [toMatrixQ_getElem, sliceToMatrixU16_getElem _ _ _ (by rw [hkij]; exact hk),
          toMatrixQ_getElem, sliceToMatrixU16_getElem _ _ _ (by rw [hkij]; exact hk)] at hcell
      simp only [hkij] at hcell
      exact u16ToZq_inj sl _ _ (hba k hk) (hbb k hk) hcell
  · intro h
    congr 1
    apply Vector.ext; intro k hk
    rw [sliceToMatrixU16_getElem _ _ _ hk, sliceToMatrixU16_getElem _ _ _ hk]
    simp only [h]

/-! ### Spec-level bridges for the final `Decapsulate` composition -/

/-- `getElem` of a `Vector.append` (the `‖` notation). -/
theorem vap_getElem {α : Type*} {m n : ℕ} (a : Vector α m) (b : Vector α n)
    (i : ℕ) (h : i < m + n) :
    (a ‖ b)[i]'h = if hi : i < m then a[i] else b[i - m]'(by omega) := by
  rw [show (a ‖ b) = a ++ b from rfl, Vector.getElem_append]

/-- `slice (a ‖ b) 0 (len a) = a`. -/
theorem slice_append_left {α : Type*} {m n : ℕ} (a : Vector α m) (b : Vector α n) :
    Spec.slice (a ‖ b) 0 m (by omega) = a := by
  apply Vector.ext; intro i hi
  simp only [Spec.slice, Vector.getElem_ofFn, Nat.zero_add]
  rw [vap_getElem]; simp only [hi, ↓reduceDIte]

/-- `slice (a ‖ b) (len a) (len b) = b`. -/
theorem slice_append_right {α : Type*} {m n : ℕ} (a : Vector α m) (b : Vector α n) :
    Spec.slice (a ‖ b) m n (by omega) = b := by
  apply Vector.ext; intro i hi
  simp only [Spec.slice, Vector.getElem_ofFn]
  rw [vap_getElem]
  have : ¬ (m + i < m) := by omega
  simp only [this, ↓reduceDIte]; congr 1; omega

/-- A length-`a+b+c` vector equals the concatenation of its three slices. -/
theorem slice3_reassemble {α : Type*} {N : ℕ} (v : Vector α N)
    (a b c : ℕ) (h : a + b + c = N) :
    ((Spec.slice v 0 a (by omega) ‖ Spec.slice v a b (by omega)) ‖
      Spec.slice v (a + b) c (by omega)) = v.cast h.symm := by
  apply Vector.ext; intro i hi
  rw [Vector.getElem_cast, vap_getElem]
  split
  · rename_i h1
    rw [vap_getElem]
    split
    · rename_i h2; simp only [Spec.slice, Vector.getElem_ofFn]; congr 1; omega
    · rename_i h2; simp only [Spec.slice, Vector.getElem_ofFn]; congr 1; omega
  · rename_i h1; simp only [Spec.slice, Vector.getElem_ofFn]; congr 1; omega

/-- `c1Len + c2Len + lensalt/8 = ctLen`. -/
theorem ctLen_eq (p : Spec.FrodoKEM.Params) :
    c1Len p + c2Len p + lensalt p / 8 = ctLen p := by simp [ctLen]

/-- The spec's final `SHAKE` over `c1 ‖ c2 ‖ salt ‖ kHat` equals `decapsSS p ct kHat`. -/
theorem ss_reassemble (p : Spec.FrodoKEM.Params) (ct : 𝔹 (ctLen p))
    (kHat : 𝔹 (ssLen p)) :
    SHAKE p ((Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p)) ‖
             Spec.slice ct (c1Len p + c2Len p) (lensalt p / 8) ‖ kHat) (lensec p)
    = decapsSS p ct kHat := by
  unfold decapsSS
  have hcast : lensec p / 8 = ssLen p := by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> simp [lensec, ssLen]
  rw [show SHAKE (↑p) ((Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p)) ‖
             Spec.slice ct (c1Len p + c2Len p) (lensalt p / 8) ‖ kHat) (lensec p)
        = (SHAKE p.sl ((Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p)) ‖
             Spec.slice ct (c1Len p + c2Len p) (lensalt p / 8) ‖ kHat) (lensec p)).cast hcast from by
        simp]
  apply SHAKE_cast_eq_local
  · have hr := slice3_reassemble ct (c1Len p) (c2Len p) (lensalt p / 8) (ctLen_eq p)
    show (((Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p)) ‖
             Spec.slice ct (c1Len p + c2Len p) (lensalt p / 8)) ‖ kHat).toArray
          = (ct ‖ kHat).toArray
    rw [hr]
    rw [show (Vector.append (ct.cast (ctLen_eq p).symm) kHat)
          = (ct.cast (ctLen_eq p).symm) ++ kHat from rfl,
        show (Vector.append ct kHat) = ct ++ kHat from rfl,
        Vector.toArray_append, Vector.toArray_append]
    congr 1
  · rfl

set_option maxHeartbeats 4000000 in
/-- **Characterization of `Decapsulate`** in terms of the `decaps*` helper
functions and `Spec.slice`s of the ciphertext/secret-key.  This is the spec-side
target that `decaps_body`'s composition (`bp`/`ep2` = `B'`/`B''`, etc.) is matched
against. -/
theorem Decapsulate_characterization (p : Spec.FrodoKEM.Params)
    (ct : 𝔹 (ctLen p)) (sk : 𝔹 (skLen p)) :
    Decapsulate p ct sk =
      decapsSS p ct
        (if Unpack p.sl (Spec.slice ct 0 (c1Len p)) ==
              decapsB'' p (Spec.slice sk (ssLen p) 16)
                (decapsSeedSE' p (Spec.slice sk (ssLen p + pkLen p + stLen p) (ssLen p))
                  (decapsDecodeMsg p (Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p))
                    (Spec.slice sk (ssLen p + pkLen p) (stLen p)))
                  (Spec.slice ct (c1Len p + c2Len p) (lensalt p / 8))) &&
            Unpack p.sl (Spec.slice ct (c1Len p) (c2Len p)) ==
              decapsC' p (Spec.slice sk (ssLen p + 16) (bLen p))
                (decapsSeedSE' p (Spec.slice sk (ssLen p + pkLen p + stLen p) (ssLen p))
                  (decapsDecodeMsg p (Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p))
                    (Spec.slice sk (ssLen p + pkLen p) (stLen p)))
                  (Spec.slice ct (c1Len p + c2Len p) (lensalt p / 8)))
                (decapsDecodeMsg p (Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p))
                  (Spec.slice sk (ssLen p + pkLen p) (stLen p)))
         then decapsK' p (Spec.slice sk (ssLen p + pkLen p + stLen p) (ssLen p))
                (decapsDecodeMsg p (Spec.slice ct 0 (c1Len p) ‖ Spec.slice ct (c1Len p) (c2Len p))
                  (Spec.slice sk (ssLen p + pkLen p) (stLen p)))
                (Spec.slice ct (c1Len p + c2Len p) (lensalt p / 8))
         else Spec.slice sk 0 (ssLen p)) := by
  unfold Decapsulate
  simp only [ss_reassemble]
  unfold decapsSS decapsB'' decapsC' decapsDecodeMsg decapsSeedSE' decapsK' decapsTape
  simp only [slice_append_left, slice_append_right]
  rfl

/-- A length-`a+b` vector equals the concatenation of its first-`a` and next-`b` slices. -/
theorem slice2_reassemble {α : Type*} {N : ℕ} (v : Vector α N) (a b : ℕ) (h : a + b ≤ N) :
    (Spec.slice v 0 a (by omega) ‖ Spec.slice v a b (by omega)) =
      Spec.slice v 0 (a + b) (by omega) := by
  apply Vector.ext; intro i hi
  rw [vap_getElem]
  split
  · rename_i h1; simp only [Spec.slice, Vector.getElem_ofFn]
  · rename_i h1; simp only [Spec.slice, Vector.getElem_ofFn]; congr 1; omega

/-! ## Inner algorithm spec -/

/-- **Final FC assembly for `decaps_body`** — given the phase-composed bridges
(`bp`/`c_mat` = `B'`/`C`, `ep2`/`epp2` = `B''`/`C'`, `kp` = `k'`, `s_sec` = `s`)
in spec-slice form, `Decapsulate` (via its characterization) equals `ss'`.  The two
`MatrixQ`-comparison cases are bridged by `toMatrixQ_eq_iff_val` (per-cell `< 2^D`
bounds), matched against the runtime `mask_ok`. -/
theorem decaps_assembly (p : Spec.FrodoKEM.Params)
    (ct_chunk : 𝔹 (ctLen p)) (sk_chunk : 𝔹 (skLen p))
    (bp c_mat ep2 epp2 : Slice Std.U16) (kp s_sec ss' : Slice Std.U8)
    (mask_ok : Std.U8)
    (hbp_len : bp.length = nbar * n p.sl) (hcmat_len : c_mat.length = nbar * nbar)
    (hep2_len : ep2.length = nbar * n p.sl) (hepp2_len : epp2.length = nbar * nbar)
    (hkp_len : kp.length = ssLen p) (hssec_len : s_sec.length = ssLen p)
    (hss' : ss'.length = ssLen p)
    (hbp : toMatrixQ p.sl (sliceToMatrixU16 bp hbp_len) =
            Unpack p.sl (Spec.slice ct_chunk 0 (c1Len p)))
    (hcmat : toMatrixQ p.sl (sliceToMatrixU16 c_mat hcmat_len) =
            Unpack p.sl (Spec.slice ct_chunk (c1Len p) (c2Len p)))
    (hB'' : toMatrixQ p.sl (sliceToMatrixU16 ep2 hep2_len) =
            decapsB'' p (Spec.slice sk_chunk (ssLen p) 16)
              (decapsSeedSE' p (Spec.slice sk_chunk (ssLen p + pkLen p + stLen p) (ssLen p))
                (decapsDecodeMsg p (Spec.slice ct_chunk 0 (c1Len p) ‖ Spec.slice ct_chunk (c1Len p) (c2Len p))
                  (Spec.slice sk_chunk (ssLen p + pkLen p) (stLen p)))
                (Spec.slice ct_chunk (c1Len p + c2Len p) (lensalt p / 8))))
    (hC' : toMatrixQ p.sl (sliceToMatrixU16 epp2 hepp2_len) =
            decapsC' p (Spec.slice sk_chunk (ssLen p + 16) (bLen p))
              (decapsSeedSE' p (Spec.slice sk_chunk (ssLen p + pkLen p + stLen p) (ssLen p))
                (decapsDecodeMsg p (Spec.slice ct_chunk 0 (c1Len p) ‖ Spec.slice ct_chunk (c1Len p) (c2Len p))
                  (Spec.slice sk_chunk (ssLen p + pkLen p) (stLen p)))
                (Spec.slice ct_chunk (c1Len p + c2Len p) (lensalt p / 8)))
              (decapsDecodeMsg p (Spec.slice ct_chunk 0 (c1Len p) ‖ Spec.slice ct_chunk (c1Len p) (c2Len p))
                (Spec.slice sk_chunk (ssLen p + pkLen p) (stLen p))))
    (hkp : kp.toSpec (ssLen p) hkp_len =
            decapsK' p (Spec.slice sk_chunk (ssLen p + pkLen p + stLen p) (ssLen p))
              (decapsDecodeMsg p (Spec.slice ct_chunk 0 (c1Len p) ‖ Spec.slice ct_chunk (c1Len p) (c2Len p))
                (Spec.slice sk_chunk (ssLen p + pkLen p) (stLen p)))
              (Spec.slice ct_chunk (c1Len p + c2Len p) (lensalt p / 8)))
    (hssec : s_sec.toSpec (ssLen p) hssec_len = Spec.slice sk_chunk 0 (ssLen p))
    (hbpb : ∀ k (hk : k < nbar * n p.sl),
              (bp.val[k]'(by rw [show bp.val.length = bp.length from rfl, hbp_len]; exact hk)).val < 2 ^ D p.sl)
    (hep2b : ∀ k (hk : k < nbar * n p.sl),
              (ep2.val[k]'(by rw [show ep2.val.length = ep2.length from rfl, hep2_len]; exact hk)).val < 2 ^ D p.sl)
    (hcmatb : ∀ k (hk : k < nbar * nbar),
              (c_mat.val[k]'(by rw [show c_mat.val.length = c_mat.length from rfl, hcmat_len]; exact hk)).val < 2 ^ D p.sl)
    (hepp2b : ∀ k (hk : k < nbar * nbar),
              (epp2.val[k]'(by rw [show epp2.val.length = epp2.length from rfl, hepp2_len]; exact hk)).val < 2 ^ D p.sl)
    (mask_post1 : mask_ok.val = 0xFF ↔ (bp.val = ep2.val ∧ c_mat.val = epp2.val))
    (mask_post2 : mask_ok.val = 0x00 ↔ ¬(bp.val = ep2.val ∧ c_mat.val = epp2.val))
    (err_post4 : mask_ok.val = 0xFF →
        ss'.toSpec (ssLen p) hss' = decapsSS p ct_chunk (kp.toSpec (ssLen p) hkp_len))
    (err_post5 : mask_ok.val = 0x00 →
        ss'.toSpec (ssLen p) hss' = decapsSS p ct_chunk (s_sec.toSpec (ssLen p) hssec_len))
    (hnpos : 0 < n p.sl) :
    Decapsulate p ct_chunk sk_chunk = ss'.toSpec (ssLen p) hss' := by
  have hnbar : nbar = 8 := nbar_eq_8
  rw [Decapsulate_characterization, ← hbp, ← hcmat, ← hB'', ← hC']
  by_cases hP : bp.val = ep2.val ∧ c_mat.val = epp2.val
  · have h1 := (toMatrixQ_eq_iff_val p.sl hnpos bp ep2 hbp_len hep2_len hbpb hep2b).mpr hP.1
    have h2 := (toMatrixQ_eq_iff_val p.sl (by rw [hnbar]; omega) c_mat epp2 hcmat_len hepp2_len hcmatb hepp2b).mpr hP.2
    simp only [h1, h2, beq_self_eq_true, Bool.and_self, if_true]
    rw [err_post4 (mask_post1.mpr hP), ← hkp]
  · have h1 : ¬ toMatrixQ p.sl (sliceToMatrixU16 bp hbp_len) =
               toMatrixQ p.sl (sliceToMatrixU16 ep2 hep2_len) ∨
             ¬ toMatrixQ p.sl (sliceToMatrixU16 c_mat hcmat_len) =
               toMatrixQ p.sl (sliceToMatrixU16 epp2 hepp2_len) := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hP ⟨(toMatrixQ_eq_iff_val p.sl hnpos bp ep2 hbp_len hep2_len hbpb hep2b).mp hc.1,
               (toMatrixQ_eq_iff_val p.sl (by rw [hnbar]; omega) c_mat epp2 hcmat_len hepp2_len hcmatb hepp2b).mp hc.2⟩
    have hcond : ((toMatrixQ p.sl (sliceToMatrixU16 bp hbp_len) ==
                    toMatrixQ p.sl (sliceToMatrixU16 ep2 hep2_len)) &&
                  (toMatrixQ p.sl (sliceToMatrixU16 c_mat hcmat_len) ==
                    toMatrixQ p.sl (sliceToMatrixU16 epp2 hepp2_len))) = false := by
      rcases h1 with h | h <;> simp [h]
    simp only [hcond, Bool.false_eq_true, if_false]
    rw [err_post5 (mask_post2.mpr hP), ← hssec]


/-- **`decaps_body`** — the inner algorithm after all 3 length checks pass.
    Full FC: `ss' = Decapsulate p ct sk`. -/
@[local step]
private theorem decaps_body.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (shared_secret ciphertext secret_key : Slice Std.U8)
    (h_ss : shared_secret.length = ssLen p)
    (h_ct : ciphertext.length = ctLen p)
    (h_sk : secret_key.length = skLen p) :
    decaps_body p.Inst shared_secret ciphertext secret_key
    ⦃ err ss' =>
      match err with
      | .Ok () => DecapsOkPost p ciphertext secret_key ss'
      | _ => False ⦄ := by
  rw [decaps_body.fold]
  step*
  · exact ‹(alloc.vec.Vec.deref (deref_mut_back1 s10)).val = s10.val›
  · rw [err_post1]
    refine ⟨err_post3, h_ct, h_sk, ?_⟩
    /- Slice bridges: impl `toSpec`s = spec `Spec.slice`s of `ct`/`sk`
       (stated ∀-annotation so they fire against the step-generated proofs). -/
    have B_ct12 : ∀ H, ct_12.toSpec (c1Len p + c2Len p) H =
        Spec.slice (ciphertext.toSpec (ctLen p) h_ct) 0 (c1Len p + c2Len p) (by simp only [ctLen]; omega) :=
      fun H => Slice.toSpec_eq_slice_take h_ct H ct_12_post4 (by simp only [ctLen]; omega)
    have B_salt : ∀ H, salt.toSpec (lensalt p / 8) H =
        Spec.slice (ciphertext.toSpec (ctLen p) h_ct) (c1Len p + c2Len p) (lensalt p / 8) (by simp only [ctLen]; omega) :=
      fun H => Slice.toSpec_eq_slice_drop h_ct H ct_12_post6 (by simp only [ctLen]; omega)
    have B_ssec : ∀ H, s_sec.toSpec (ssLen p) H =
        Spec.slice (secret_key.toSpec (skLen p) h_sk) 0 (ssLen p) (by simp only [skLen, ssLen]; omega) :=
      fun H => Slice.toSpec_eq_slice_take h_sk H ct_12_post8 (by simp only [skLen, ssLen]; omega)
    have B_seeda : ∀ H, seed_a.toSpec 16 H =
        Spec.slice (secret_key.toSpec (skLen p) h_sk) (ssLen p) 16 (by simp only [skLen, ssLen, pkLen]; omega) :=
      fun H => Slice.toSpec_eq_slice_take_drop h_sk H ct_12_post10 (by simp only [skLen, ssLen, pkLen]; omega)
    have B_pkb : ∀ H, pk_b.toSpec (bLen p) H =
        Spec.slice (secret_key.toSpec (skLen p) h_sk) (ssLen p + 16) (bLen p) (by simp only [skLen, ssLen, pkLen]; omega) :=
      fun H => Slice.toSpec_eq_slice_take_drop h_sk H ct_12_post12 (by simp only [skLen, ssLen, pkLen]; omega)
    have B_sbytes : ∀ H, s_bytes.toSpec (stLen p) H =
        Spec.slice (secret_key.toSpec (skLen p) h_sk) (ssLen p + pkLen p) (stLen p) (by simp only [skLen, ssLen]; omega) :=
      fun H => Slice.toSpec_eq_slice_take_drop h_sk H ct_12_post14 (by simp only [skLen, ssLen]; omega)
    have B_pkh : ∀ H, pkh.toSpec (ssLen p) H =
        Spec.slice (secret_key.toSpec (skLen p) h_sk) (ssLen p + pkLen p + stLen p) (ssLen p) (by simp only [skLen, ssLen]; omega) :=
      fun H => Slice.toSpec_eq_slice_take_drop h_sk H ct_12_post16 (by simp only [skLen, ssLen]; omega)
    /- The decoded message bridge: `s10.toSpec = decapsDecodeMsg(c1‖c2, S^T)`. -/
    have B_s10 : ∀ H, s10.toSpec (ssLen p) H =
        decapsDecodeMsg p
          (Spec.slice (ciphertext.toSpec (ctLen p) h_ct) 0 (c1Len p) (by simp only [ctLen]; omega) ‖
           Spec.slice (ciphertext.toSpec (ctLen p) h_ct) (c1Len p) (c2Len p) (by simp only [ctLen]; omega))
          (Spec.slice (secret_key.toSpec (skLen p) h_sk) (ssLen p + pkLen p) (stLen p) (by simp only [skLen, ssLen]; omega)) := by
      intro H
      rw [show s10.toSpec (ssLen p) H = s10.toSpec (ssLen p) i8_post13 from rfl, i8_post14]
      congr 1
      · rw [B_ct12]
        exact (slice2_reassemble (ciphertext.toSpec (ctLen p) h_ct) (c1Len p) (c2Len p)
                (by simp only [ctLen]; omega)).symm
      · rw [B_sbytes]
    /- `(deref up1).toSpec = s10.toSpec` (round-trip), hence `= decapsDecodeMsg`. -/
    have B_derup1 : ∀ H, (alloc.vec.Vec.deref up1).toSpec (ssLen p) H =
        decapsDecodeMsg p
          (Spec.slice (ciphertext.toSpec (ctLen p) h_ct) 0 (c1Len p) (by simp only [ctLen]; omega) ‖
           Spec.slice (ciphertext.toSpec (ctLen p) h_ct) (c1Len p) (c2Len p) (by simp only [ctLen]; omega))
          (Spec.slice (secret_key.toSpec (skLen p) h_sk) (ssLen p + pkLen p) (stLen p) (by simp only [skLen, ssLen]; omega)) := by
      intro H
      rw [← B_s10 i8_post13]
      apply Vector.ext; intro i hi
      simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn, up1_post5]
    /- Derived matrix/key bridges in spec-slice form. -/
    have hbp : toMatrixQ p.sl (sliceToMatrixU16 bp i8_post7) =
        Unpack p.sl (Spec.slice (ciphertext.toSpec (ctLen p) h_ct) 0 (c1Len p) (by simp only [ctLen]; omega)) := by
      rw [i8_post9, B_ct12, slice_slice]
    have hcmat : toMatrixQ p.sl (sliceToMatrixU16 c_mat i8_post8) =
        Unpack p.sl (Spec.slice (ciphertext.toSpec (ctLen p) h_ct) (c1Len p) (c2Len p) (by simp only [ctLen]; omega)) := by
      rw [i8_post10, B_ct12, slice_slice]; simp only [Nat.zero_add]
    have hB'' := sp_post6
    rw [B_seeda, B_pkh, B_s10, B_salt] at hB''
    have hC' := sp_post7
    rw [B_pkb, B_pkh, B_s10, B_salt, B_derup1] at hC'
    have hkp := up1_post7
    rw [B_pkh, B_s10, B_salt] at hkp
    have hssec : s_sec.toSpec (ssLen p) ct_12_post7 =
        Spec.slice (secret_key.toSpec (skLen p) h_sk) 0 (ssLen p) (by simp only [skLen, ssLen]; omega) :=
      B_ssec ct_12_post7
    exact decaps_assembly p (ciphertext.toSpec (ctLen p) h_ct) (secret_key.toSpec (skLen p) h_sk)
      bp c_mat ep2 epp3 kp s_sec ss' mask_ok i8_post7 i8_post8 sp_post4 sp_post5 up1_post6
      ct_12_post7 err_post3 hbp hcmat hB'' hC' hkp hssec i8_post11 sp_post8 i8_post12 sp_post9
      mask_ok_post1 mask_ok_post2 err_post4 err_post5
      (by rcases p with ⟨sl, v, pr⟩; cases sl <;> simp [Spec.FrodoKEM.n])

/-! ## Top-level Decaps -/

/-- **Spec for `frodokem_decaps`** -/
@[step]
theorem frodokem_decaps.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (shared_secret : Slice Std.U8) (ciphertext : Slice Std.U8)
    (secret_key : Slice Std.U8) :
    frodokem.frodokem_decaps p.Inst shared_secret ciphertext secret_key
      ⦃ err ss' =>
        match err with
        | .Ok () =>
            ∃ (h_ss' : ss'.length = ssLen p)
              (h_ct_pre : ciphertext.length = ctLen p)
              (h_sk_pre : secret_key.length = skLen p),
            let ct_chunk : 𝔹 (ctLen p) := ciphertext.toSpec (ctLen p) h_ct_pre
            let sk_chunk : 𝔹 (skLen p) := secret_key.toSpec (skLen p) h_sk_pre
            ss'.toSpec (ssLen p) h_ss' = Spec.FrodoKEM.Decapsulate p ct_chunk sk_chunk
        | .Err (.WrongSecretKeyLen got expected) =>
            got.val = secret_key.length ∧ expected.val = skLen p ∧
            secret_key.length ≠ skLen p ∧ ss'.val = shared_secret.val
        | .Err (.WrongCiphertextLen got expected) =>
            got.val = ciphertext.length ∧ expected.val = ctLen p ∧
            secret_key.length = skLen p ∧ ciphertext.length ≠ ctLen p ∧
            ss'.val = shared_secret.val
        | .Err (.WrongSharedSecretLen got expected) =>
            got.val = shared_secret.length ∧ expected.val = ssLen p ∧
            secret_key.length = skLen p ∧ ciphertext.length = ctLen p ∧
            shared_secret.length ≠ ssLen p ∧ ss'.val = shared_secret.val
        | .Err _ => False ⦄ := by
  rw [frodokem_decaps.fold]
  have hfr : ∀ (e : frodokem.FrodoKemKeygenError),
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
        (core.convert.FromSame frodokem.FrodoKemKeygenError) (.Err e) = ok (.Err e) :=
    fun _ => rfl
  step with Inst_SK_LEN.spec_p p h_std as ⟨ skl, h_skl ⟩
  by_cases h_sk : secret_key.length = skLen p
  · /- SK length OK → continue -/
    have h_sk_eq : Slice.len secret_key = skl := by
      apply Std.UScalar.eq_of_val_eq; simp [Std.Slice.len, h_sk, h_skl]
    simp only [h_sk_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
    step as ⟨ cf, hcf ⟩; simp only [hcf]
    step with Inst_CT_LEN.spec_p p h_std as ⟨ ctl, h_ctl ⟩
    by_cases h_ct : ciphertext.length = ctLen p
    · /- CT length OK → continue -/
      have h_ct_eq : Slice.len ciphertext = ctl := by
        apply Std.UScalar.eq_of_val_eq; simp [Std.Slice.len, h_ct, h_ctl]
      simp only [h_ct_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
      step as ⟨ cf1, hcf1 ⟩; simp only [hcf1]
      step with Inst_SS_LEN.spec_p p as ⟨ ssl, h_ssl ⟩
      by_cases h_ss : shared_secret.length = ssLen p
      · /- SS length OK → run the body -/
        have h_ss_eq : Slice.len shared_secret = ssl := by
          apply Std.UScalar.eq_of_val_eq; simp [Std.Slice.len, h_ss, h_ssl]
        simp only [h_ss_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
        step as ⟨ cf2, hcf2 ⟩; simp only [hcf2]
        step with decaps_body.spec p h_std h_aes shared_secret ciphertext secret_key h_ss h_ct h_sk
        cases err with
        | Ok u => grind [DecapsOkPost]
        | Err e => exact err_post.elim
      · /- SS length mismatch → WrongSharedSecretLen -/
        have h_ss_ne : (Slice.len shared_secret != ssl) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq
          exact h_ss (by have := congrArg Std.UScalar.val heq; simpa [Std.Slice.len, h_ssl] using this)
        simp only [h_ss_ne, if_true]
        step as ⟨ cf2, hcf2 ⟩; simp only [hcf2]
        simp only [hfr]
        exact ⟨rfl, h_ssl, h_sk, h_ct, h_ss, rfl⟩
    · /- CT length mismatch → WrongCiphertextLen -/
      have h_ct_ne : (Slice.len ciphertext != ctl) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq
        exact h_ct (by have := congrArg Std.UScalar.val heq; simpa [Std.Slice.len, h_ctl] using this)
      simp only [h_ct_ne, if_true]
      step as ⟨ cf1, hcf1 ⟩; simp only [hcf1]
      simp only [hfr]
      exact ⟨rfl, h_ctl, h_sk, h_ct, rfl⟩
  · /- SK length mismatch → WrongSecretKeyLen -/
    have h_sk_ne : (Slice.len secret_key != skl) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq
      exact h_sk (by have := congrArg Std.UScalar.val heq; simpa [Std.Slice.len, h_skl] using this)
    simp only [h_sk_ne, if_true]
    step as ⟨ cf, hcf ⟩; simp only [hcf]
    simp only [hfr]
    exact ⟨rfl, h_skl, h_sk, rfl⟩

end Properties.FrodoKEM
