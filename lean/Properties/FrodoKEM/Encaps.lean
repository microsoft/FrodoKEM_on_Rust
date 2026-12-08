import Properties.FrodoKEM.Basic
import Properties.FrodoKEM.Encoding.Pack
import Properties.FrodoKEM.Encoding.Unpack
import Properties.FrodoKEM.Encoding.Encode2
import Properties.FrodoKEM.Matrix.MulAddSaPlusE
import Properties.FrodoKEM.Matrix.MulAddSbPlusE
import Properties.FrodoKEM.Matrix.Add
import Properties.FrodoKEM.Shake.PkhMsgSalt
import Properties.FrodoKEM.Shake.AndSample
import Properties.FrodoKEM.Shake.SharedSecret
import Axioms.Random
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
set_option maxRecDepth 100000

/-- Opaque predicate for conditional back-fn from `split_at_mut`.
    Wrapping this prevents `step*` from unfolding into the condition
    during type elaboration (avoids WHNF divergence). -/
@[irreducible] def BackFnConcat
    (back : Slice Std.U8 × Slice Std.U8 → Slice Std.U8) (n1 n2 : ℕ) : Prop :=
  ∀ (a b : Slice Std.U8), a.length = n1 → b.length = n2 →
    (back (a, b)).val = a.val ++ b.val

/-! ## Fold decomposition of `frodokem_encaps_alg`

The function has 75 top-level `#decompose` positions.  We split it
into four semantic phases at the top level, then further split
`encaps_encrypt` (27 positions) into three sub-phases.

### Top level (encaps_internal.fold)

* **`encaps_validate`** (15 pos): four `massert` length checks
  (CT_LEN, SS_LEN, PK_LEN, rnd_len) + `split_at rnd`.
  Returns `(BYTES_LENSEC, u, salt)`.
* **`encaps_derive_keys`** (18 pos): split pk → `(seed_a, pk_b)`;
  split_at_mut ct → `(ct_1, rest)` → `(ct_2, salt0)`;
  pkh = SHAKE(pk); `(seed_se, k) = SHAKE(pkh ‖ u ‖ salt)`.
  Returns 10-tuple including back-fns.
* **`encaps_sample`** (15 pos): `shake_and_sample(seed_se)` →
  split t → `(sp, ep, epp)`.  Returns 7-tuple including back-fns.
* **`encaps_encrypt`** (27 pos): matrix ops, packing, ct assembly,
  shared-secret derivation, wipe.

### Encrypt sub-phases (ee.fold)

* **`encrypt_ct1`** (10 pos): B' = sp*A+ep, Pack(B'), Unpack(pk_b),
  V = sp*B+epp, allocate ut.  Returns `(ep1, ct_11, epp1, ut)`.
* **`encrypt_ct2`** (8 pos): Encode(u), C = V+Encode(u), Pack(C),
  copy salt and reassemble rest2. The trailing wipe returns the zeroed
  temporary together with `(epp2, rest2)`.
* **`encrypt_finalize`** (9 pos): reassemble ct, ss=SHAKE(ct‖k),
  wipe t and seedse_k.  Returns `(ciphertext', shared_secret')`.

After `rw [encaps_internal.fold]` then `rw [ee.fold]` the parent proof
is a 7-step pipeline. -/

#decompose frodokem.encaps_internal encaps_internal.fold
  letRange 0 20 => encaps_validate
  letRange 1 13 => encaps_derive_keys
  letRange 2 15 => encaps_sample
  letRange 3 27 => encaps_encrypt

#decompose encaps_encrypt ee.fold
  letRange 0 10 => encrypt_ct1
  letRange 1 8  => encrypt_ct2
  letRange 2 9  => encrypt_finalize

/-- **Spec for `encaps_validate`** — validation and input/output splitting.

Checks all public buffer lengths, then splits the public key, ciphertext,
and explicit randomness into their algorithmic components. -/
@[local step]
theorem encaps_validate.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (ciphertext shared_secret public_key rnd : Slice Std.U8)
    (h_ct : ciphertext.length = ctLen p)
    (h_ss : shared_secret.length = ssLen p)
    (h_pk : public_key.length = pkLen p)
    (h_rnd : rnd.length = bytesLensec p + bytesSalt p) :
    encaps_validate p.Inst ciphertext shared_secret public_key rnd
      ⦃ (i : Usize) (seed_a : Slice Std.U8) (pk_b : Slice Std.U8)
        (ct_1 : Slice Std.U8)
        (split_at_mut_back : Slice Std.U8 × Slice Std.U8 → Slice Std.U8)
        (ct_2 salt0 : Slice Std.U8)
        (split_at_mut_back1 : Slice Std.U8 × Slice Std.U8 → Slice Std.U8)
        (u salt : Slice Std.U8) =>
        i.val = bytesLensec p ∧
        seed_a.length = 16 ∧
        pk_b.length = bLen p ∧
        ct_1.length = c1Len p.sl ∧
        ct_2.length = c2Len p.sl ∧
        salt0.length = bytesSalt p ∧
        u.length = bytesLensec p ∧
        salt.length = bytesSalt p ∧
        seed_a.val ++ pk_b.val = public_key.val ∧
        u.val ++ salt.val = rnd.val ∧
        BackFnConcat split_at_mut_back (c1Len p.sl) (ctLen p - c1Len p.sl) ∧
        BackFnConcat split_at_mut_back1
          (c2Len p.sl) ((ctLen p - c1Len p.sl) - c2Len p.sl) ⦄ := by
  unfold encaps_validate
  step*
  · rw [i3_post, ct_1_post2, h_ct, i2_post]
    rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes
    cases sl <;> simp [ctLen, c1Len, c2Len, lensalt, D, n, nbar]
  · refine ⟨i_post, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · agrind
    · agrind
    · agrind
    · agrind
    · rw [ct_2_post2, ct_1_post2, h_ct, i2_post, i3_post]
      rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes
      cases sl <;> simp [ctLen, c1Len, c2Len, bytesSalt, lensalt, D, n, nbar]
    · agrind
    · agrind
    · simp [seed_a_post3, seed_a_post4, List.take_append_drop]
    · simp [u_post3, u_post4, List.take_append_drop]
    · unfold BackFnConcat
      intro a b h_a h_b
      exact (ct_1_post5 a b (by rw [h_a, i2_post])
        (by rw [h_b, h_ct, i2_post])).1
    · unfold BackFnConcat
      intro a b h_a h_b
      exact (ct_2_post5 a b (by rw [h_a, i3_post])
        (by rw [h_b]; simp [ct_1_post2, h_ct, i2_post, i3_post])).1

/-- **Spec for `encaps_derive_keys`** — hashing and key derivation.

Computes `pkh = SHAKE(pk)` and
`(seed_se ‖ k) = SHAKE(pkh ‖ u ‖ salt)`. -/
@[local step]
theorem encaps_derive_keys.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (public_key : Slice Std.U8)
    (i : Usize) (u salt : Slice Std.U8)
    (h_pk : public_key.length = pkLen p)
    (h_i : i.val = bytesLensec p)
    (h_u : u.length = bytesLensec p)
    (h_salt : salt.length = bytesSalt p) :
    encaps_derive_keys p.Inst public_key i u salt
      ⦃ (_seedse_k1 : alloc.vec.Vec Std.U8)
        (seed_se : Slice Std.U8) (k : Slice Std.U8) =>
        seed_se.length = bytesSeedSE p ∧
        k.length = bytesLensec p ∧
        ∃ (h_se : seed_se.length = bytesSeedSE p)
          (h_k : k.length = bytesLensec p),
        let pk := public_key.toSpec (pkLen p) h_pk
        let pkh := SHAKE p pk (lensec p)
        let shaken := SHAKE p (pkh ‖ u.toSpec _ h_u ‖ salt.toSpec _ h_salt)
                        (lenSE p + lensec p)
        seed_se.toSpec (bytesSeedSE p) h_se = slice shaken 0 (lenSE p / 8) ∧
        k.toSpec (bytesLensec p) h_k =
          slice shaken (lenSE p / 8) (ssLen p) ⦄ := by
  unfold encaps_derive_keys
  have h_refines : ParamsRefines p.Inst p := by
    rcases p with ⟨sl, var, prg⟩; cases h_std; cases h_aes
    cases sl <;> [exact .r640; exact .r976; exact .r1344]
  let* ⟨ pkh, pkh_post1, pkh_post2 ⟩ ← alloc.vec.from_elem_spec
  let* ⟨ s, deref_mut_back, s_post1, s_post2, s_post3, s_post4 ⟩ ←
    frodokem.alloc.vec.Vec.deref_mut.step.spec
  let* ⟨ s1, s1_post1, s1_post2 ⟩ ← Params.shake.spec_p p s public_key
  step*
  · rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes; cases sl <;>
      (simp_all [bytesSeedSE, bytesLensec, lenSE, lensec]; scalar_tac)
  · -- h_pkh: (deref_mut_back s1).deref.length = bytesLensec p.sl
    simp [alloc.vec.Vec.deref, Slice.length, *]
  · -- i4 ≤ (deref_mut_back1 s4).deref.length
    simp [alloc.vec.Vec.deref, Slice.length, *]
  · -- FC conjunction
    split_conjs
    · agrind
    · -- k.length = bytesLensec p
      rw [seed_se_post2]
      simp [alloc.vec.Vec.deref, Slice.length, *]
    · -- SHAKE FC
      have h_se_len : seed_se.length = bytesSeedSE p := by agrind
      have h_k_len : k.length = bytesLensec p := by
        rw [seed_se_post2]; simp [alloc.vec.Vec.deref, Slice.length, *]
      refine ⟨h_se_len, h_k_len, ?_, ?_⟩
      · -- seed_se.toSpec = slice(SHAKE(SHAKE(pk)(lensec) ‖ u ‖ salt)(lenSE+lensec)) 0 (lenSE/8)
        -- Dimension equalities
        have h_s_len : s.length = bytesLensec p.sl := by rw [s_post2, pkh_post2, h_i]
        have h_s2_len_eq : s2.length = bytesSeedSE p + bytesLensec p.sl := by
          rw [s2_post2, seedse_k_post2, i5_post, i4_post, h_i]
        have h_se_val : seed_se.val = List.take (bytesSeedSE p) s4.val := by
          rw [seed_se_post3, i4_post]; simp [alloc.vec.Vec.deref, s2_post3]
        have h_s4_len : s4.length = bytesSeedSE p + bytesLensec p := by
          rw [s4_post1, h_s2_len_eq]
        -- Bridge pkh: (deref_mut_back s1).deref.toSpec = SHAKE(pk)(lensec).cast
        have h_deref_len : (deref_mut_back s1).deref.length = bytesLensec p.sl := by
          simp [alloc.vec.Vec.deref, Slice.length, s_post4, s1_post1, h_s_len]
        have h_deref_toSpec : (deref_mut_back s1).deref.toSpec (bytesLensec p.sl) h_deref_len =
            (SHAKE p.sl (public_key.toSpec public_key.length (by grind)) (8 * s.length)).cast
              (by rw [h_s_len]; omega) := by
          have : (deref_mut_back s1).deref.toSpec (bytesLensec p.sl) h_deref_len =
              s1.toSpec (bytesLensec p.sl) (by rw [s1_post1, h_s_len]) := by
            simp only [Slice.toSpec, sliceToSpecBytes,
              show (deref_mut_back s1).deref.val = (deref_mut_back s1).val from rfl, s_post3 s1]
          rw [this]
          exact Slice.toSpec_recast s1 s1_post1 _ h_s_len (by rw [h_s_len]; omega) s1_post2
        -- Bridge s4.toSpec to the target SHAKE using toSpec_recast
        have h_s4_norm : s4.toSpec (bytesSeedSE p + bytesLensec p.sl) h_s4_len =
            (SHAKE p.sl
              ((deref_mut_back s1).deref.toSpec (bytesLensec p.sl) h_deref_len
                ‖ u.toSpec (bytesLensec p.sl) h_u ‖ salt.toSpec (bytesSalt p) h_salt)
              (s2.length * 8)).cast (by rw [h_s2_len_eq]; grind) :=
          Slice.toSpec_recast s4 s4_post1 h_s4_len h_s2_len_eq (by rw [h_s2_len_eq]; grind) s4_post2
        -- Substitute the inner SHAKE(pk) bridge into h_s4_norm
        rw [h_deref_toSpec] at h_s4_norm
        -- Apply toSpec_eq_slice_take
        rw [Slice.toSpec_eq_slice_take h_s4_len h_se_len h_se_val (by grind)]
        rw [h_s4_norm]
        apply Vector.ext; intro idx hidx
        simp only [Spec.slice, Vector.getElem_cast, Vector.getElem_ofFn, Nat.zero_add]
        -- Goal: SHAKE(pkh_toSpec ‖ u ‖ salt)(s2*8)[idx] = SHAKE(SHAKE(pk)(lensec) ‖ u ‖ salt)(lenSE+lensec)[idx]
        rw [Vector.getElem_eq_toArray_getElem, Vector.getElem_eq_toArray_getElem]
        fcongr 1
        apply SHAKE_toArray_subst
        case hn => rfl
        case hm =>
          rw [h_s2_len_eq, bytesSeedSE]
          rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes
          cases sl <;> simp [lenSE, lensec, bytesLensec]
        case hin =>
          -- (SHAKE(pk).cast ‖ u ‖ salt).toArray = (SHAKE(pk')(lensec) ‖ u ‖ salt).toArray
          -- ‖ is Vector.append; use congr to decompose
          show ((Vector.cast _ (SHAKE p.sl _ (8 * s.length)) ‖ u.toSpec _ h_u) ‖ salt.toSpec _ h_salt).toArray =
               ((SHAKE p.sl _ (lensec p.sl) ‖ u.toSpec _ h_u) ‖ salt.toSpec _ h_salt).toArray
          congr 2
          -- Need: SHAKE(pk)(8*s.length).cast = SHAKE(pk')(lensec) (as Vectors, not Arrays!)
          -- Drop to Array level for SHAKE_toArray_subst
          apply Vector.toArray_inj.mp
          show ((Vector.append (Vector.cast _ _) _)).toArray = (Vector.append _ _).toArray
          rw [show Vector.append = (· ++ ·) from rfl]
          simp only [Vector.toArray_append, Vector.toArray_cast]
          -- After unfolding append/cast at toArray: Array-level equality
          fcongr 1
          apply SHAKE_toArray_subst
          case hn => exact h_pk
          case hm =>
            rw [h_s_len, bytesLensec]
            rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes
            cases sl <;> simp [lensec]
          case hin =>
            exact Slice.toSpec_toArray_eq public_key _ _ (by grind) h_pk (by grind)
      · -- k.toSpec = slice(SHAKE(...)(lenSE+lensec)) (lenSE/8) (ssLen)
        -- Same bridge pattern as seed_se, using drop instead of take
        have h_s_len : s.length = bytesLensec p.sl := by rw [s_post2, pkh_post2, h_i]
        have h_s2_len_eq : s2.length = bytesSeedSE p + bytesLensec p.sl := by
          rw [s2_post2, seedse_k_post2, i5_post, i4_post, h_i]
        have h_k_val : k.val = List.drop (bytesSeedSE p) s4.val := by
          rw [seed_se_post4, i4_post]; simp [alloc.vec.Vec.deref, s2_post3]
        have h_s4_len : s4.length = bytesSeedSE p + bytesLensec p := by
          rw [s4_post1, h_s2_len_eq]
        have h_deref_len : (deref_mut_back s1).deref.length = bytesLensec p.sl := by
          simp [alloc.vec.Vec.deref, Slice.length, s_post4, s1_post1, h_s_len]
        have h_deref_toSpec : (deref_mut_back s1).deref.toSpec (bytesLensec p.sl) h_deref_len =
            (SHAKE p.sl (public_key.toSpec public_key.length (by grind)) (8 * s.length)).cast
              (by rw [h_s_len]; omega) := by
          have : (deref_mut_back s1).deref.toSpec (bytesLensec p.sl) h_deref_len =
              s1.toSpec (bytesLensec p.sl) (by rw [s1_post1, h_s_len]) := by
            simp only [Slice.toSpec, sliceToSpecBytes,
              show (deref_mut_back s1).deref.val = (deref_mut_back s1).val from rfl, s_post3 s1]
          rw [this]
          exact Slice.toSpec_recast s1 s1_post1 _ h_s_len (by rw [h_s_len]; omega) s1_post2
        have h_s4_norm := Slice.toSpec_recast s4 s4_post1 h_s4_len h_s2_len_eq
          (by rw [h_s2_len_eq]; grind) s4_post2
        rw [h_deref_toSpec] at h_s4_norm
        rw [Slice.toSpec_eq_slice_drop h_s4_len h_k_len h_k_val (by grind)]
        rw [h_s4_norm]
        apply Vector.ext; intro idx hidx
        simp only [Spec.slice, Vector.getElem_cast, Vector.getElem_ofFn]
        rw [Vector.getElem_eq_toArray_getElem, Vector.getElem_eq_toArray_getElem]
        fcongr 1
        apply SHAKE_toArray_subst
        case hn => rfl
        case hm =>
          rw [h_s2_len_eq, bytesSeedSE]
          rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes
          cases sl <;> simp [lenSE, lensec, bytesLensec]
        case hin =>
          show ((Vector.cast _ (SHAKE p.sl _ (8 * s.length)) ‖ u.toSpec _ h_u) ‖ salt.toSpec _ h_salt).toArray =
               ((SHAKE p.sl _ (lensec p.sl) ‖ u.toSpec _ h_u) ‖ salt.toSpec _ h_salt).toArray
          congr 2
          apply Vector.toArray_inj.mp
          show ((Vector.append (Vector.cast _ _) _)).toArray = (Vector.append _ _).toArray
          rw [show Vector.append = (· ++ ·) from rfl]
          simp only [Vector.toArray_append, Vector.toArray_cast]
          fcongr 1
          apply SHAKE_toArray_subst
          case hn => exact h_pk
          case hm =>
            rw [h_s_len, bytesLensec]
            rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes
            cases sl <;> simp [lensec]
          case hin =>
            exact Slice.toSpec_toArray_eq public_key _ _ (by grind) h_pk (by grind)

/-- **Spec for `encaps_sample`** — SHAKE + sample + split into (sp, ep, epp).

Allocates the sample buffer `t`, calls `shake_and_sample(seed_se)`,
then splits t into three matrix slices. -/
@[local step]
theorem encaps_sample.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (seed_se : Slice Std.U8)
    (h_seed_se : seed_se.length = bytesSeedSE p) :
    encaps_sample p.Inst seed_se
      ⦃ (i6 : Usize)
        (deref_mut_back3 : Slice Std.U16 → alloc.vec.Vec Std.U16)
        (sp : Slice Std.U16)
        (split_at_mut_back2 : Slice Std.U16 × Slice Std.U16 → Slice Std.U16)
        (ep : Slice Std.U16)
        (epp : Slice Std.U16)
        (split_at_mut_back3 : Slice Std.U16 × Slice Std.U16 → Slice Std.U16) =>
        /- Structural -/
        i6.val = n p ∧
        sp.length = n p * nbar ∧
        ep.length = n p * nbar ∧
        epp.length = nbar * nbar ∧
        /- FC: matrix-level SampleMatrix equalities.
           `r` is the abstract SHAKE tape (existentially quantified to avoid
           dependent type issues with SHAKE's 𝔹 (outBits/8) return type). -/
        ∃ (h_sp : sp.length = nbar * n p.sl)
          (h_ep : ep.length = nbar * n p.sl)
          (h_epp : epp.length = nbar * nbar)
          (r : 𝔹 (2 * (2 * n p.sl * nbar + nbar * nbar))),
        toMatrixQ p.sl (sliceToMatrixU16 sp h_sp) =
          SampleMatrix p.sl (Spec.slice r 0 (2 * nbar * n p.sl) (by agrind)) ∧
        toMatrixQ p.sl (sliceToMatrixU16 ep h_ep) =
          SampleMatrix p.sl (Spec.slice r (2 * nbar * n p.sl) (2 * nbar * n p.sl) (by agrind)) ∧
        toMatrixQ p.sl (sliceToMatrixU16 epp h_epp) =
          SampleMatrix p.sl (Spec.slice r (2 * 2 * nbar * n p.sl) (2 * nbar * nbar) (by simp only [nbar_eq_8]; omega)) ∧
        /- SHAKE identity: r is the SHAKE output from seed_se, cast to remove /8 -/
        r = (SHAKE p.sl (#v[U8.bv 150#u8] ‖ seed_se.toSpec (bytesSeedSE p) h_seed_se)
              (2 * (2 * n p.sl * nbar + nbar * nbar) * 8)).cast (by omega) ⦄ := by
  unfold encaps_sample
  have h_refines : ParamsRefines p.Inst p := by
    rcases p with ⟨sl, var, prg⟩; cases h_std; cases h_aes
    cases sl <;> [exact .r640; exact .r976; exact .r1344]
  step*
  -- Goal 1: ↑i6 * ↑NBAR ≤ Usize.max
  · have := NBAR_val; agrind
  -- Goal 2: ↑i7 + ↑i8 ≤ Usize.max
  · have := NBAR_val; agrind
  -- Goal 3: ↑i9 + ↑i10 ≤ Usize.max
  · have := NBAR_val; agrind
  -- Goal 4: 2 * t.length ≤ Usize.max
  · have := NBAR_val; agrind
  -- Goal 5: ↑i6 * ↑NBAR ≤ Usize.max
  · have := NBAR_val; grind
  -- Goal 6: ↑i13 ≤ rest1.length
  · rw [i13_post, sp_post2, s8_post2, s6_post4 s7, s7_post1, s6_post2,
        t_post2, i11_post, i9_post, i7_post, i8_post, i10_post, i12_post,
        show (frodokem.NBAR).val = 8 from NBAR_val]
    agrind
  -- Goal 7: FC conjunction
  · refine ⟨i6_post, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · agrind  -- sp.length = n * nbar
    · agrind  -- ep.length = n * nbar
    · agrind  -- epp.length = nbar * nbar
    · show sp.length = nbar * n p.sl; agrind  -- h_sp
    · show ep.length = nbar * n p.sl; agrind  -- h_ep
    · agrind  -- h_epp
    · -- Existential r: use the impl's SHAKE tape (cast to 𝔹 (2*(2*n*nbar+nbar²)))
      refine Vector.cast ?_ (SHAKE p.sl (#v[U8.bv 150#u8] ‖ seed_se.toSpec _ h_seed_se) (2 * t.length * 8))
      simp only [t_post2, i11_post, i9_post, i7_post, i8_post, i10_post, i6_post, NBAR_val]
      rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes; cases sl <;> simp [n, nbar]
    · -- toMatrixQ(sp) = SampleMatrix(slice(r, 0, ...))
      apply toMatrixQ_eq_SampleMatrix
      intro k hk; rw [sliceToMatrixU16_getElem, slice_slice]; simp only [Nat.zero_add]
      have h1 : (↑sp : List U16)[k] = (↑s7 : List U16)[k] := by
        simp only [sp_post3, s8_post1, s6_post3, List.getElem_take]
      rw [h1]; convert s7_post2 k (by agrind) using 6 <;> (try rw [s6_post2]); (rw [t_post2, i11_post, i9_post, i7_post, i8_post, i10_post, i6_post, show (frodokem.NBAR).val = 8 from NBAR_val, nbar_eq_8]; ring)
    · -- toMatrixQ(ep) = SampleMatrix(slice(r, 2*nbar*n, ...))
      apply toMatrixQ_eq_SampleMatrix
      intro k hk; rw [sliceToMatrixU16_getElem, slice_slice]
      have h1 : (↑ep : List U16)[k] = (↑s7 : List U16)[↑i12 + k] := by
        simp only [ep_post3, sp_post4, s8_post1, s6_post3,
          List.getElem_take, List.getElem_drop]
      rw [h1]; have h := s7_post2 (↑i12 + k) (by
        have := s7_post1; have := s6_post2; have := t_post2; have := i11_post
        have := i9_post; have := i7_post; have := i8_post; have := i10_post
        have := i6_post; have := i12_post; have := NBAR_val
        rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes; cases sl <;> grind)
      rw [h]; fcongr 2
      · rw [s6_post2, t_post2, i11_post, i9_post, i7_post, i8_post, i10_post, i6_post, show (frodokem.NBAR).val = 8 from NBAR_val, nbar_eq_8]; ring
      · grind
      · agrind
      · grind
    · -- toMatrixQ(epp) = SampleMatrix(slice(r, 4*nbar*n, ...)) ∧ SHAKE identity
      constructor
      · apply toMatrixQ_eq_SampleMatrix
        intro k hk; rw [sliceToMatrixU16_getElem, slice_slice]
        have h1 : (↑epp : List U16)[k] = (↑s7 : List U16)[↑i12 + ↑i13 + k] := by
          simp only [ep_post4, sp_post4, s8_post1, s6_post3, List.getElem_drop]
          fcongr 1; ring
        rw [h1]; have h := s7_post2 (↑i12 + ↑i13 + k) (by
          have := s7_post1; have := s6_post2; have := t_post2; have := i11_post
          have := i9_post; have := i7_post; have := i8_post; have := i10_post
          have := i6_post; have := i12_post; have := i13_post; have := NBAR_val
          rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes; cases sl <;> grind)
        rw [h]; fcongr 2
        · rw [s6_post2, t_post2, i11_post, i9_post, i7_post, i8_post, i10_post, i6_post, show (frodokem.NBAR).val = 8 from NBAR_val, nbar_eq_8]; ring
        · grind
        · agrind
        · grind
      · grind
/-- **Spec for `encrypt_ct1`** — B' = sp*A + ep, Pack(B'),
Unpack(pk_b), V = sp*B + epp, allocate ut. -/
@[local step]
theorem encrypt_ct1.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (seed_a pk_b ct_1 : Slice Std.U8)
    (i6 : Usize) (sp ep epp : Slice Std.U16)
    (h_seed_a : seed_a.length = 16)
    (h_pk_b : pk_b.length = bLen p)
    (h_ct_1 : ct_1.length = c1Len p.sl)
    (h_i6 : i6.val = n p)
    (h_sp : sp.length = n p * nbar)
    (h_ep : ep.length = n p * nbar)
    (h_epp : epp.length = nbar * nbar) :
    encrypt_ct1 p.Inst seed_a pk_b ct_1 i6 sp ep epp
      ⦃ (ep1 : Slice Std.U16) (ct_11 : Slice Std.U8)
        (epp1 : Slice Std.U16) (_ut : Array Std.U16 64#usize) =>
        /- Structural -/
        ep1.length = nbar * n p.sl ∧
        ct_11.length = c1Len p.sl ∧
        epp1.length = nbar * nbar ∧
        /- FC: ep1 = sp * GenAES(seed_a) + ep (via mul_add_sa_plus_e),
              ct_11 = Pack(ep1) (via frodo_pack),
              epp1 = sp * Unpack(pk_b) + epp (via unpack + mul_add_sb_plus_e).
           Note: The impl stores sp/ep as n×nbar flat slices but the
           sub-specs view them as nbar×n matrices (Nat.mul_comm bridge).
           We state the FC using nbar × n explicitly for the matrix eqs
           and n × nbar for Pack. -/
        ∃ (h_ep1 : ep1.length = nbar * n p.sl)
          (h_epp1 : epp1.length = nbar * nbar)
          (h_ct_11 : ct_11.length = c1Len p.sl),
        /- B' = S' * A + E' (nbar × n layout) -/
        toMatrixQ p.sl (sliceToMatrixU16 ep1 h_ep1) =
          (toMatrixQ p.sl (sliceToMatrixU16 sp
            (show sp.length = nbar * n p.sl by rw [h_sp, Nat.mul_comm]))) *
            (GenAES p.sl ((seed_a.toSpec _ h_seed_a).cast (by simp))) +
          toMatrixQ p.sl (sliceToMatrixU16 ep
            (show ep.length = nbar * n p.sl by rw [h_ep, Nat.mul_comm])) ∧
        /- ct_11 = Pack(B') -/
        ct_11.toSpec _ h_ct_11 =
          (Pack p.sl (toMatrixQ p.sl (sliceToMatrixU16 ep1 h_ep1))
            (n1 := nbar) (n2 := n p.sl)
            (by cases p.sl <;> decide)).cast (by cases p.sl <;> decide) ∧
        /- V = S' * Unpack(pk_b) + E'' -/
        toMatrixQ p.sl (sliceToMatrixU16 epp1 h_epp1) =
          (toMatrixQ p.sl (sliceToMatrixU16 sp
            (show sp.length = nbar * n p.sl by rw [h_sp, Nat.mul_comm]))) *
            Unpack p.sl (n1 := n p.sl) (n2 := nbar)
              ((pk_b.toSpec _ h_pk_b).cast (by simp))
              (by cases p.sl <;> decide) +
          toMatrixQ p.sl (sliceToMatrixU16 epp h_epp) ⦄ := by
  unfold encrypt_ct1
  have h_refines : ParamsRefines p.Inst p := by
    rcases p with ⟨sl, var, prg⟩; cases h_std; cases h_aes
    cases sl <;> [exact .r640; exact .r976; exact .r1344]
  step*
  · cases p.sl <;> decide -- 0 < n p.sl
  · cases p.sl <;> decide -- 0 < n p.sl
  · simp [alloc.vec.Vec.deref, Slice.length, *] -- deref_mut_back4 length
  · -- FC conjunction
    have h_c1 : ct_11.length = c1Len p.sl := by rw [ct_11_post1]
    have h_dim : D p.sl * nbar * n p.sl / 8 = c1Len p.sl := by
      rw [← h_c1, ct_11_post1]
    have h_deref_eq : sliceToMatrixU16 (deref_mut_back4 s10).deref
        (show (deref_mut_back4 s10).deref.length = n p.sl * nbar by
          simp [alloc.vec.Vec.deref, Slice.length, s9_post4, s10_post1]) =
        sliceToMatrixU16 s10 s10_post1 := by
      simp [sliceToMatrixU16, alloc.vec.Vec.deref, s9_post3]
    refine ⟨ep1_post1, h_c1, epp1_post1, ep1_post1, epp1_post1, h_c1, ep1_post2, ?_, ?_⟩
    · rw [← Slice.toSpec_cast_eq ct_11 _ _ ct_11_post1 h_c1 h_dim, ct_11_post2]
    · rw [h_deref_eq] at epp1_post2; rw [epp1_post2, s10_post2]

/-- **Spec for `encrypt_ct2`** — Encode(u), C = V + Encode(u),
Pack(C), copy salt, reassemble rest2 (= ct_2 ‖ salt). -/
@[local step]
theorem encrypt_ct2.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (u salt ct_2 salt0 : Slice Std.U8)
    (split_at_mut_back1 : Slice Std.U8 × Slice Std.U8 → Slice Std.U8)
    (epp1 : Slice Std.U16)
    (ut : Array Std.U16 64#usize)
    (h_u : u.length = bytesLensec p)
    (h_salt : salt.length = bytesSalt p)
    (h_ct_2 : ct_2.length = c2Len p.sl)
    (h_salt0 : salt0.length = bytesSalt p)
    (h_epp1 : epp1.length = nbar * nbar)
    (h_back1 : BackFnConcat split_at_mut_back1 (c2Len p.sl) ((ctLen p - c1Len p.sl) - c2Len p.sl)) :
    encrypt_ct2 p.Inst ct_2 salt0 split_at_mut_back1 u salt epp1 ut
      ⦃ (_ut1 : Array Std.U16 64#usize)
        (epp2 : Slice Std.U16) (rest2 : Slice Std.U8) =>
        /- Structural -/
        epp2.length = nbar * nbar ∧
        rest2.length = c2Len p.sl + bytesSalt p ∧
        /- FC: C = V + Encode(u), rest2 = Pack(C) ‖ salt -/
        ∃ (_h_epp2 : epp2.length = nbar * nbar)
         (_h_rest2 : rest2.length = c2Len p.sl + bytesSalt p),
        let V := toMatrixQ p.sl (sliceToMatrixU16 epp1 h_epp1)
        let C := V + Encode p.sl ((bytesToBits (u.toSpec _ h_u)).cast (by grind))
        toMatrixQ p.sl (sliceToMatrixU16 epp2 _h_epp2) = C ∧
        ∃ (_h_ct2' : Slice.length rest2 ≥ c2Len p.sl),
          (rest2.val.take (c2Len p.sl)).length = c2Len p.sl ∧
          rest2.val.drop (c2Len p.sl) = salt.val ∧
          rest2.toSpecWindow 0 (c2Len p.sl) (by grind) =
            Pack p.sl (toMatrixQ p.sl (sliceToMatrixU16 epp2 _h_epp2)) ⦄ := by
  unfold encrypt_ct2
  unfold BackFnConcat at h_back1
  step*
  · have h_ct21_len : ct_21.length = c2Len p.sl := by rw [ct_21_post1]
    have h_salt01_len : salt01.length = (ctLen p - c1Len p.sl) - c2Len p.sl := by
      rw [salt01_post1, h_salt0]
      rcases p with ⟨sl, _, _⟩; cases h_std
      cases sl <;> simp [ctLen, c1Len, c2Len, bytesSalt, lensalt, D, n, nbar]
    have h_rest2_val := h_back1 ct_21 salt01 h_ct21_len h_salt01_len
    have h_rest2_len : (split_at_mut_back1 (ct_21, salt01)).length = c2Len p.sl + bytesSalt p := by
      simp only [Slice.length, h_rest2_val, List.length_append]
      rw [show ct_21.val.length = c2Len p.sl from h_ct21_len,
          show salt01.val.length = bytesSalt p from by rw [show salt01.val.length = salt01.length from rfl, salt01_post1, h_salt0]]
    refine ⟨epp2_post1, h_rest2_len, epp2_post1, h_rest2_len, ?_, ?_⟩
    · -- epp2 = epp1 + Encode(u): bridge s14 → s13 → Encode
      simp only [Slice.toMatrix_eq] at epp2_post2
      -- s14.val = s13.val (Array round-trip through from_slice/to_slice)
      have h_s13_len64 : (↑s13 : List U16).length = 64 := by
        have := s13_post1; simp [Slice.length, nbar] at this; exact this
      have h_s14_val : (↑s14 : List U16) = (↑s13 : List U16) := by
        rw [s14_post, s12_post2]
        simp [Std.Array.from_slice, Std.Array.to_slice, h_s13_len64]
      have h_s14_len : s14.length = nbar * nbar := by
        simp [Slice.length, h_s14_val, s13_post1]
      have h_s14_eq : sliceToMatrixU16 s14 h_s14_len = sliceToMatrixU16 s13 s13_post1 := by
        simp [sliceToMatrixU16, h_s14_val]
      rw [h_s14_eq, s13_post2] at epp2_post2
      rw [epp2_post2]
      apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
      simp only [MatrixQ_add_getElem]; ring
    · -- rest2 take/drop + Pack bytes
      have h_ct21_val_len : ct_21.val.length = c2Len p.sl := h_ct21_len
      refine ⟨by rw [h_rest2_len]; exact Nat.le_add_right _ _, ?_, ?_, ?_⟩
      · -- take length
        rw [h_rest2_val, salt01_post2,
          List.take_append_of_le_length (by exact Nat.le_of_eq h_ct21_val_len.symm)]
        exact List.length_take_of_le (Nat.le_of_eq h_ct21_val_len.symm)
      · -- drop = salt
        rw [h_rest2_val, salt01_post2,
          List.drop_append_of_le_length (by exact Nat.le_of_eq h_ct21_val_len.symm)]
        simp [h_ct21_val_len]
      · -- Pack bytes: rest2.toSpecWindow = Pack(toMatrixQ(epp2))
        have h_list : (↑(split_at_mut_back1 (ct_21, salt01)) : List U8) = ↑ct_21 ++ ↑salt := by
          rw [h_rest2_val, salt01_post2]
        rw [← ct_21_post2]
        apply Vector.ext; intro i hi
        simp only [Slice.toSpecWindow, sliceWindowToSpecBytes, Slice.toSpec, sliceToSpecBytes,
          Vector.getElem_ofFn, Nat.zero_add]
        have h_i_bound : i < (↑ct_21 : List U8).length := by rw [h_ct21_val_len]; exact hi
        simp only [h_list, List.getElem_append_left h_i_bound]

/-- **Spec for `encrypt_finalize`** — reassemble ct = ct_1 ‖ rest2,
derive `ss = SHAKE(ct ‖ k)`, and wipe all remaining sensitive temporaries.
Returns `(ciphertext', shared_secret')`. -/
@[local step]
theorem encrypt_finalize.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (shared_secret : Slice Std.U8)
    (split_at_mut_back : Slice Std.U8 × Slice Std.U8 → Slice Std.U8)
    (seedse_k1 : alloc.vec.Vec Std.U8) (k : Slice Std.U8)
    (deref_mut_back3 : Slice Std.U16 → alloc.vec.Vec Std.U16)
    (sp : Slice Std.U16)
    (split_at_mut_back2 : Slice Std.U16 × Slice Std.U16 → Slice Std.U16)
    (split_at_mut_back3 : Slice Std.U16 × Slice Std.U16 → Slice Std.U16)
    (ep1 : Slice Std.U16) (ct_11 : Slice Std.U8)
    (ut1 : Array Std.U16 64#usize)
    (epp2 : Slice Std.U16) (rest2 : Slice Std.U8)
    (h_ss : shared_secret.length = ssLen p)
    (h_k : k.length = bytesLensec p)
    (h_ct_11 : ct_11.length = c1Len p.sl)
    (h_rest2 : rest2.length = c2Len p.sl + bytesSalt p)
    (h_back : (split_at_mut_back (ct_11, rest2)).val =
      ct_11.val ++ rest2.val) :
    encrypt_finalize p.Inst shared_secret split_at_mut_back seedse_k1 k
        deref_mut_back3 sp split_at_mut_back2 split_at_mut_back3
        ep1 ct_11 ut1 epp2 rest2
      ⦃ (ct' : Slice Std.U8) (ss' : Slice Std.U8) =>
        ∃ (h_ct' : ct'.length = ctLen p)
          (h_ss' : ss'.length = ssLen p),
          ct'.val = ct_11.val ++ rest2.val ∧
          ss'.toSpec (ssLen p) h_ss' =
            SHAKE p (ct'.toSpec (ctLen p) h_ct' ‖ k.toSpec (bytesLensec p) h_k)
                    (lensec p) ⦄ := by
  unfold encrypt_finalize
  step*
  · have h_ct_len : (split_at_mut_back (ct_11, rest2)).length =
        ctLen p := by
      have hLen : (split_at_mut_back (ct_11, rest2)).length =
          ct_11.length + rest2.length := by
        simp [Slice.length, h_back, List.length_append]
      rw [hLen, h_ct_11, h_rest2]
      grind
    have h_ss_len : shared_secret1.length = ssLen p := by
      rw [shared_secret1_post1]; exact h_ss
    refine ⟨h_ct_len, h_ss_len, h_back, ?_⟩
    apply Vector.toArray_inj.mp
    have h1 := congrArg Vector.toArray shared_secret1_post2
    simp only [Vector.toArray_cast, Slice.toSpec, sliceToSpecBytes] at h1 ⊢
    rw [SHAKE_toArray_subst (by rfl)
      (show shared_secret.length * 8 = ssLen p.sl * 8 by rw [h_ss])
      (by rfl)] at h1
    rw [SHAKE_toArray_subst (by rfl)
      (show lensec p.sl = ssLen p.sl * 8 by
        simp [ssLen, lensec]; cases p.sl <;> decide)
      (by rfl)]
    simp only [Vector.toArray_ofFn] at h1 ⊢
    rw [← h1]
    congr
    · grind
    · apply Function.hfunext <;> grind

/-- Bridge: `Gen p seedA = GenAES p.sl seedA` when `p.prg = .AES`. -/
theorem Gen_eq_GenAES (p : Spec.FrodoKEM.Params) (h_aes : p.prg = .AES)
    (seedA : Vector Byte 16) :
    Gen p seedA = GenAES p.sl seedA := by
  simp [Gen, h_aes]

set_option maxHeartbeats 800000 in
/-- Encapsulate_ct: decompose `.1` into `c1 ‖ c2 ‖ salt` where c1 = Pack(B'),
    c2 = Pack(C), and all intermediate computations are exposed as let-bindings. -/
theorem Encapsulate_ct (p : Params) (pk : Vector Byte (pkLen p))
    (u : Vector Byte (ssLen p)) (salt : Vector Byte (lensalt p / 8)) :
    let seedA := Spec.slice pk 0 16
    let b := Spec.slice pk 16 (bLen p)
    let shaken := SHAKE p (SHAKE p pk (lensec p) ‖ u ‖ salt) (lenSE p + lensec p)
    let seedSE := Spec.slice shaken 0 (lenSE p / 8)
    let r := SHAKE p (#v[(0x96 : Byte)] ‖ seedSE) (16 * (2 * n p * nbar + nbar * nbar))
    let S' := SampleMatrix p (Spec.slice r 0 (2 * nbar * n p))
    let E' := SampleMatrix p (Spec.slice r (2 * nbar * n p) (2 * nbar * n p))
    let A := Gen p seedA
    let B' := S' * A + E'
    let c1 := Pack p B'
    let E'' := SampleMatrix p (Spec.slice r (2 * 2 * nbar * n p) (2 * nbar * nbar))
    let B := Unpack p b
    let V := S' * B + E''
    let C := V + Encode p ((bytesToBits u).cast (by grind))
    let c2 := Pack p C
    (Encapsulate p pk u salt).1 = c1 ‖ c2 ‖ salt := by
  simp only [Encapsulate]

set_option maxHeartbeats 800000 in
/-- Encapsulate_ss: the shared secret is SHAKE(ct ‖ k) where ct is the
    ciphertext (.1) and k is derived from the SHAKE chain. -/
theorem Encapsulate_ss (p : Params) (pk : Vector Byte (pkLen p))
    (u : Vector Byte (ssLen p)) (salt : Vector Byte (lensalt p / 8)) :
    (Encapsulate p pk u salt).2 =
      let shaken := SHAKE p (SHAKE p pk (lensec p) ‖ u ‖ salt) (lenSE p + lensec p)
      let k := Spec.slice shaken (lenSE p / 8) (ssLen p)
      SHAKE p ((Encapsulate p pk u salt).1 ‖ k) (lensec p) := by
  simp only [Encapsulate]

/-- Bridge: SHAKE with outBits `n * 8` cast to `𝔹 n` equals SHAKE with outBits
    `16 * m` where `n = 2 * m`, since both produce the same byte output. -/
private theorem SHAKE_bits_cast (sl : SecurityLevel) {len : ℕ}
    (input : 𝔹 len) (m : ℕ) :
    (SHAKE sl input (2 * m * 8)).cast (by omega) = SHAKE sl input (16 * m) := by
  unfold SHAKE
  have h : 2 * m * 8 / 8 = 16 * m / 8 := by omega
  apply Vector.toList_inj.mp
  simp only [Vector.toList_cast]
  cases sl <;> dsimp only []
  · exact congrArg (fun n => (SHA3.shake128 input n).toList) h
  · exact congrArg (fun n => (SHA3.shake256 input n).toList) h
  · exact congrArg (fun n => (SHA3.shake256 input n).toList) h

set_option maxHeartbeats 8000000 in
@[step]
theorem frodokem_encaps_alg.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (ciphertext shared_secret : Slice Std.U8)
    (public_key : Slice Std.U8) (rnd : Slice Std.U8)
    (h_ct : ciphertext.length = ctLen p)
    (h_ss : shared_secret.length = ssLen p)
    (h_pk : public_key.length = pkLen p)
    (h_rnd : rnd.length = bytesLensec p + bytesSalt p) :
    frodokem.encaps_internal p.Inst ciphertext shared_secret public_key rnd
      ⦃ ct_ss =>
        let (ct', ss') := ct_ss
        ∃ (h_ct' : ct'.length = ctLen p)
          (h_ss' : ss'.length = ssLen p),
          let rnd_chunk := rnd.toSpec _ h_rnd
          let u_chunk    := slice rnd_chunk 0                (bytesLensec p)
          let salt_chunk := slice rnd_chunk (bytesLensec p)  (bytesSalt p)
          let pk_chunk := public_key.toSpec (pkLen p) h_pk
          let (ct_spec, ss_spec) :=
            Spec.FrodoKEM.Encapsulate p pk_chunk u_chunk salt_chunk
          ct_spec = ct'.toSpec (ctLen p) h_ct' ∧
          ss_spec = ss'.toSpec (ssLen p) h_ss' ⦄ := by
  rw [encaps_internal.fold]
  step*
  -- Unfold encaps_encrypt and continue with sub-steps
  rw [ee.fold]
  step*
  · -- h_back: concrete back-fn from encrypt_finalize
    unfold BackFnConcat at i_post11
    exact i_post11 ct_11 rest2 ep1_post6 (by
      rw [ut1_post2]
      rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes; cases sl <;> decide)
  · -- Encapsulate composition
    have h_u_len := i_post7
    have h_salt_len := i_post8
    have h_rnd_concat := i_post10
    -- Bridge u/salt to rnd
    have h_u_take : u.val = List.take (bytesLensec p.sl) rnd.val := by
      rw [← h_rnd_concat]; simp [h_u_len]
    have h_u_eq : Spec.slice (rnd.toSpec _ h_rnd) 0 (bytesLensec p.sl)
        (by omega) = u.toSpec (bytesLensec p.sl) h_u_len := by
      symm; exact Slice.toSpec_eq_slice_take h_rnd h_u_len h_u_take (by omega)
    have h_salt_drop : salt.val = List.drop (bytesLensec p.sl) rnd.val := by
      rw [← h_rnd_concat]; simp [h_u_len]
    have h_salt_eq : Spec.slice (rnd.toSpec _ h_rnd) (bytesLensec p.sl) (bytesSalt p)
        (by omega) = salt.toSpec (bytesSalt p) h_salt_len := by
      symm; exact Slice.toSpec_eq_slice_drop h_rnd h_salt_len h_salt_drop (by omega)
    -- Prove .1 (ciphertext) first since .2 (shared secret) depends on it
    have h_ct : (Encapsulate p (public_key.toSpec (pkLen p.sl) h_pk)
          (u.toSpec (bytesLensec p.sl) h_u_len)
          (salt.toSpec (bytesSalt p) h_salt_len)).1 =
        ct_ss.1.toSpec (ctLen p) ct_ss_post1 := by
      have h_ct_split : ctLen p = c1Len p.sl + (c2Len p.sl + bytesSalt p) := by
        rcases p with ⟨sl, v, prg⟩; cases h_std; cases h_aes
        cases sl <;> simp [ctLen, c1Len, c2Len, bytesSalt, lensalt, D, n, nbar]
      rw [Slice.toSpec_concat ep1_post6 ut1_post2 ct_ss_post3 ct_ss_post1 h_ct_split]
      rw [Encapsulate_ct, Gen_eq_GenAES p h_aes]
      rw [ep1_post8, ep1_post7]
      have h_rest2 := Slice.toSpec_of_window_and_drop ut1_post2 h_salt_len
        _ ut1_post9 ut1_post8
      rw [h_rest2, ut1_post5, ep1_post9]
      symm at i6_post11; subst i6_post11
      simp only [seedse_k1_post5] at i6_post8 i6_post9 i6_post10
      -- Case-split for concrete dimension matching
      rcases p with ⟨sl, _, _⟩; cases h_std; cases h_aes
      /- After cases sl, dimensions are concrete. SHAKE_bits_cast normalizes
         Vector.cast(SHAKE(2*m*8)) → SHAKE(16*m) at concrete dimensions.
         Then simp uses ← i6_post8/9/10 to rewrite SampleMatrix in goal. -/
      cases sl
      all_goals (
        dsimp only [lensalt, lenSE, lensec, ssLen, ctLen, pkLen, c1Len, c2Len,
          bytesSalt, bytesSeedSE, bytesLensec, D, n, nbar, NBAR_val, Params.Inst]
          at i6_post8 i6_post9 i6_post10 ⊢
        simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
          at i6_post8 i6_post9 i6_post10 ⊢
        have hbyte : (Std.UScalar.bv 150#u8) = (150#8 : BitVec 8) := by rfl
        simp only [hbyte] at i6_post8 i6_post9 i6_post10
        simp only [Vector.cast_rfl] at i6_post8 i6_post9 i6_post10
        have h_seedA : seed_a.toSpec 16 i_post2 =
            Spec.slice (public_key.toSpec _ h_pk) 0 16 (by simp only [pkLen]; omega) :=
          Slice.toSpec_eq_slice_take h_pk i_post2
            (by rw [← i_post9]; simp [i_post2])
            (by simp only [pkLen]; omega)
        have h_pkB := Slice.toSpec_eq_slice_drop h_pk i_post3
          (by rw [← i_post9]; exact (List.drop_left' i_post2).symm)
          (by simp only [pkLen]; omega)
        simp (config := { singlePass := true }) [Vector.cast_rfl, h_seedA, h_pkB,
          ← i6_post8, ← i6_post9, ← i6_post10]
        apply Vector.toList_inj.mp
        have happ : ∀ {α : Type} {m k : ℕ} (a : Vector α m) (b : Vector α k),
            a.append b = a ++ b := fun _ _ => rfl
        simp only [happ, Vector.toList_append, List.append_assoc])
    refine ⟨ct_ss_post1, ct_ss_post2, ?_, ?_⟩
    · -- .1: from h_ct
      simp only [h_u_eq, h_salt_eq]; exact h_ct
    · -- .2: shared secret (uses h_ct)
      simp only [h_u_eq, h_salt_eq]
      rw [Encapsulate_ss, ct_ss_post4]
      -- Goal: SHAKE(ct_ss ‖ k_spec) = SHAKE(ct_ss ‖ k_impl)
      -- Bridge: k_spec = k_impl via the key-derivation helper.
      rw [h_ct, seedse_k1_post6]

/-- **Spec for `frodokem_encaps`** — convenience wrapper.

Tape existential mirrors KeyGen's convenience wrapper. -/
@[step]
theorem frodokem_encaps.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (ciphertext shared_secret : Slice Std.U8)
    (public_key : Slice Std.U8) :
    frodokem.frodokem_encaps p.Inst ciphertext shared_secret public_key
      ⦃ err (ciphertext', shared_secret') =>
          match err with
          | .Ok () =>
              ∃ (tape : RandomTape)
                (h_pk : public_key.length = pkLen p)
                (h_ct' : ciphertext'.length = ctLen p)
                (h_ss' : shared_secret'.length = ssLen p),
                let pk := public_key.toSpec (pkLen p) h_pk
                let (u, tape₁) := tape.readBytes (bytesLensec p)
                let (salt, _) := tape₁.readBytes (bytesSalt p)
                let (ct, ss) := Spec.FrodoKEM.Encapsulate p pk u salt
                ciphertext'.toSpec (ctLen p) h_ct' = ct ∧
                shared_secret'.toSpec (ssLen p) h_ss' = ss
          | .Err (.WrongPublicKeyLen got expected) =>
              got.val = public_key.length ∧ expected.val = pkLen p ∧
              public_key.length ≠ pkLen p ∧
              ciphertext'.val = ciphertext.val ∧ shared_secret'.val = shared_secret.val
          | .Err (.WrongCiphertextLen got expected) =>
              got.val = ciphertext.length ∧ expected.val = ctLen p ∧
              public_key.length = pkLen p ∧ ciphertext.length ≠ ctLen p ∧
              ciphertext'.val = ciphertext.val ∧ shared_secret'.val = shared_secret.val
          | .Err (.WrongSharedSecretLen got expected) =>
              got.val = shared_secret.length ∧ expected.val = ssLen p ∧
              public_key.length = pkLen p ∧ ciphertext.length = ctLen p ∧
              shared_secret.length ≠ ssLen p ∧
              ciphertext'.val = ciphertext.val ∧ shared_secret'.val = shared_secret.val
          | _ => False ⦄ := by
  have h_refines : ParamsRefines p.Inst p := by
    rcases p with ⟨sl, var, prg⟩
    cases h_std; cases h_aes
    cases sl
    · exact .r640
    · exact .r976
    · exact .r1344
  have hfr : ∀ (e : frodokem.FrodoKemKeygenError),
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
        (core.convert.FromSame frodokem.FrodoKemKeygenError) (.Err e) = ok (.Err e) :=
    fun _ => rfl
  unfold frodokem.frodokem_encaps
  step*
  /- Length-check (PK) -/
  by_cases h_pk : public_key.length = pkLen p
  swap
  · /- PK length mismatch → WrongPublicKeyLen, both output buffers unchanged -/
    have h_pk_ne : (public_key.len != expected) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq
      exact h_pk (by have := congrArg Std.UScalar.val heq
                     simpa [Std.Slice.len, expected_post] using this)
    simp only [h_pk_ne, if_true]
    step as ⟨ cf, hcf ⟩; simp only [hcf]
    simp only [hfr]
    exact ⟨rfl, expected_post, h_pk, rfl, rfl⟩
  have h_pk_eq : public_key.len = expected := by
    apply Std.UScalar.eq_of_val_eq
    simp [Std.Slice.len, h_pk, expected_post]
  simp only [h_pk_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
  step*
  /- Length-check (CT) -/
  by_cases h_ct : ciphertext.length = ctLen p
  swap
  · /- CT length mismatch → WrongCiphertextLen, both output buffers unchanged -/
    have h_ct_ne : (ciphertext.len != expected1) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq
      exact h_ct (by have := congrArg Std.UScalar.val heq
                     simpa [Std.Slice.len, expected1_post] using this)
    simp only [h_ct_ne, if_true]
    step as ⟨ cf, hcf ⟩; simp only [hcf]
    simp only [hfr]
    exact ⟨rfl, expected1_post, h_pk, h_ct, rfl, rfl⟩
  have h_ct_eq : ciphertext.len = expected1 := by
    apply Std.UScalar.eq_of_val_eq
    simp [Std.Slice.len, h_ct, expected1_post]
  simp only [h_ct_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
  step*
  /- Length-check (SS) -/
  by_cases h_ss : shared_secret.length = ssLen p
  swap
  · /- SS length mismatch → WrongSharedSecretLen, both output buffers unchanged -/
    have h_ss_ne : (shared_secret.len != expected2) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq
      exact h_ss (by have := congrArg Std.UScalar.val heq
                     simpa [Std.Slice.len, expected2_post] using this)
    simp only [h_ss_ne, if_true]
    step as ⟨ cf, hcf ⟩; simp only [hcf]
    simp only [hfr]
    exact ⟨rfl, expected2_post, h_pk, h_ct, h_ss, rfl, rfl⟩
  have h_ss_eq : shared_secret.len = expected2 := by
    apply Std.UScalar.eq_of_val_eq
    simp [Std.Slice.len, h_ss, expected2_post]
  simp only [h_ss_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
  simp only [step_simps]
  let* ⟨ cf2, cf2_post ⟩ ←
    core.result.Result.Insts.CoreOpsTry.branch.step_spec
  spec_split
  · let* ⟨ i, i_post ⟩ ← Inst_BYTES_LENSEC.spec_p
    let* ⟨ i1, i1_post ⟩ ← Inst_BYTES_SALT.spec_p
    let* ⟨ i2, i2_post ⟩ ← Usize.add_spec
    · rcases p with ⟨sl, var, prg⟩
      cases h_std
      cases sl <;> simp_all [bytesLensec, bytesSalt,
        Spec.FrodoKEM.lensec, Spec.FrodoKEM.lensalt] <;> scalar_tac
    let* ⟨ tape, rnd, rnd_post1, rnd_post2 ⟩ ← random_bytes.spec
    let* ⟨ ciphertext1, shared_secret1, ciphertext1_post ⟩ ←
      frodokem_encaps_alg.spec
    · show rnd.deref.length = bytesLensec p.sl + bytesSalt p
      rw [show rnd.deref.length = rnd.length from rfl, rnd_post1,
        i2_post, i_post, i1_post]
    let* ⟨ _wiped, _wipe_len, _wipe_val ⟩ ← zeroize_vec_u8.spec
    obtain ⟨h_ct', h_ss', h_ct_eq', h_ss_eq'⟩ := ciphertext1_post
    have h_total_len : rnd.deref.length =
        bytesLensec p.sl + bytesSalt p := by
      rw [show rnd.deref.length = rnd.length from rfl, rnd_post1,
        i2_post, i_post, i1_post]
    have h_byte_at : ∀ (j : Nat) (hj : j < rnd.deref.length),
        (rnd.deref.val[j]'hj).bv = tape j := by
      intro j hj
      exact rnd_post2 j hj
    have h_lo : bytesLensec p.sl ≤
        bytesLensec p.sl + bytesSalt p := by scalar_tac
    have h_u_eq :
        slice (rnd.deref.toSpec _ h_total_len) 0 (bytesLensec p.sl)
            (by rw [Nat.zero_add]; exact h_lo) =
          (RandomTape.readBytes tape (bytesLensec p.sl)).1 := by
      apply Vector.ext
      intro j hj
      simp only [slice, RandomTape.readBytes, Vector.getElem_ofFn,
        Slice.toSpec, sliceToSpecBytes, Nat.zero_add]
      exact h_byte_at j (by rw [h_total_len]; scalar_tac)
    have h_salt_eq :
        slice (rnd.deref.toSpec _ h_total_len) (bytesLensec p.sl)
            (bytesSalt p) (by scalar_tac) =
          ((RandomTape.readBytes tape (bytesLensec p.sl)).2.readBytes
            (bytesSalt p)).1 := by
      apply Vector.ext
      intro j hj
      simp only [slice, RandomTape.readBytes, Vector.getElem_ofFn,
        Slice.toSpec, sliceToSpecBytes]
      exact h_byte_at (bytesLensec p.sl + j)
        (by rw [h_total_len]; scalar_tac)
    refine ⟨tape, h_pk, h_ct', h_ss', ?_, ?_⟩
    · rw [← h_ct_eq', h_u_eq, h_salt_eq]
    · rw [← h_ss_eq', h_u_eq, h_salt_eq]
  · rename_i residual _
    agrind

end Properties.FrodoKEM
