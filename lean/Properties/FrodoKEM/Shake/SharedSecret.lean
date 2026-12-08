/-
  Shake/SharedSecret.lean — `shake_shared_secret` (concatenate ct ‖ k,
  SHAKE to shared secret).

  Rust source: `src/frodokem/mod.rs::shake_shared_secret` (L658).
  Spec: realises the final SHAKE in `Spec.Encapsulate`/`Spec.Decapsulate`
  (Spec.lean L598/L640): `ss = SHAKE p (ct ‖ k') (lensec)`.

  ## Algorithm

  1. Allocate `shake_ss` of length `ct_len + lensec`.
  2. Copy `ciphertext` into `shake_ss[..ct_len]`.
  3. Copy `k` into `shake_ss[ct_len..]`.
  4. `P::shake(shared_secret, &shake_ss)`.
  5. Wipe `shake_ss`.

  ## FC

  `shared_secret' = (SHAKE sl (ciphertext.val ++ k.val) (lensec * 8))`.

  Side conditions: `shared_secret.length = bytesLensec sl`,
  `ciphertext.length = ctLen sl`, `k.length = bytesLensec sl`.

  ## Informal proof

  Identical pattern to `shake_pkh_msg_salt`, with a 2-piece
  concatenation in place of 3.
-/
import Properties.FrodoKEM.Basic
import Properties.FrodoKEM.Shake.Bridge
import Properties.Iterators

open Aeneas Aeneas.Std Result
open Spec
open Spec.Notations
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/-! ## 2-slab bridge helpers (mirrors of the 3-slab ones in PkhMsgSalt) -/

private theorem replicate_setSlice_append2 {α : Type} (a b : List α) (d : α) :
    ((List.replicate (a.length + b.length) d).setSlice! 0 a).setSlice! a.length b
    = a ++ b := by
  simp +arith [List.setSlice!]

private theorem sliceToSpecBytes_toList' (s : Slice Std.U8) (n : ℕ) (h : s.length = n) :
    (sliceToSpecBytes s n h).toArray.toList = s.val.map (·.bv) := by
  have hs : s.val.length = n := by simp [Slice.length] at h; exact h
  subst hs
  simp [sliceToSpecBytes, Vector.toArray_ofFn, Array.toList_ofFn,
        List.ofFn_getElem_eq_map s.val (·.bv)]

private theorem sliceToSpecBytes_append2_toArray
    (s a b : Slice Std.U8) {n_a n_b : ℕ}
    (h_a : a.length = n_a) (h_b : b.length = n_b)
    (h_concat : s.val = a.val ++ b.val)
    {n : ℕ} (h_n : s.length = n) :
    (s.toSpec n h_n).toArray =
      (a.toSpec n_a h_a ‖ b.toSpec n_b h_b).toArray := by
  apply Array.toList_inj.mp
  show (sliceToSpecBytes s n h_n).toArray.toList = _
  rw [sliceToSpecBytes_toList',
      show ((a.toSpec n_a h_a) ‖ b.toSpec n_b h_b).toArray =
           (a.toSpec n_a h_a).toArray ++ (b.toSpec n_b h_b).toArray from rfl,
      Array.toList_append,
      sliceToSpecBytes_toList', sliceToSpecBytes_toList',
      h_concat, List.map_append]

private theorem SHAKE_cast_eq'
    (sl : SecurityLevel) {l1 l2 : ℕ}
    {A1 : 𝔹 l1} {A2 : 𝔹 l2} (h_A : A1.toArray = A2.toArray)
    {n1 n2 : ℕ} (h_n : n1 = n2)
    {m : ℕ} (h_cast1 : n1 / 8 = m) (h_cast2 : n2 / 8 = m) :
    (SHAKE sl A1 n1).cast h_cast1 = (SHAKE sl A2 n2).cast h_cast2 := by
  have h_l : l1 = l2 := by
    have h1 : A1.toArray.size = l1 := A1.size_toArray
    have h2 : A2.toArray.size = l2 := A2.size_toArray
    rw [h_A] at h1; rw [← h1, h2]
  subst h_l
  subst h_n
  have : A1 = A2 := Vector.toArray_inj.mp h_A
  rw [this]

/-- **Spec for `shake_shared_secret`** — full FC. -/
@[step]
theorem shake_shared_secret.spec
    (p : Params)
    (h_std : p.variant = .Standard)
    (shared_secret ciphertext k : Slice Std.U8)
    (h_ss : shared_secret.length = bytesLensec p.sl)
    (h_ct : ciphertext.length = ctLen p)
    (h_k : k.length = bytesLensec p.sl) :
    frodokem.shake_shared_secret p.Inst shared_secret ciphertext k
      ⦃ ss' =>
          ∃ (h_len' : ss'.length = shared_secret.length),
            ss'.toSpec shared_secret.length h_len' =
              (SHAKE p.sl
                  (ciphertext.toSpec _ h_ct ‖
                   k.toSpec _ h_k)
                  (shared_secret.length * 8)).cast (by simp) ⦄ := by
  unfold frodokem.shake_shared_secret
  -- Both sums (ct_len + lensec) stay well under Usize.max for all three parameter sets.
  have h_bound : ctLen p + bytesLensec p.sl ≤ Std.Usize.max := by
    simp only [ctLen, c1Len, c2Len, bytesLensec, lensec, lensalt, D, n, nbar]
    cases h : p with | mk sl mode _ => cases sl <;> cases mode <;> scalar_tac
  let* ⟨ right_val, h_rv ⟩ ← Inst_BYTES_LENSEC.spec_p
  step
  let* ⟨ right_val1, h_rv1 ⟩ ← Inst_CT_LEN.spec_p p h_std
  step
  step
  let* ⟨ i, h_i ⟩ ← Usize.add_spec
  let* ⟨ shake_ss, h_input_val, h_input_len ⟩ ← alloc.vec.from_elem_spec
  -- Slab 1: [0, ct_len) ← ciphertext
  let* ⟨ s, back0, h_s_val, h_s_len, h_back0 ⟩ ← alloc.vec.Vec.index_mut_RangeTo_spec
  let* ⟨ s1, h_s1 ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  have h_back0_len : ∀ s', (back0 s').length = shake_ss.length := by
    intro s'; have := h_back0 s'
    simp [alloc.vec.Vec.length, this]
  -- Slab 2: [ct_len, len) ← k
  let* ⟨ s2, back1, h_s2_val, h_s2_len, h_back1 ⟩ ← alloc.vec.Vec.index_mut_RangeFrom_spec
  let* ⟨ s3, h_s3 ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  -- SHAKE
  let* ⟨ ss', h_ss_len, h_out_eq ⟩ ← Params.shake.spec_p
  -- wipe
  let* ⟨ _wiped, _wipe_len, _wipe_val ⟩ ← zeroize_vec_u8.spec
  refine ⟨h_ss_len, ?_⟩
  have h1 : (back1 s3).val = ((back0 s1).val).setSlice! right_val1.val s3.val := h_back1 s3
  have h0 : (back0 s1).val = shake_ss.val.setSlice! 0 s1.val := h_back0 s1
  have hrv1 : (↑right_val1 : ℕ) = ciphertext.val.length := by
    have := h_ct; simp only [Slice.length] at this; scalar_tac
  have h_i_val : (↑i : ℕ) = ciphertext.val.length + k.val.length := by
    have hct := h_ct; have hk := h_k
    simp only [Slice.length] at hct hk
    rw [h_i]; scalar_tac
  have h_back1_val : (back1 s3).val = ciphertext.val ++ k.val := by
    rw [h1, h0, h_s3, h_s1, h_input_val, h_i_val,
        show (↑right_val1 : ℕ) = ciphertext.val.length from hrv1]
    have := replicate_setSlice_append2 ciphertext.val k.val 0#u8
    convert this
  rw [h_out_eq]
  have h_deref_val : (back1 s3).deref.val = ciphertext.val ++ k.val := h_back1_val
  apply SHAKE_cast_eq'
  · exact sliceToSpecBytes_append2_toArray (s := (back1 s3).deref)
      (a := ciphertext) (b := k) h_ct h_k h_deref_val _
  · ring

end Properties.FrodoKEM
