import Properties.FrodoKEM.Basic
import Properties.FrodoKEM.Basic.CtHelpers
import Properties.FrodoKEM.Encoding.Pack
import Properties.FrodoKEM.Matrix.MulAddAsPlusE
import Properties.FrodoKEM.Shake.AndSample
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

/-! ## Spec-level intermediate helpers for `KeyGen`

These mirror the `let`-bindings of `Spec.FrodoKEM.KeyGenInternal` (§7.1.1)
one-for-one,
so that the implementation's phase outputs (`keygen_derive`) can be stated
against the same spec-level quantities and `keygen_alg.spec` can compose them
into `KeyGenInternal` via `KeyGen_characterization`.  Parallels the `decaps*` helpers
in `Decaps.lean`. -/

/-- `seedA = SHAKE(z)` (§7.1 step 1). -/
noncomputable def keygenSeedA (p : Params) (z : 𝔹 (lenA / 8)) : 𝔹 16 :=
  SHAKE p.sl z lenA

/-- `ST = SampleMatrix(r[0 : 2·nbar·n])` where `r = SHAKE(0x5F ‖ seedSE)`. -/
noncomputable def keygenST (p : Params) (seedSE : 𝔹 (lenSE p / 8)) :
    MatrixQ nbar (n p) (q p) :=
  let r := SHAKE p.sl (#v[(0x5F : Byte)] ‖ seedSE) (16 * 2 * n p * nbar)
  SampleMatrix p.sl (slice r 0 (2 * nbar * n p) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))

/-- `E = SampleMatrix(r[2·nbar·n : 2·n·nbar])`. -/
noncomputable def keygenE (p : Params) (seedSE : 𝔹 (lenSE p / 8)) :
    MatrixQ (n p) nbar (q p) :=
  let r := SHAKE p.sl (#v[(0x5F : Byte)] ‖ seedSE) (16 * 2 * n p * nbar)
  SampleMatrix p.sl (slice r (2 * nbar * n p) (2 * n p * nbar) (by
    rcases p with ⟨sl, v, pr⟩; cases sl <;> grind))

/-- `B = A·S + E` where `A = Gen(seedA)`, `S = STᵀ` (§7.1 steps 2,6). -/
noncomputable def keygenB (p : Params) (seedA : 𝔹 16) (seedSE : 𝔹 (lenSE p / 8)) :
    MatrixQ (n p) nbar (q p) :=
  Gen p seedA * (keygenST p seedSE)ᵀ + keygenE p seedSE

/-- `pk = seedA ‖ Pack(B)` (§7.1 steps 7,8). -/
noncomputable def keygenPk (p : Params) (seedA : 𝔹 16) (seedSE : 𝔹 (lenSE p / 8)) :
    𝔹 (pkLen p) :=
  seedA ‖ Pack p.sl (keygenB p seedA seedSE)

/-- `pkh = SHAKE(pk)` (§7.1 step 9). -/
noncomputable def keygenPkh (p : Params) (seedA : 𝔹 16) (seedSE : 𝔹 (lenSE p / 8)) :
    𝔹 (ssLen p) :=
  SHAKE p.sl (keygenPk p seedA seedSE) (lensec p)

/-- `sk`'s `S^T`-component = `encodeSignedMatrix(ST)` (§7.1 step 10). -/
noncomputable def keygenSkBytes (p : Params) (seedSE : 𝔹 (lenSE p / 8)) :
    𝔹 (stLen p) :=
  encodeSignedMatrix p.sl (keygenST p seedSE)

/-- **Characterization of `KeyGenInternal`** in `keygen*` helper terms.

`KeyGenInternal` returns `(pk, sk)` with `pk = seedA ‖ b` and
`sk = s ‖ pk ‖ encodeSignedMatrix(ST) ‖ pkh`.  Because the helpers above are
literal copies of `KeyGenInternal`'s `let`-bindings, this is `unfold` + `rfl`.  This
is the spec-side target that `keygen_alg.spec`'s phase composition matches. -/
theorem KeyGen_characterization (p : Params)
    (s : 𝔹 (ssLen p)) (seedSE : 𝔹 (lenSE p / 8)) (z : 𝔹 (lenA / 8)) :
    KeyGenInternal p s seedSE z =
      (keygenPk p (keygenSeedA p z) seedSE,
       s ‖ keygenPk p (keygenSeedA p z) seedSE ‖
         keygenSkBytes p seedSE ‖ keygenPkh p (keygenSeedA p z) seedSE) := by
  unfold KeyGenInternal keygenPk keygenSkBytes keygenPkh keygenSeedA keygenB keygenST keygenE
  rfl

/-! ## Decomposition of `keygen_alg`

`keygen_alg` (≈ 48 monadic positions) is decomposed into two phase helpers,
keeping the buffer splits and the final back-fn reassembly in the parent:

* **`keygen_validate`** — the three length `massert`s + length derivations;
  returns `(PK_LEN, BYTES_LENSEC, BYTES_SEED_SE)`.  No back-functions.
* **`keygen_derive`** — the algorithmic core: zero the sample buffer, sample
  `ST‖E`, compute `B = A·S+E`, pack `b`, assemble `pk`, hash `pkh`, copy `pk`
  into `sk`, and encode `ST` into `sk`.  It returns concrete slices
  `(public_key1, pkh1, sk_public1, sk_bytes1)` — no escaping back-functions:
  the sample-buffer closures `deref_mut_back` (15→17), `deref_mut_back1`
  (18→28) and `split_at_mut_back4` (20→27) are each created **and** consumed
  inside the block, and the public-key reassembly closure `split_at_mut_back`
  is passed *in* (via `h_back`) and applied internally.  The only clean finer
  cut is at the first `deref_mut_back` boundary (positions 14–17, the
  `from_elem`/`shake_and_sample` sub-block); it is not taken because the whole
  block is sub-threshold (≈ 12 monadic calls, straight-line, no control flow),
  so a further split would add a phase spec without reducing `step*` burden.

The parent threads the buffer splits, the `s`-copy and the `seedA`-hash, and
applies the three secret-key reassembly closures at the end. -/
#decompose frodokem.keygen_internal keygen_internal.fold
  letRange 0 14 => keygen_validate
  letRange 14 16 => keygen_derive

/-! ## Phase specs -/

/-- **Spec for `keygen_validate`** — the three length checks pass (given the
length preconditions) and the returned constants equal the spec lengths. -/
@[local step]
theorem keygen_validate.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (public_key secret_key rnd : Slice U8)
    (h_pk : public_key.length = pkLen p)
    (h_sk : secret_key.length = skLen p)
    (h_rnd : rnd.length = bytesLensec p + bytesSeedSE p + lenA / 8) :
    keygen_validate p.Inst public_key secret_key rnd
      ⦃ (right_val, i, i1) =>
          right_val.val = pkLen p ∧
          i.val = bytesLensec p ∧
          i1.val = bytesSeedSE p ⦄ := by
  /- Informal proof.
     `unfold keygen_validate`.  `step*` evaluates the trait length accessors
     via the `@[local step]` `Inst_*.spec_p` lemmas:
       - `right_val ← PK_LEN`  gives `right_val.val = pkLen p`,
       - `i ← BYTES_LENSEC`    gives `i.val = bytesLensec p`,
       - `i1 ← BYTES_SEED_SE`  gives `i1.val = bytesSeedSE p`.
     The three `massert`s are discharged from `h_pk`, `h_sk`, `h_rnd`:
       - `public_key.len = PK_LEN`           ← `h_pk` + `right_val.val = pkLen p`,
       - `secret_key.len = SK_LEN`           ← `h_sk` + `Inst_SK_LEN.spec_p`,
       - `rnd.len = wrapping_add (wrapping_add BYTES_LENSEC BYTES_SEED_SE)
                                 BYTES_SEED_A`
           ← `h_rnd` (the wrapping adds do not overflow for the in-scope
             parameter sets — discharge with `scalar_tac` after the
             `bytesLensec/bytesSeedSE/lenA` values are pinned by `cases p.sl`).
     The remaining goal is the conjunction of the three returned-value
     equations, closed by `agrind` / the `Inst_*` postconditions. -/
  unfold keygen_validate
  step*
  rcases p with ⟨sl, var, prg⟩; cases h_std
  cases sl <;> simp_all [pkLen, bLen, bytesLensec, bytesSeedSE, lensec, lenSE, lenA]
  · apply UScalar.eq_of_val_eq
    have hsz : (300 : Nat) < Usize.size := by scalar_tac
    simp only [Usize.wrapping_add_val_eq, BYTES_SEED_A_val, UScalar.size_UScalarTyUsize,
      i_post, i1_post]
    grind
  · apply UScalar.eq_of_val_eq
    have hsz : (300 : Nat) < Usize.size := by scalar_tac
    simp only [Usize.wrapping_add_val_eq, BYTES_SEED_A_val, UScalar.size_UScalarTyUsize,
      i_post, i1_post]
    grind
  · apply UScalar.eq_of_val_eq
    have hsz : (300 : Nat) < Usize.size := by scalar_tac
    simp only [Usize.wrapping_add_val_eq, BYTES_SEED_A_val, UScalar.size_UScalarTyUsize,
      i_post, i1_post]
    grind

/-- **Spec for `keygen_derive`** — the algorithmic core of `keygen_alg`.

Given the seed-A buffer `seed_a1` (`= seedA`) and the `seedSE` buffer
`seed_se`, plus the public-key reassembly closure `split_at_mut_back`, it
produces:
* `public_key1 = pk = seedA ‖ Pack(B)`  (`keygenPk`),
* `pkh1        = SHAKE(pk)`              (`keygenPkh`),
* `sk_public1  = pk`                     (copy of `public_key1`),
* `sk_bytes1   = encodeSignedMatrix(ST)` (`keygenSkBytes`).

`h_back` is the public-key `split_at_mut` back-function contract supplied by
the parent. -/
@[local step]
theorem keygen_derive.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (split_at_mut_back : Slice U8 × Slice U8 → Slice U8)
    (pk_b sk_public sk_bytes pkh seed_se seed_a1 : Slice U8)
    (i4 i8 : Usize)
    (h_i4 : i4.val = n p)
    (h_i8 : i8.val = 2 * n p * nbar)
    (h_pk_b : pk_b.length = bLen p)
    (h_sk_public : sk_public.length = pkLen p)
    (h_sk_bytes : sk_bytes.length = stLen p)
    (h_pkh : pkh.length = ssLen p)
    (h_seed_se : seed_se.length = lenSE p / 8)
    (h_seed_a1 : seed_a1.length = 16)
    (h_back : ∀ (s0' s1' : Slice U8),
        s0'.length = 16 → s1'.length = bLen p →
          (split_at_mut_back (s0', s1')).val = s0'.val ++ s1'.val ∧
          (split_at_mut_back (s0', s1')).length = pkLen p) :
    keygen_derive p.Inst split_at_mut_back pk_b sk_public i4 sk_bytes pkh
        seed_se seed_a1 i8
      ⦃ public_key1 pkh1 sk_public1 sk_bytes1 =>
          ∃ (h_pk1 : public_key1.length = pkLen p)
            (h_pkh1 : pkh1.length = ssLen p)
            (h_skp1 : sk_public1.length = pkLen p)
            (h_skb1 : sk_bytes1.length = stLen p),
            public_key1.toSpec _ h_pk1 =
              keygenPk p (seed_a1.toSpec 16 h_seed_a1) (seed_se.toSpec _ h_seed_se) ∧
            pkh1.toSpec _ h_pkh1 =
              keygenPkh p (seed_a1.toSpec 16 h_seed_a1) (seed_se.toSpec _ h_seed_se) ∧
            sk_public1.toSpec _ h_skp1 =
              keygenPk p (seed_a1.toSpec 16 h_seed_a1) (seed_se.toSpec _ h_seed_se) ∧
            sk_bytes1.toSpec _ h_skb1 =
              keygenSkBytes p (seed_se.toSpec _ h_seed_se) ⦄ := by
  /- Informal proof.
     `unfold keygen_derive`, then `step*` through the body (≈ 17 calls).
     The key intermediate facts produced by the sub-specs:

     1. `from_elem`/`deref_mut`: `t`-buffer of length `i8 = 2·n·nbar` zeros.
     2. `shake_and_sample.spec` (pfx = 95 = 0x5F): for the resulting `s1`
        (length `2·n·nbar`), every cell satisfies
        `u16ToZq (s1[k]) = Sample(slice (SHAKE(0x5F ‖ seedSE) (2·(2·n·nbar)·8)) (2k) 2)`.
        Combined with `toMatrixQ_eq_SampleMatrix` (as in `reencrypt_encrypt`),
        `toMatrixQ (first half of s1) = keygenST` and
        `toMatrixQ (second half) = keygenE`.
     3. `split_at_mut s2 i9` (i9 = i4·NBAR = n·nbar): `s3` = ST half,
        `e` = E half; `split_at_mut_back4` reassembles them.
     4. `frodo_mul_add_as_plus_e.spec` on `(e, s3, seed_a1)`:
        `toMatrixQ e1 = GenAES(seedA) · (toMatrixQ s3)ᵀ + toMatrixQ e`
                      = Gen p seedA · STᵀ + E = keygenB`  (uses `h_aes` to
        rewrite `GenAES = Gen p`, and steps 2–3 for `toMatrixQ s3 = ST`,
        `toMatrixQ e = E`).
     5. `frodo_pack.spec` on `(pk_b, e1)`: `pk_b1.toSpec = Pack(keygenB) = b`,
        `pk_b1.length = bLen p`.
     6. `public_key1 := split_at_mut_back (seed_a1, pk_b1)`.  By `h_back`
        (with `seed_a1.length = 16`, `pk_b1.length = bLen p`):
        `public_key1.val = seed_a1.val ++ pk_b1.val`, `length = pkLen p`.
        Via `Slice.toSpec_concat`: `public_key1.toSpec = seedA ‖ b = keygenPk`.
     7. `Params.shake.spec_p` on `(pkh, public_key1)`:
        `pkh1.toSpec = SHAKE(public_key1.toSpec)(lensec) = SHAKE(pk)(lensec)
                     = keygenPkh`.
     8. `copy_from_slice.step.spec` on `(sk_public, public_key1)`:
        `sk_public1.val = public_key1.val`, so `sk_public1.toSpec = keygenPk`.
     9. `u16_to_bytes_le_into.spec` on `(sk_bytes, s3)` + the
        `sliceToSpec_eq_encodeSignedMatrix` bridge (with the
        sample-range guarantee from step 2):
        `sk_bytes1.toSpec = encodeSignedMatrix(toMatrixQ s3) = encodeSignedMatrix ST
                          = keygenSkBytes`.
    10. The remaining steps (`s4 := split_at_mut_back4 (s3, e1)`, the
        `deref_mut`/`wipe` of the sample buffer) do not affect the four
        outputs; the wipe target is the (now spent) `t`-buffer.

     Provide the four length witnesses (`h_pk1` from step 6, `h_pkh1` from
     step 7, `h_skp1` from step 8, `h_skb1` from step 9) and the four FC
     equalities (steps 6–9). -/
  unfold keygen_derive
  simp only [step_simps]
  let* ⟨ t, t_post1, t_post2 ⟩ ← alloc.vec.from_elem_spec
  let* ⟨ s, deref_mut_back, s_post1, s_post2, s_post3, s_post4 ⟩ ← alloc.vec.Vec.deref_mut.step.spec
  let* ⟨ s1, s1_post1, s1_post2, s1_post3 ⟩ ← shake_and_sample.spec
  · simp only [s_post2, t_post2, h_i8, nbar_eq_8]; have := n_le_1344 p; scalar_tac
  let* ⟨ s2, deref_mut_back1, s2_post1, s2_post2, s2_post3, s2_post4 ⟩ ← alloc.vec.Vec.deref_mut.step.spec
  let* ⟨ i9, i9_post ⟩ ← Usize.mul_spec
  · simp only [h_i4, NBAR_val]; have := n_le_1344 p; scalar_tac
  let* ⟨ s3, e, split_at_mut_back4, s3_post1, s3_post2, s3_post3, s3_post4, s3_post5 ⟩ ←
    core.slice.Slice.split_at_mut.spec
  · simp only [s2_post2, s_post4, s1_post1, s_post2, t_post2, h_i8, i9_post, h_i4, NBAR_val,
      nbar_eq_8]
    have := n_le_1344 p; scalar_tac
  let* ⟨ e1, e1_post1, e1_post2 ⟩ ← frodo_mul_add_as_plus_e.spec
  · simp only [s3_post2, s2_post2, s_post4, s1_post1, s_post2, t_post2, h_i8, i9_post, h_i4,
      NBAR_val, nbar_eq_8]
    have := n_le_1344 p; scalar_tac
  let* ⟨ pk_b1, pk_b1_post1, pk_b1_post2 ⟩ ← frodo_pack.spec
  · exact n_pos p
  let* ⟨ pkh1, pkh1_post1, pkh1_post2 ⟩ ← Params.shake.spec_p (p := p)
  let* ⟨ sk_public1, sk_public1_post1, sk_public1_post2 ⟩ ← copy_from_slice.step.spec
  let* ⟨ sk_bytes1, sk_bytes1_post1, sk_bytes1_post2 ⟩ ← u16_to_bytes_le_into.spec
  let* ⟨ _wiped, _wipe_len, _wipe_val ⟩ ← zeroize_vec_u16.spec
  have hs3_len : s3.length = nbar * n p.sl := by
    simp only [s3_post1, i9_post, h_i4, NBAR_val, nbar_eq_8]; ring
  have h_s1_len : s1.length = 2 * n p.sl * nbar := by
    rw [s1_post1, s_post2, t_post2, h_i8]
  have h_s_len : s.length = 2 * n p.sl * nbar := by rw [s_post2, t_post2, h_i8]
  have hST : toMatrixQ p.sl (sliceToMatrixU16 s3 hs3_len) =
      keygenST p (seed_se.toSpec _ h_seed_se) := by
    unfold keygenST
    apply toMatrixQ_eq_SampleMatrix
    intro k hk
    have hk_s3 : k < s3.length := hs3_len ▸ hk
    have hk_s1 : k < s1.length := by
      rw [h_s1_len]; simp only [nbar_eq_8] at hk ⊢; omega
    rw [sliceToMatrixU16_getElem, slice_slice]; simp only [Nat.zero_add]
    have h1 : (↑s3 : List U16)[k]'(by simpa using hk_s3) =
        (↑s1 : List U16)[k]'(by simpa using hk_s1) := by
      simp only [s3_post3, s2_post1, s_post3, List.getElem_take]
    rw [h1, s1_post2 k hk_s1]
    apply congrArg (Sample p.sl)
    apply Vector.ext
    intro j hj
    simp only [Spec.slice, Vector.getElem_cast, Vector.getElem_ofFn]
    apply Spec.FrodoKEM.SHAKE_getElem_cast_eq
    · rfl
    · rw [h_s_len]; ring
    · rfl
    · rfl
    · have := n_pos p; simp only [nbar_eq_8] at hk h_s_len ⊢; omega
    · have := n_pos p; simp only [nbar_eq_8] at hk h_s_len ⊢; omega
  have h_s2_len : s2.length = 2 * n p.sl * nbar := by rw [s2_post2, s_post4, h_s1_len]
  have h_e_len : e.length = n p.sl * nbar := by
    simp only [s3_post2, h_s2_len, i9_post, h_i4, NBAR_val, nbar_eq_8]; omega
  have hi9 : (↑i9 : ℕ) = n p.sl * nbar := by
    simp only [i9_post, h_i4, NBAR_val, nbar_eq_8]
  have hE : toMatrixQ p.sl (sliceToMatrixU16 e h_e_len) =
      keygenE p (seed_se.toSpec _ h_seed_se) := by
    unfold keygenE
    apply toMatrixQ_eq_SampleMatrix
    intro k hk
    have hk_e : k < e.length := by rw [h_e_len]; exact hk
    have hik_s1 : ↑i9 + k < s1.length := by
      rw [h_s1_len, hi9]; simp only [nbar_eq_8] at hk ⊢; omega
    rw [sliceToMatrixU16_getElem, slice_slice]
    have h1 : (↑e : List U16)[k]'(by simpa using hk_e) =
        (↑s1 : List U16)[↑i9 + k]'(by simpa using hik_s1) := by
      simp only [s3_post4, s2_post1, s_post3, List.getElem_drop]
    rw [h1, s1_post2 (↑i9 + k) hik_s1]
    apply congrArg (Sample p.sl)
    apply Vector.ext
    intro j hj
    simp only [Spec.slice, Vector.getElem_cast, Vector.getElem_ofFn]
    apply Spec.FrodoKEM.SHAKE_getElem_cast_eq
    · rfl
    · rw [h_s_len]; ring
    · rfl
    · rw [hi9]; ring
    · have := n_pos p; have h9 := hi9; simp only [nbar_eq_8] at hk h9 h_s_len ⊢; omega
    · have := n_pos p; have h9 := hi9; simp only [nbar_eq_8] at hk h9 ⊢; omega
  have hB : toMatrixQ p.sl (sliceToMatrixU16 e1 e1_post1) =
      keygenB p (seed_a1.toSpec 16 h_seed_a1) (seed_se.toSpec _ h_seed_se) := by
    rw [e1_post2, hST, hE]
    unfold keygenB
    have hGen : Gen p (seed_a1.toSpec 16 h_seed_a1) =
        GenAES p.sl (seed_a1.toSpec 16 h_seed_a1) := by simp [Spec.FrodoKEM.Gen, h_aes]
    rw [hGen]
    congr 2
  have hpkb_len : pk_b1.length = bLen p.sl := pk_b1_post1
  have hpub_len : (split_at_mut_back (seed_a1, pk_b1)).length = pkLen p.sl :=
    (h_back seed_a1 pk_b1 h_seed_a1 hpkb_len).2
  have hpub_val : (split_at_mut_back (seed_a1, pk_b1)).val = seed_a1.val ++ pk_b1.val :=
    (h_back seed_a1 pk_b1 h_seed_a1 hpkb_len).1
  have hpub : (split_at_mut_back (seed_a1, pk_b1)).toSpec (pkLen p.sl) hpub_len =
      keygenPk p (seed_a1.toSpec 16 h_seed_a1) (seed_se.toSpec _ h_seed_se) := by
    unfold keygenPk
    rw [Slice.toSpec_concat h_seed_a1 hpkb_len hpub_val hpub_len (by simp [pkLen, bLen]),
      pk_b1_post2, hB]
    simp [Vector.cast_rfl]
  refine ⟨hpub_len, pkh1_post1.trans h_pkh, sk_public1_post1.trans h_sk_public,
          sk_bytes1_post1.trans h_sk_bytes, hpub, ?_, ?_, ?_⟩
  · have hrec2 : pkh1.toSpec (ssLen p.sl) (pkh1_post1.trans h_pkh) =
        (SHAKE p.sl
          ((split_at_mut_back (seed_a1, pk_b1)).toSpec
            (split_at_mut_back (seed_a1, pk_b1)).length (by rw [hpub_len]))
          (8 * pkh.length)).cast (by omega) :=
      Slice.toSpec_recast pkh1 pkh1_post1 (pkh1_post1.trans h_pkh) h_pkh (by omega) pkh1_post2
    rw [hrec2]
    unfold keygenPkh
    have hlensec : 8 * pkh.length = lensec p := by
      rw [h_pkh]; rcases p with ⟨sl, v, pr⟩; cases sl <;> simp [ssLen, lensec]
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_cast]
    apply Spec.FrodoKEM.SHAKE_getElem_cast_eq
    · exact hpub_len
    · exact hlensec
    · exact (Slice.toSpec_toArray_eq (split_at_mut_back (seed_a1, pk_b1)) _ (pkLen p.sl)
        (by rw [hpub_len]) hpub_len hpub_len).trans (congrArg Vector.toArray hpub)
    · rfl
    · simpa [Slice.length, h_pkh] using hi
    · simpa [ssLen] using hi
  · rw [← hpub]
    apply Vector.ext; intro i hi
    simp only [Slice.toSpec, sliceToSpecBytes, Vector.getElem_ofFn, sk_public1_post2]
  · unfold keygenSkBytes
    rw [← hST]
    have hrange : ∀ k : ℕ, (hk : k < s3.length) →
        (s3.val[k]'hk).val ≤ d p.sl ∨ 2 ^ 16 - d p.sl ≤ (s3.val[k]'hk).val := by
      intro k hk
      have hks1 : k < s1.length := by
        rw [hs3_len] at hk; rw [h_s1_len]; simp only [nbar_eq_8] at hk ⊢; omega
      have heq : s3.val[k]'hk = s1.val[k]'hks1 := by
        simp only [s3_post3, s2_post1, s_post3, List.getElem_take]
      rw [heq]; exact s1_post3 k hks1
    exact sliceToSpec_eq_encodeSignedMatrix p.sl (n_pos p) sk_bytes1 s3
      (by rw [sk_bytes1_post1, h_sk_bytes]) hs3_len sk_bytes1_post2 hrange

/-! ## `keygen_alg` -/

/-- **Spec for `keygen_alg`** — full FC against `Spec.FrodoKEM.KeyGenInternal`.

Composes `keygen_validate` + the buffer splits + the `s`-copy + the
`seedA`-hash + `keygen_derive`, then matches the assembled `(pk, sk)` against
`KeyGenInternal` via `KeyGen_characterization`. -/
@[step]
theorem keygen_alg.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (public_key secret_key rnd : Slice U8)
    (h_pk : public_key.length = pkLen p)
    (h_sk : secret_key.length = skLen p)
    (h_rnd : rnd.length = bytesLensec p + bytesSeedSE p + lenA / 8) :
    frodokem.keygen_internal p.Inst public_key secret_key rnd
      ⦃ (public_key', secret_key') =>
          ∃ (h_pk' : public_key'.length = pkLen p)
            (h_sk' : secret_key'.length = skLen p),
            let pk' := public_key'.toSpec _ h_pk'
            let sk' := secret_key'.toSpec _ h_sk'
            let rnd := rnd.toSpec _ h_rnd
            let s      := slice rnd 0 (bytesLensec p)
            let seedSE := slice rnd (bytesLensec p) (bytesSeedSE p)
            let z      := slice rnd (bytesLensec p + bytesSeedSE p) (lenA / 8)
            (pk', sk') = Spec.FrodoKEM.KeyGenInternal p s seedSE z ⦄ := by
  /- Informal proof.
     `rw [keygen_internal.fold]`, then `step*` to compose the phases:

     A. `keygen_validate.spec` → `right_val = pkLen`, `i = bytesLensec`,
        `i1 = bytesSeedSE`.
     B. `split_at_mut public_key BYTES_SEED_A` → `(seed_a, pk_b)` with
        `seed_a.length = 16`, `pk_b.length = pkLen - 16 = bLen`,
        plus `split_at_mut_back`'s contract (feeds `keygen_derive`'s `h_back`).
     C. `split_at_mut secret_key i`, `split_at_mut rest right_val`,
        `split_at_mut rest1 i6` (i6 = 2·N·NBAR = 2·n·nbar = stLen),
        `split_at rnd i`, `split_at rest2 i1`: carve `sk_randomness`,
        `sk_public` (len pkLen), `sk_bytes` (len stLen), `pkh` (len ssLen),
        `randomness_s` (len bytesLensec), `seed_se` (len bytesSeedSE),
        `randomness_a` (len lenA/8).
     D. `copy_from_slice sk_randomness randomness_s`:
        `sk_randomness1.val = randomness_s.val`, so
        `sk_randomness1.toSpec = slice rnd 0 (bytesLensec) = s`.
     E. `Params.shake.spec_p seed_a randomness_a`:
        `seed_a1.toSpec = SHAKE(randomness_a.toSpec)(lenA) = SHAKE(z)(lenA)
                        = keygenSeedA z`   (randomness_a.toSpec = z via
        `Slice.toSpec_eq_slice_drop`/`take` on `rnd`; `8·seed_a.length = lenA`).
     F. `keygen_derive.spec` (preconditions from B,C,E; `h_back` from B):
        `public_key1.toSpec = keygenPk (keygenSeedA z) seedSE`,
        `pkh1.toSpec = keygenPkh ...`, `sk_public1.toSpec = keygenPk ...`,
        `sk_bytes1.toSpec = keygenSkBytes seedSE`.
     G. Reassembly (`split_at_mut_back3/2/1`): each back-fn concatenates its
        two arguments (their contracts from C).  Hence
        `secret_key'.toSpec = s ‖ pk ‖ encodeSignedMatrix(ST) ‖ pkh`
        (= `sk_randomness1 ‖ sk_public1 ‖ sk_bytes1 ‖ pkh1`), via
        `Slice.toSpec_concat`.  And `public_key' = public_key1`.

     Provide `h_pk'`, `h_sk'` (lengths from F,G).  The FC goal
     `(pk', sk') = KeyGenInternal p s seedSE z` follows by `rw
     [KeyGen_characterization]` and matching component-by-component:
       - `pk' = public_key1.toSpec = keygenPk (keygenSeedA z) seedSE`  ✓ (F),
       - `sk' = s ‖ keygenPk ... ‖ keygenSkBytes seedSE ‖ keygenPkh ...`  ✓
         (D,F,G + the `seedSE`/`s`/`z` slices coincide with the parent's
         `randomness_s`/`seed_se`/`randomness_a` toSpecs). -/
  rw [keygen_internal.fold]
  simp only [step_simps]
  let* ⟨ right_val, i, i1, right_val_post1, right_val_post2, right_val_post3 ⟩ ← keygen_validate.spec
  let* ⟨ seed_a, pk_b, split_at_mut_back, seed_a_post1, seed_a_post2, seed_a_post3, seed_a_post4, seed_a_post5 ⟩ ←
    core.slice.Slice.split_at_mut.spec
  let* ⟨ sk_randomness, rest, split_at_mut_back1, sk_randomness_post1, sk_randomness_post2, sk_randomness_post3,
    sk_randomness_post4, sk_randomness_post5 ⟩ ← core.slice.Slice.split_at_mut.spec
  let* ⟨ sk_public, rest1, split_at_mut_back2, sk_public_post1, sk_public_post2, sk_public_post3, sk_public_post4,
    sk_public_post5 ⟩ ← core.slice.Slice.split_at_mut.spec
  · rw [right_val_post1, sk_randomness_post2, h_sk, right_val_post2]
    rcases p with ⟨sl, v, pr⟩
    cases sl <;> simp only [skLen, pkLen, stLen, bytesLensec, bLen, nbar_eq_8, lensec] <;> omega
  let* ⟨ i4, i4_post ⟩ ← Inst_N.spec_p
  let* ⟨ i5, i5_post ⟩ ← Usize.mul_spec
  · have := n_le_1344 p; simp only [i4_post]; scalar_tac
  let* ⟨ i6, i6_post ⟩ ← Usize.mul_spec
  · have := n_le_1344 p; simp only [i5_post, i4_post, NBAR_val]; scalar_tac
  let* ⟨ sk_bytes, pkh, split_at_mut_back3, sk_bytes_post1, sk_bytes_post2, sk_bytes_post3, sk_bytes_post4,
    sk_bytes_post5 ⟩ ← core.slice.Slice.split_at_mut.spec
  · rw [i6_post, i5_post, i4_post, NBAR_val, sk_public_post2, sk_randomness_post2, h_sk,
      right_val_post2, right_val_post1]
    rcases p with ⟨sl, v, pr⟩
    cases sl <;> simp only [skLen, pkLen, stLen, bytesLensec, bLen, nbar_eq_8, lensec] <;> omega
  let* ⟨ randomness_s, rest2, randomness_s_post1, randomness_s_post2, randomness_s_post3, randomness_s_post4 ⟩ ←
    core.slice.Slice.split_at.spec
  let* ⟨ seed_se, randomness_a, seed_se_post1, seed_se_post2, seed_se_post3, seed_se_post4 ⟩ ←
    core.slice.Slice.split_at.spec
  · rw [right_val_post3, randomness_s_post2, h_rnd, right_val_post2]; omega
  let* ⟨ sk_randomness1, sk_randomness1_post1, sk_randomness1_post2 ⟩ ← copy_from_slice.step.spec
  let* ⟨ seed_a1, seed_a1_post1, seed_a1_post2 ⟩ ← Params.shake.spec_p (p := p)
  let* ⟨ i7, i7_post ⟩ ← Usize.mul_spec
  · have := n_le_1344 p; simp only [i4_post]; scalar_tac
  let* ⟨ i8, i8_post ⟩ ← Usize.mul_spec
  · have := n_le_1344 p; simp only [i7_post, i4_post, NBAR_val]; scalar_tac
  let* ⟨ public_key1, pkh1, sk_public1, sk_bytes1, h_pk1, h_pkh1, h_skp1, h_skb1, hd1, hd2, hd3, hd4 ⟩ ←
    keygen_derive.spec (h_std := h_std) (h_aes := h_aes)
  · rw [seed_a_post2, h_pk, BYTES_SEED_A_val]; simp only [pkLen]; omega
  · rw [sk_bytes_post2, sk_public_post2, sk_randomness_post2, h_sk, right_val_post2,
      right_val_post1, i6_post, i5_post, i4_post, NBAR_val]
    rcases p with ⟨sl, v, pr⟩
    cases sl <;> simp only [skLen, pkLen, stLen, ssLen, bytesLensec, bLen, nbar_eq_8, lensec] <;> omega
  · intro s0' s1' hs0 hs1
    have hcontract := seed_a_post5 s0' s1' (by rw [BYTES_SEED_A_val]; exact hs0)
      (by rw [h_pk, BYTES_SEED_A_val]; simp only [pkLen] at hs1 ⊢; omega)
    rw [h_pk] at hcontract
    exact hcontract
  have hi6 : (↑i6 : ℕ) = stLen p.sl := by
    rw [i6_post, i5_post, i4_post, NBAR_val]; simp only [stLen, nbar_eq_8]; ring
  have hpkh_len : pkh.length = ssLen p.sl := by
    rw [sk_bytes_post2, sk_public_post2, sk_randomness_post2, h_sk, right_val_post2,
      right_val_post1, hi6]
    rcases p with ⟨sl, v, pr⟩
    cases sl <;> simp only [skLen, pkLen, stLen, ssLen, bytesLensec, bLen, nbar_eq_8, lensec] <;> omega
  /- Reassembly back-fn contracts. -/
  have hb3 := sk_bytes_post5 sk_bytes1 pkh1 (h_skb1.trans hi6.symm)
    (by rw [h_pkh1, ← hpkh_len, sk_bytes_post2])
  have hb2 := sk_public_post5 sk_public1
    (split_at_mut_back3 (sk_bytes1, pkh1)) (h_skp1.trans right_val_post1.symm)
    (by rw [hb3.2, sk_public_post2])
  have hb1 := sk_randomness_post5 sk_randomness1
    (split_at_mut_back2 (sk_public1, split_at_mut_back3 (sk_bytes1, pkh1)))
    (sk_randomness1_post1.trans sk_randomness_post1) (by rw [hb2.2, sk_randomness_post2])
  refine ⟨h_pk1, hb1.2.trans h_sk, ?_⟩
  /- Slice-of-rnd bridges. -/
  have h_s_eq : sk_randomness1.toSpec (bytesLensec p.sl) (sk_randomness1_post1.trans
      (sk_randomness_post1.trans right_val_post2)) =
      Spec.slice (rnd.toSpec _ h_rnd) 0 (bytesLensec p.sl) (by omega) := by
    apply Slice.toSpec_eq_slice_take h_rnd
    rw [sk_randomness1_post2, randomness_s_post3, right_val_post2]
  have h_se_eq : seed_se.toSpec (bytesSeedSE p) (seed_se_post1.trans right_val_post3) =
      Spec.slice (rnd.toSpec _ h_rnd) (bytesLensec p.sl) (bytesSeedSE p) (by omega) := by
    apply Slice.toSpec_eq_slice_take_drop h_rnd
    rw [seed_se_post3, randomness_s_post4, right_val_post3, right_val_post2]
  have h_z_eq : randomness_a.toSpec (lenA / 8)
      (by rw [seed_se_post2, randomness_s_post2, h_rnd, right_val_post3, right_val_post2]; omega) =
      Spec.slice (rnd.toSpec _ h_rnd) (bytesLensec p.sl + bytesSeedSE p) (lenA / 8) (by omega) := by
    apply Slice.toSpec_eq_slice_drop h_rnd
    rw [seed_se_post4, randomness_s_post4, right_val_post3, right_val_post2, List.drop_drop]
  have hsa_len16 : seed_a1.length = 16 := seed_a1_post1.trans (seed_a_post1.trans BYTES_SEED_A_val)
  have hra_len : randomness_a.length = lenA / 8 := by
    rw [seed_se_post2, randomness_s_post2, h_rnd, right_val_post3, right_val_post2]; omega
  have h_seedA : seed_a1.toSpec 16 hsa_len16 =
      keygenSeedA p (slice (rnd.toSpec _ h_rnd) (bytesLensec p.sl + bytesSeedSE p) (lenA / 8) (by omega)) := by
    unfold keygenSeedA
    rw [← h_z_eq]
    have hrec := Slice.toSpec_recast seed_a1 seed_a1_post1 hsa_len16
      (seed_a_post1.trans BYTES_SEED_A_val) (by omega) seed_a1_post2
    rw [hrec]
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_cast]
    apply Spec.FrodoKEM.SHAKE_getElem_cast_eq
    · exact hra_len
    · rw [seed_a_post1, BYTES_SEED_A_val]
    · exact (Slice.toSpec_toArray_eq randomness_a _ _ hra_len rfl hra_len.symm).symm
    · rfl
    · simpa [seed_a_post1, BYTES_SEED_A_val] using hi
    · simpa [lenA] using hi
  have hconcat : (split_at_mut_back1 (sk_randomness1,
        split_at_mut_back2 (sk_public1, split_at_mut_back3 (sk_bytes1, pkh1)))).val =
      ↑sk_randomness1 ++ ↑sk_public1 ++ ↑sk_bytes1 ++ ↑pkh1 := by
    rw [hb1.1, hb2.1, hb3.1]; simp only [List.append_assoc]
  have h_skr_len : sk_randomness1.length = bytesLensec p.sl :=
    sk_randomness1_post1.trans (sk_randomness_post1.trans right_val_post2)
  have h_sum : skLen p = bytesLensec p.sl + pkLen p.sl + stLen p.sl + ssLen p.sl := by
    rcases p with ⟨sl, v, pr⟩
    cases sl <;> simp only [skLen, pkLen, stLen, ssLen, bytesLensec, bLen, nbar_eq_8, lensec]
  rw [KeyGen_characterization, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · show public_key1.toSpec (pkLen p.sl) _ = _
    rw [hd1, h_seedA, h_se_eq]
  · show (split_at_mut_back1 (sk_randomness1,
        split_at_mut_back2 (sk_public1, split_at_mut_back3 (sk_bytes1, pkh1)))).toSpec (skLen p) _ = _
    rw [Slice.toSpec_concat4 h_skr_len h_skp1 h_skb1 h_pkh1 hconcat _ h_sum,
      h_s_eq, hd2, hd3, hd4, h_seedA, h_se_eq]
    apply Vector.toArray_inj.mp
    simp

/-! ## Top-level `frodokem_keygen` -/

/-- **Spec for `frodokem_keygen`** — convenience wrapper.

Outer existential over the RandomTape (a `ssLen + seedSE + lenA/8`
byte stream) models the unobservable OS randomness.

The unobservable randomness is supplied by `random_bytes`, whose audited
step axiom returns an arbitrary byte tape of the requested length. -/
@[step]
theorem frodokem_keygen.spec
    (p : Spec.FrodoKEM.Params)
    (h_std : p.variant = .Standard)
    (h_aes : p.prg = .AES)
    (public_key secret_key : Slice U8) :
    frodokem.frodokem_keygen p.Inst public_key secret_key
      ⦃ err (public_key',secret_key') =>
          match err with
          | .Ok () =>
              ∃ (tape : RandomTape)
                (h_pk' : public_key'.length = pkLen p)
                (h_sk' : secret_key'.length = skLen p),
                let pk' := public_key'.toSpec _ h_pk'
                let sk' := secret_key'.toSpec _ h_sk'
                let (s,      tape₁) := tape.readBytes (bytesLensec p)
                let (seedSE, tape₂) := tape₁.readBytes (bytesSeedSE p)
                let (z,      _tape) := tape₂.readBytes (lenA / 8)
                (pk', sk') = Spec.FrodoKEM.KeyGen p s seedSE z
          | .Err (.WrongPublicKeyLen got expected) =>
              got.val = public_key.length ∧ expected.val = pkLen p ∧
              public_key.length ≠ pkLen p ∧
              public_key'.val = public_key.val ∧ secret_key'.val = secret_key.val
          | .Err (.WrongSecretKeyLen got expected) =>
              got.val = secret_key.length ∧ expected.val = skLen p ∧
              public_key.length = pkLen p ∧ secret_key.length ≠ skLen p ∧
              public_key'.val = public_key.val ∧ secret_key'.val = secret_key.val
          | _ => False ⦄ := by
  /- Informal proof.
     `unfold frodokem.frodokem_keygen`.  Two length gates, then the random
     branch (cf. `frodokem_decaps.spec`'s gate handling in `Decaps.lean`):

     A. `Inst_PK_LEN.spec_p` + `by_cases public_key.length = pkLen p`.
        In the mismatch branch the `if got != expected` gate fires, the
        `branch`/`match` takes the `Break` arm, and `from_residual` returns
        `WrongPublicKeyLen` with both buffers unchanged.  In the match branch
        the gate reduces to `Continue`.  (We handle the mismatch branch first
        via `swap` so the happy-path tail stays at top indentation.)
     B. `Inst_SK_LEN.spec_p` + `by_cases secret_key.length = skLen p`: same,
        yielding `WrongSecretKeyLen` on mismatch, else the inner `Continue`.
     C. `rnd_len = BYTES_LENSEC + BYTES_SEED_SE + BYTES_SEED_A`; `from_elem`
        zeroes `rnd`; `deref_mut`.
     D. `random.spec rnd` → `sc_error = NoError`, `rnd1.length = rnd_len`,
        and `∃ tape, ∀ i, rnd1.val[i] = tape i`.  The `ne NoError` test is
        `false`, so we take the success branch.
     E. `keygen_alg.spec p h_std h_aes public_key secret_key (deref rnd1)`
        with `h_rnd : (deref rnd1).length = bytesLensec + bytesSeedSE + lenA/8`
        (from C: `rnd_len = bytesLensec + bytesSeedSE + lenA/8`, since
        `BYTES_SEED_A = lenA/8 = 16`).  This yields
        `(pk', sk') = KeyGen p s' seedSE' z'` where
        `s' = slice (rnd1.toSpec) 0 bytesLensec`, etc.
     F. Bridge the `slice (rnd1.toSpec) …` chunks to `tape.readBytes …`:
        `rnd1.val[i] = tape i` (D) gives `rnd1.toSpec = tape`'s prefix, and
        `readBytes` peels successive `bytesLensec / bytesSeedSE / lenA/8`
        windows — matching the three `slice`s.  Provide the `tape` witness
        from D and the equalities from E,F.
     G. `wipe_slice` of the (spent) `rnd` buffer does not affect the outputs.
        Return `.Ok ()` with the existential witnesses.

     The `RandomGenFailure` branch is excluded because `random.spec` pins
     `sc_error = NoError`. -/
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
  unfold frodokem.frodokem_keygen
  step*
  by_cases h_pk : public_key.length = pkLen p
  swap
  · /- PK length mismatch → WrongPublicKeyLen, both buffers unchanged -/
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
  by_cases h_sk : secret_key.length = skLen p
  swap
  · /- SK length mismatch → WrongSecretKeyLen, both buffers unchanged -/
    have h_sk_ne : (secret_key.len != expected1) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq
      exact h_sk (by have := congrArg Std.UScalar.val heq
                     simpa [Std.Slice.len, expected1_post] using this)
    simp only [h_sk_ne, if_true]
    step as ⟨ cf, hcf ⟩; simp only [hcf]
    simp only [hfr]
    exact ⟨rfl, expected1_post, h_pk, h_sk, rfl, rfl⟩
  have h_sk_eq : secret_key.len = expected1 := by
    apply Std.UScalar.eq_of_val_eq
    simp [Std.Slice.len, h_sk, expected1_post]
  simp only [h_sk_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
  simp only [step_simps]
  let* ⟨ cf1, cf1_post ⟩ ←
    core.result.Result.Insts.CoreOpsTry.branch.step_spec
  spec_split
  · let* ⟨ i, i_post ⟩ ← Inst_BYTES_LENSEC.spec_p
    let* ⟨ i1, i1_post ⟩ ← Inst_BYTES_SEED_SE.spec_p
    let* ⟨ i2, i2_post ⟩ ← Usize.add_spec
    · rcases p with ⟨sl, var, prg⟩
      cases h_std
      cases sl <;> simp_all [bytesLensec, bytesSeedSE, lensec,
        lenSE] <;> scalar_tac
    let* ⟨ i3, i3_post ⟩ ← Usize.add_spec
    · rcases p with ⟨sl, var, prg⟩
      cases h_std
      cases sl <;> simp_all [bytesLensec, bytesSeedSE, lensec,
        lenSE, BYTES_SEED_A_val] <;> scalar_tac
    let* ⟨ tape, rnd, rnd_post1, rnd_post2 ⟩ ← random_bytes.spec
    let* ⟨ public_key1, secret_key1, public_key1_post1,
        public_key1_post2, public_key1_post3 ⟩ ← keygen_alg.spec
    · show rnd.deref.length =
        bytesLensec p.sl + bytesSeedSE p + lenA / 8
      rw [show rnd.deref.length = rnd.length from rfl, rnd_post1,
        i3_post, i2_post, i_post, i1_post, BYTES_SEED_A_val]
      simp [lenA]
    let* ⟨ _wiped, _wipe_len, _wipe_val ⟩ ← zeroize_vec_u8.spec
    have h_total_len : rnd.deref.length =
        bytesLensec p.sl + bytesSeedSE p + lenA / 8 := by
      rw [show rnd.deref.length = rnd.length from rfl, rnd_post1,
        i3_post, i2_post, i_post, i1_post, BYTES_SEED_A_val]
      simp [lenA]
    have h_byte_at : ∀ (j : Nat) (hj : j < rnd.deref.length),
        (rnd.deref.val[j]'hj).bv = tape j := by
      intro j hj
      exact rnd_post2 j hj
    have hc1 :
        slice (rnd.deref.toSpec _ h_total_len) 0 (bytesLensec p.sl)
            (by scalar_tac) =
          (RandomTape.readBytes tape (bytesLensec p.sl)).1 := by
      apply Vector.ext
      intro j hj
      simp only [slice, RandomTape.readBytes, Vector.getElem_ofFn,
        Slice.toSpec, sliceToSpecBytes, Nat.zero_add]
      exact h_byte_at j (by rw [h_total_len]; scalar_tac)
    have hc2 :
        slice (rnd.deref.toSpec _ h_total_len) (bytesLensec p.sl)
            (bytesSeedSE p) (by scalar_tac) =
          ((RandomTape.readBytes tape (bytesLensec p.sl)).2.readBytes
            (bytesSeedSE p)).1 := by
      apply Vector.ext
      intro j hj
      simp only [slice, RandomTape.readBytes, Vector.getElem_ofFn,
        Slice.toSpec, sliceToSpecBytes]
      exact h_byte_at (bytesLensec p.sl + j)
        (by rw [h_total_len]; scalar_tac)
    have hc3 :
        slice (rnd.deref.toSpec _ h_total_len)
            (bytesLensec p.sl + bytesSeedSE p) (lenA / 8)
            (by scalar_tac) =
          (((RandomTape.readBytes tape (bytesLensec p.sl)).2.readBytes
            (bytesSeedSE p)).2.readBytes (lenA / 8)).1 := by
      apply Vector.ext
      intro j hj
      simp only [slice, RandomTape.readBytes, Vector.getElem_ofFn,
        Slice.toSpec, sliceToSpecBytes, ← Nat.add_assoc]
      exact h_byte_at (bytesLensec p.sl + bytesSeedSE p + j)
        (by rw [h_total_len]; scalar_tac)
    refine ⟨tape, public_key1_post1, public_key1_post2, ?_⟩
    rw [public_key1_post3, ← hc1, ← hc2, ← hc3]
  · rename_i residual _
    agrind

end Properties.FrodoKEM
