/-
  Matrix/MulAddAsPlusE.lean — `frodo_mul_add_as_plus_e` (B = A·S + E,
  with A generated row-by-row via AES128).

  Rust source: `src/frodokem/mod.rs::frodo_mul_add_as_plus_e` (L222).
  Spec: combines `Gen p seedA` (AES variant) + `MatrixQ.mul` + `+`
  in the `KeyGen` flow (Spec.lean L519; the public-key matrix is
  computed as `A · S + E`).

  **File split.**  The 7 inner cascade `@[step]` specs (the depth-4
  through depth-1 loop specs) live in the sibling file
  `Matrix/MulAddAsPlusE/Inner.lean` so that this file — bridges +
  wrapper — can iterate without re-elaborating the cascade.

  **Memory-layout note.**  The buffer `s : Slice U16` of length
  `NBAR * N` is indexed in the Rust loop as `s[k*N + j]` with
  `k ∈ [0, NBAR)` outer and `j ∈ [0, N)` inner — so the in-memory
  layout is `NBAR × N` row-major, i.e. the *transpose* of `S`.
  KeyGen samples into this layout via `SampleMatrix` with
  `n1 = NBAR, n2 = N` (`Spec.lean:399-406`) and then defines
  `S := STᵀ` (`Spec.lean:527-530`).  Consequently the equation
  `B = A · S + E` becomes, against the in-memory `s = ST = Sᵀ`:
  `B = A · sᵀ + E`.  This is reflected in the FC postcondition
  below as `(toMatrixQ sl … s)ᵀ`.

  ## Algorithm

  Tile-by-row generation: for each row-tile `i in (0..N).step_by(ROWS)`
  with `ROWS = 4`, generate `ROWS` rows of `A` via AES, then multiply
  each row by the secret matrix `S` and accumulate into the
  corresponding rows of `out`.

  * Outer loop: tile of `ROWS = 4` rows of `A`.
  * Per-tile, two nested phases (parallels `frodo_mul_add_sa_plus_e`):
    1. **Row-tile generation** of `A[i..i+ROWS][*]` via AES — emit
       `ROWS` rows per tile.
    2. **Tile-by-NBAR-by-row triple-loop multiply-accumulate** into
       `out[(i+r)*NBAR + k] = out_init[(i+r)*NBAR + k] + Σ_j A[i+r][j]
       * s[k*N + j]` (wrapping `U16`); equivalently `out += A · sᵀ`.

  ## FC (parent)

  `toMatrixQ sl out_final = (GenAES sl seedA) * (toMatrixQ sl s)ᵀ +
   toMatrixQ sl out_initial`,
   where `s : Slice U16` of length `NBAR * N` reshapes to
   `MatrixU16 NBAR N` (= `Sᵀ` in memory) and the result `: N × NBAR`.
-/
import Properties.FrodoKEM.Matrix.MulAddAsPlusE.Inner

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

/-- Bridge: `dotZqAesPartial` (the running partial dot product produced by
the cascade FC) equals the `(R, k)`-entry of `GenAES sl seedA *
(toMatrixQ sl s)ᵀ`. -/
private theorem dotZqAesPartial_eq_genAES_mul_sT
    (sl : SecurityLevel) (seedA : Spec.AES.Key Spec.AES.Params.aes128)
    (s : Slice Std.U16) (h_s_len : s.length = nbar * n sl)
    (R k : ℕ) (hR : R < n sl) (hk : k < nbar)
    (h_mod : n sl % 8 = 0) :
    dotZqAesPartial sl seedA s.val (n sl) k R (n sl) =
      ((GenAES sl seedA * (toMatrixQ sl
          (sliceToMatrixU16 s h_s_len))ᵀ)[R]'hR)[k]'hk := by
  rw [MatrixQ_mul_getElem]
  unfold dotZqAesPartial
  symm
  apply Finset.sum_bij (fun (x : Fin (n sl)) _ => x.val)
  · intros x _; simp [x.isLt]
  · intros x₁ _ x₂ _ h; exact Fin.ext h
  · intros j hj
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
  intros x _
  have h_x : x.val < n sl := x.isLt
  rw [MatrixQ_transpose_getElem, toMatrixQ_getElem, sliceToMatrixU16_getElem,
      Fin.getElem_fin, ← aesRowU16_genAES sl seedA R x.val hR h_x h_mod,
      ← getElem!_pos s.val (k * n sl + x.val)]

/-- **Bridge: matrix-level `A·sᵀ + out` from per-cell `dotZqAesPartial`.**

Mirrors `toMatrixQ_add_of_visit` (per-cell-add bridge), but bakes in the
`dotZqAesPartial → (GenAES * sᵀ)` rewrite at the per-cell level.  Used by
`frodo_mul_add_as_plus_e.spec` (and reusable for `frodo_mul_add_sa_plus_e`)
to discharge the leaf FC equality from the inner-loop per-cell post. -/
private theorem toMatrixQ_genAES_mul_add_of_visit
    (sl : SecurityLevel) (seedA : 𝔹 16)
    (out s out' : Slice U16)
    (h_s : s.length = nbar * n sl) (h_out : out.length = n sl * nbar)
    (h_out' : out'.length = n sl * nbar)
    (h_n_mod : n sl % 8 = 0)
    (h_visit : ∀ (R k : ℕ),
        R < n sl → k < nbar →
        ∃ (h_lt : R * nbar + k < out.length) (h_lt' : R * nbar + k < out'.length),
          u16ToZq sl (out'.val[R * nbar + k]'h_lt') =
            u16ToZq sl (out.val[R * nbar + k]'h_lt) +
              dotZqAesPartial sl seedA s.val (n sl) k R (n sl)) :
    toMatrixQ sl (sliceToMatrixU16 out' h_out') =
      GenAES sl seedA * (toMatrixQ sl (sliceToMatrixU16 s h_s))ᵀ +
      toMatrixQ sl (sliceToMatrixU16 out h_out) := by
  apply Vector.ext; intro R hR
  apply Vector.ext; intro k hk
  rw [toMatrixQ_getElem, MatrixQ_add_getElem, toMatrixQ_getElem,
      sliceToMatrixU16_getElem, sliceToMatrixU16_getElem,
      ← dotZqAesPartial_eq_genAES_mul_sT sl seedA s h_s R k hR hk h_n_mod]
  obtain ⟨h_lt, h_lt', hv⟩ := h_visit R k hR hk
  rw [← getElem!_pos out.val (R * nbar + k) h_lt,
      ← getElem!_pos out'.val (R * nbar + k) h_lt'] at hv
  rw [← getElem!_pos out'.val (R * nbar + k),
      ← getElem!_pos out.val (R * nbar + k), hv]
  ring

/-- **Bridge: `aes.keyToSpecKey aes128` on the slice-as-array form equals
`seed_a.toSpec 16`.**  Both fold the 16 raw bytes of `seed_a` into a
`Vector (BitVec 8) 16`; only the wrapping (slice-as-array vs slice + length
proof) differs.  Used by `frodo_mul_add_as_plus_e.spec` to align the
inner-loop's `keyToSpecKey`-shaped seedA with the wrapper's `toSpec`-shaped
goal. The proof uses extensionality because `Vector.ofFn` does not reduce
under `apply Vector.ext`, and the U8 → BitVec 8 coercion is not
definitionally equal. -/
private theorem keyToSpecKey_aes128_eq_toSpec (seed_a : Slice U8)
    (h_seed_len : seed_a.length = 16)
    (h_arr : seed_a.val.length = (16#usize : Usize).val) :
    aes.arrayToAesKey ⟨seed_a.val, h_arr⟩ =
      seed_a.toSpec 16 h_seed_len := by
  unfold aes.arrayToAesKey Slice.toSpec sliceToSpecBytes
  apply Vector.ext
  intro i hi
  simp [AES.Params.Nk]

@[step]
theorem frodo_mul_add_as_plus_e.spec
    (p : Spec.FrodoKEM.Params)
    (_h_std : p.variant = .Standard) (_h_aes : p.prg = .AES)
    (out s : Slice Std.U16) (seed_a : Slice Std.U8)
    (h_out_len : out.length = n p.sl * nbar)
    (h_s_len : s.length = nbar * n p.sl)
    (h_seed_len : seed_a.length = 16) :
    frodokem.frodo_mul_add_as_plus_e p.Inst out s seed_a
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = n p.sl * nbar),
            toMatrixQ p.sl (sliceToMatrixU16 out' h_out_len') =
              (GenAES p.sl ((seed_a.toSpec _ h_seed_len).cast (by simp))) *
                (toMatrixQ p.sl (sliceToMatrixU16 s (h := h_s_len)))ᵀ +
              toMatrixQ p.sl (sliceToMatrixU16 out (h := h_out_len)) ⦄ := by
  unfold frodokem.frodo_mul_add_as_plus_e
  have h_n_mod : n p.sl % 8 = 0 := by cases p.sl <;> decide
  have h_n_mod_4 : n p.sl % 4 = 0 := by cases p.sl <;> decide
  have h_n_le : n p.sl ≤ 1344 := by cases p.sl <;> decide
  step*
  · exact p.sl
  · have h_rv : right_val.val = i.val * 8 := by
      simp [right_val_post]
      rw [Nat.mod_eq_of_lt]
      cases System.Platform.numBits_eq <;>
        simp_all <;> scalar_tac
    apply UScalar.eq_of_val_eq
    simp [Slice.len, h_rv, h_out_len, i_post]
  · have h_out'_len : out'.length = n p.sl * nbar := by
      rw [out'_post1]
      exact h_out_len
    refine ⟨h_out'_len, ?_⟩
    have h_nbar : frodokem.NBAR.val = nbar := NBAR_val
    have h_visit :
        ∀ R k : Nat, R < n p.sl → k < nbar →
        ∃ (h_lt : R * nbar + k < out.length)
          (h_lt' : R * nbar + k < out'.length),
          u16ToZq p.sl (out'.val[R * nbar + k]'h_lt') =
            u16ToZq p.sl (out.val[R * nbar + k]'h_lt) +
              dotZqAesPartial p.sl (sliceToAesKey seed_a h_seed_len)
                s.val (n p.sl) k R (n p.sl) := by
      intro R k hR hk
      have hR_lo : iter.iter.start.val ≤ R := by simp [iter_post1]
      have hR_hi : R < iter.iter.«end».val := by
        simp [iter_post1, i_post]
        exact hR
      have hk' : k < frodokem.NBAR.val := by
        rw [h_nbar]
        exact hk
      have h_i_eq : i.val = n p.sl := i_post
      have ⟨h_lt, h_lt', h_eq⟩ := out'_post2 R k hR_lo hR_hi hk'
      rw [h_nbar] at h_lt h_lt'
      rw [h_i_eq] at h_eq
      refine ⟨h_lt, h_lt', ?_⟩
      convert h_eq using 4 <;> rw [h_nbar]
    have h_key_bridge :
        sliceToAesKey seed_a h_seed_len =
          Vector.cast (by simp [AES.Params.Nk])
            (seed_a.toSpec 16 h_seed_len) := by
      unfold sliceToAesKey
      rfl
    rw [toMatrixQ_genAES_mul_add_of_visit p.sl _ out s out'
          h_s_len h_out_len h_out'_len h_n_mod h_visit, h_key_bridge]
    rfl

end Properties.FrodoKEM