/-
  Sampling/FrodoSampleN.lean — vectorised sampling from a slice of
  16-bit words.

  Rust source: `src/frodokem/mod.rs::frodo_sample_n` (L211).
  Spec: `Spec.FrodoKEM.SampleMatrix` (Spec.lean L399) viewed as
  a flat 1D sampler.

  ## Algorithm

  ```
  for i in 0..buf.len() {
      buf[i] = sample_z::<P>(buf[i]);
  }
  ```

  Simple per-cell map.

  ## FC

  After the loop:
  * `buf.length` is preserved;
  * for every `k < buf.length`,
    `(buf'[k]).toZq sl = Spec.Sample sl (u16ToLE2 (buf[k]))`.

  Bridging to `SampleMatrix`: callers pass `buf` containing the
  result of a `SHAKE` expansion (a `2n`-byte stream interpreted as
  `n` little-endian `u16`s).  The bridge

  `frodo_sample_n_eq_SampleMatrix` (TBD in
  `Sampling/Bridges.lean` or inlined at the consumer):
  for any `r : 𝔹 (2 * n1 * n2)` such that `buf` is the little-
  endian `u16` view of `r`, the post-loop `buf` (viewed as a
  `MatrixQ n1 n2 (q sl)`) equals `SampleMatrix sl r`.

  This bridge is consumed by `shake_and_sample.spec` to chain
  SHAKE expansion with sampling.

  ## Decompose plan

  Single loop, body = 1 monadic call to `sample_z`.  No fold helper.
-/
import Properties.FrodoKEM.Basic
import Properties.FrodoKEM.Sampling.SampleZ
import Properties.Iterators

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/- **Spec for `frodo_sample_n_loop`** — pointwise structural
invariant. -/
/-- **Generalized loop spec.**

`buf0` is the immutable input; `buf` is the running accumulator.
`h_done` carries the per-cell FC for indices `< iter.start`; `h_rest`
says cells `≥ iter.start` are still those of `buf0`.  Post: full FC
over all `j < buf0.length`, plus the per-cell canonical-range invariant
(`buf[j].val = sampleRuntime sl buf0[j].val`). -/
private theorem frodo_sample_n_loop.spec_gen
    {Self : Type} (Inst : frodokem.Params Self) (sl : SecurityLevel)
    (buf buf0 : Slice Std.U16)
    (p : Spec.FrodoKEM.Params) (h_p_sl : p.sl = sl)
    (h_inst : ParamsRefines Inst p)
    (h_len0 : buf.length = buf0.length)
    (iter : core.ops.range.Range Std.Usize)
    (h_lo : iter.start.val ≤ iter.«end».val)
    (h_end : iter.«end».val = buf.length)
    (h_done : ∀ j (hj : j < iter.start.val),
        u16ToZq sl (buf[j]'(by scalar_tac)) =
          Spec.FrodoKEM.Sample sl (u16ToLE2 (buf0[j]'(by scalar_tac))))
    (h_done_val : ∀ j (hj : j < iter.start.val),
        (buf[j]'(by scalar_tac)).val =
          sampleRuntime sl (buf0[j]'(by scalar_tac)).val)
    (h_rest : ∀ j (hj : iter.start.val ≤ j ∧ j < buf.length),
        buf[j]'hj.2 = buf0[j]'(by scalar_tac)) :
    frodokem.frodo_sample_n_loop Inst iter buf
      ⦃ res =>
          ∃ (h_len' : res.length = buf0.length),
          (∀ j (hj : j < res.length),
            u16ToZq sl (res[j]) =
              Spec.FrodoKEM.Sample sl (u16ToLE2 (buf0[j]'(by scalar_tac)))) ∧
          (∀ j (hj : j < res.length),
            (res[j]).val = sampleRuntime sl (buf0[j]'(by scalar_tac)).val) ⦄ := by
  rw [frodokem.frodo_sample_n_loop.eq_def]
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _o, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2_zq, hi2_val ⟩
    step as ⟨ s, hs_eq ⟩
    have h_s_len : s.length = buf.length := by
      rw [hs_eq]; exact Std.Slice.set_length _ _ _
    rw [show (buf.val)[iter.start.val] = buf[iter.start.val]'(by scalar_tac) from rfl] at hi1
    have h_buf_at_start := h_rest iter.start.val ⟨le_refl _, by scalar_tac⟩
    have h_i1_val : i1 = buf0[iter.start.val]'(by scalar_tac) := hi1.trans h_buf_at_start
    have h_i2_eq : u16ToZq sl i2 =
        Spec.FrodoKEM.Sample sl (u16ToLE2 (buf0[iter.start.val]'(by scalar_tac))) := by
      rw [hi2_zq, h_i1_val]
    have h_i2_val : i2.val = sampleRuntime sl (buf0[iter.start.val]'(by scalar_tac)).val := by
      rw [hi2_val, h_i1_val]
    -- Per-cell post-write equality (length-irrelevant via Eq.mpr at use site).
    have h_set_at_start : ∀ (h : iter.start.val < (buf.set iter.start i2).length),
        (buf.set iter.start i2)[iter.start.val]'h = i2 :=
      fun h => Std.Slice.getElem_Nat_set_eq buf iter.start iter.start.val i2 h rfl
    have h_set_off : ∀ j (hne : iter.start.val ≠ j) (h : j < (buf.set iter.start i2).length),
        (buf.set iter.start i2)[j]'h = buf[j]'(by have := h; simp at this; exact this) :=
      fun j hne h => Std.Slice.getElem_Nat_set_ne buf iter.start j i2 h hne
    have h_done' : ∀ j (hj : j < iter.start.val + 1),
        u16ToZq sl (s[j]'(by grind)) =
          Spec.FrodoKEM.Sample sl (u16ToLE2 (buf0[j]'(by grind))) := by
      intro j hj
      by_cases hji : j = iter.start.val
      · subst hji
        simp only [hs_eq, h_set_at_start]
        exact h_i2_eq
      · have hj' : j < iter.start.val := by scalar_tac
        have hne : iter.start.val ≠ j := fun h => hji h.symm
        simp only [hs_eq, h_set_off j hne]
        exact h_done j hj'
    have h_done_val' : ∀ j (hj : j < iter.start.val + 1),
        (s[j]'(by grind)).val =
          sampleRuntime sl (buf0[j]'(by grind)).val := by
      intro j hj
      by_cases hji : j = iter.start.val
      · subst hji
        simp only [hs_eq, h_set_at_start]
        exact h_i2_val
      · have hj' : j < iter.start.val := by scalar_tac
        have hne : iter.start.val ≠ j := fun h => hji h.symm
        simp only [hs_eq, h_set_off j hne]
        exact h_done_val j hj'
    have h_rest' : ∀ j (hj : iter.start.val + 1 ≤ j ∧ j < s.length),
        s[j]'hj.2 = buf0[j]'(by grind) := by
      intro j hj
      have hjs : j < buf.length := by grind
      have hji : iter.start.val ≠ j := by scalar_tac
      simp only [hs_eq, h_set_off j hji]
      exact h_rest j ⟨by scalar_tac, hjs⟩
    have h_end_iter1 : iter1.«end».val = iter.«end».val := by rw [hend']
    apply Std.WP.spec_mono
      (frodo_sample_n_loop.spec_gen Inst sl s buf0 p h_p_sl h_inst
        (by rw [h_s_len]; exact h_len0)
        iter1 (by scalar_tac) (by rw [h_end_iter1, h_s_len]; exact h_end)
        (fun j hj => h_done' j (by scalar_tac))
        (fun j hj => h_done_val' j (by scalar_tac))
        (fun j hj => h_rest' j ⟨by scalar_tac, hj.2⟩))
    intro res ⟨h_len', h_all, h_val⟩
    exact ⟨h_len', h_all, h_val⟩
  · push Not at hlt
    let* ⟨ _o, _iter1, hnone, _h_eq ⟩ ← IteratorRange_next_none
    rw [hnone]; simp only []
    refine ⟨by rw [← h_len0], fun j hj => ?_, fun j hj => ?_⟩
    · have hj' : j < iter.start.val := by scalar_tac
      exact h_done j hj'
    · have hj' : j < iter.start.val := by scalar_tac
      exact h_done_val j hj'
  termination_by iter.«end».val - iter.start.val
  decreasing_by agrind
/-- **Spec for `frodo_sample_n`** — full FC.

Preconditions: none beyond `buf : Slice U16`.

Postcondition: `buf'.length = buf.length` and for each `k < buf.length`,
`(buf'[k]).toZq sl = Spec.Sample sl (u16ToLE2 (buf[k]))`.

Informal proof:
1. `unfold frodo_sample_n`.
2. Apply `frodo_sample_n_loop.spec_gen`.
3. Loop invariant: `buf'[k] = sample_z buf[k]` for `k < i`, frame at
   `≥ i`.  Per-iteration: `step` into `sample_z.spec`, write back to
   `buf` at index `i`.
4. At exit, the invariant covers all of `buf`. -/
theorem frodo_sample_n.spec
    {Self : Type} (Inst : frodokem.Params Self) (sl : SecurityLevel)
    (buf : Slice Std.U16)
    (p : Spec.FrodoKEM.Params) (h_p_sl : p.sl = sl)
    (h_inst : ParamsRefines Inst p) :
    frodokem.frodo_sample_n Inst buf
      ⦃ buf' =>
          ∃ (h_len_buf : buf'.length = buf.length),
          (∀ k : ℕ, (h : k < buf'.length) →
            u16ToZq sl (buf'.val[k]) =
            Spec.FrodoKEM.Sample sl
              (u16ToLE2 (buf.val[k]'(by scalar_tac)))) ∧
          (∀ k : ℕ, (h : k < buf'.length) →
            (buf'.val[k]).val =
              sampleRuntime sl (buf.val[k]'(by scalar_tac)).val) ⦄ := by
  unfold frodokem.frodo_sample_n
  simp only []
  apply Std.WP.spec_mono
    (frodo_sample_n_loop.spec_gen Inst sl buf buf p h_p_sl h_inst rfl
      { start := 0#usize, «end» := Slice.len buf } (by scalar_tac)
      (by simp [Slice.len])
      (fun j hj => by scalar_tac)
      (fun j hj => by scalar_tac)
      (fun j _ => rfl))
  intro res ⟨h_len', h_all, h_val⟩
  exact ⟨h_len', h_all, h_val⟩

/-- Wrapper for `frodo_sample_n.spec` that dispatches on `p.sl` to
construct the required `ParamsRefines`. -/
@[step]
theorem frodo_sample_n.spec_p
    (p : Spec.FrodoKEM.Params)
    (buf : Slice Std.U16) :
    frodokem.frodo_sample_n p.Inst buf
      ⦃ buf' =>
          ∃ (h_len_buf : buf'.length = buf.length),
          (∀ k : ℕ, (h : k < buf'.length) →
            u16ToZq p.sl (buf'.val[k]) =
            Spec.FrodoKEM.Sample p.sl
              (u16ToLE2 (buf.val[k]'(by scalar_tac)))) ∧
          (∀ k : ℕ, (h : k < buf'.length) →
            (buf'.val[k]).val =
              sampleRuntime p.sl (buf.val[k]'(by scalar_tac)).val) ⦄ := by
  rcases p with ⟨sl, _, _⟩
  match sl with
  | .SL640 =>
      exact frodo_sample_n.spec _ .SL640 buf
        (FrodoImpl.toSpec .Frodo640) rfl .r640
  | .SL976 =>
      exact frodo_sample_n.spec _ .SL976 buf
        (FrodoImpl.toSpec .Frodo976) rfl .r976
  | .SL1344 =>
      exact frodo_sample_n.spec _ .SL1344 buf
        (FrodoImpl.toSpec .Frodo1344) rfl .r1344

end Properties.FrodoKEM
