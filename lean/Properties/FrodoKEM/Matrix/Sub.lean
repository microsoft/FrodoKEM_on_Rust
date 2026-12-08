/-
  Matrix/Sub.lean — `frodo_sub` (in-place matrix subtraction mod 2^LOGQ).

  Rust source: `src/frodokem/mod.rs::frodo_sub`.

  ## Algorithm

  `out[i] = (a[i] - out[i]) & QMASK` for `i ∈ [0, out.length)`.  Note
  the operand order: the loop replaces `out` with `a - out` (not `out
  - a`).  The spec-side subtraction wraps mod `q = 2^D sl`.

  ## Layered specs (Son's style — mirror of Matrix/Add.lean)

  * `frodo_sub_loop.spec_gen` (private): loop-invariant form,
    parameterised over the original `out0`.  `h_done` tracks the
    prefix already masked-subtracted, `h_rest` tracks the untouched
    suffix.
  * `frodo_sub_loop.spec` (`@[step]`): wraps `spec_gen` for entry
    iterator (`start = 0`); post in `Slice.mapIdx` form.
  * `frodo_sub.spec` (`@[step]`): same `Slice.mapIdx` post.
  * `frodo_sub_spec_ext` (`@[step]`): matrix-lifted via `toMatrixQ`
    for downstream callers.
-/
import Properties.FrodoKEM.Basic
import Properties.Iterators

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/-- Generalised loop spec for `frodo_sub_loop`.

Deferred mod-q: `frodo_sub` no longer masks (`& QMASK` dropped in Rust),
so the per-cell result is the raw wrapping `U16` difference; the LOGQ
reduction is re-established at the sink (`frodo_decode`, which masks its
own input). -/
private theorem frodo_sub_loop.spec_gen
    (out out0 a : Slice Std.U16)
    (h_a : out.length = a.length) (h_out0 : out.length = out0.length)
    (iter : core.ops.range.Range Std.Usize)
    (h_iter_lo : iter.start.val ≤ iter.«end».val)
    (h_iter_end : iter.«end».val = out.length)
    (h_done : ∀ j (hj : j < iter.start.val),
      out[j]'(by scalar_tac) =
        core.num.U16.wrapping_sub (a[j]'(by scalar_tac)) (out0[j]'(by scalar_tac)))
    (h_rest : ∀ j (hj : iter.start.val ≤ j ∧ j < out.length),
      out[j]'hj.2 = out0[j]'(by scalar_tac)) :
    frodokem.frodo_sub_loop iter out a
      ⦃ res =>
          ∃ h_len : res.length = out0.length,
          ∀ j (hj : j < res.length),
            (res[j] : Std.U16) =
              core.num.U16.wrapping_sub
                (a[j]'(by scalar_tac)) (out0[j]'(by scalar_tac)) ⦄ := by
  unfold frodokem.frodo_sub_loop
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ _i, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    step as ⟨ i1, h_i1 ⟩
    step as ⟨ i2, h_i2 ⟩
    step as ⟨ i3, h_i3 ⟩
    step as ⟨ s, h_s ⟩
    have h_s_len : s.length = out.length := by grind
    have h_done' : ∀ j (hj : j < iter.start.val + 1),
        s[j]'(by grind) =
          core.num.U16.wrapping_sub
            (a[j]'(by scalar_tac)) (out0[j]'(by scalar_tac)) := by
      intro j hj
      by_cases hji : j = iter.start.val
      · -- new cell
        have h_or := h_rest iter.start.val ⟨le_refl _, by scalar_tac⟩
        subst hji
        grind
      · have hj' : j < iter.start.val := by scalar_tac
        have := h_done j hj'
        grind
    have h_rest' : ∀ j (hj : iter.start.val + 1 ≤ j ∧ j < out.length),
        s[j]'(by grind) = out0[j]'(by scalar_tac) := by
      intro j hj
      have := h_rest j ⟨by scalar_tac, hj.2⟩
      grind
    exact frodo_sub_loop.spec_gen s out0 a
      (by rw [h_s_len]; exact h_a) (by rw [h_s_len]; exact h_out0)
      iter1 (by rw [hstart', hend']; scalar_tac)
      (by rw [hend', h_s_len]; exact h_iter_end)
      (fun j hj => h_done' j (by rw [hstart'] at hj; exact hj))
      (fun j hj => h_rest' j ⟨by rw [hstart'] at hj; exact hj.1,
                              by rw [h_s_len] at hj; exact hj.2⟩)
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨h_out0, fun j hj => h_done j (by scalar_tac)⟩
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Spec for `frodo_sub_loop`** — `Slice.mapIdx` form. -/
@[step]
theorem frodo_sub_loop.spec
    (out a : Slice Std.U16) (h_a : out.length = a.length) :
    frodokem.frodo_sub_loop
        { start := 0#usize, «end» := out.len } out a
      ⦃ res =>
          res = Slice.mapIdx out (fun j x _ =>
            core.num.U16.wrapping_sub (a[j]'(by scalar_tac)) x) ⦄ := by
  apply WP.spec_mono
  · exact frodo_sub_loop.spec_gen out out a h_a rfl
      { start := 0#usize, «end» := out.len } (by simp) rfl
      (fun j hj => by simp at hj) (fun j _ => rfl)
  · intro res ⟨h_len, h_all⟩
    apply Slice.ext_getElem (by simp_all)
    intro i h1 h2
    have hi_out : i < out.length := by simp_all
    have hi_a : i < a.length := by simp_all
    have h_mi : (Slice.mapIdx out (fun j x _ =>
                    core.num.U16.wrapping_sub (a[j]'(by scalar_tac)) x))[i]'h2 =
                core.num.U16.wrapping_sub (a[i]'hi_a) (out[i]'hi_out) := by
      show (out.val.mapFinIdx _)[i]'(by simp; exact hi_out) = _
      rw [List.getElem_mapFinIdx]; rfl
    rw [h_mi]
    exact h_all i (by simp_all)

/-- **Spec for `frodo_sub`** — same `Slice.mapIdx` form. -/
@[step]
theorem frodo_sub.spec
    (p : Spec.FrodoKEM.Params)
    (out a : Slice Std.U16) (h_a : out.length = a.length) :
    frodokem.frodo_sub p.Inst out a
      ⦃ res =>
          res = Slice.mapIdx out (fun j x _ =>
            core.num.U16.wrapping_sub (a[j]'(by scalar_tac)) x) ⦄ := by
  unfold frodokem.frodo_sub
  have h_eq : Slice.len out = Slice.len a := by
    unfold Slice.len; congr 1
  step  -- massert
  step*

/-- **Matrix-lifted spec for `frodo_sub`** — full functional correctness
on the `MatrixQ` lift.

Deferred mod-q: the raw wrapping difference is no longer masked, but the
`toMatrixQ` projection (`u16ToZq`) absorbs the missing reduction via
`u16ToZq_wrapping_sub`, so the FC equality is unchanged. -/
@[step]
theorem frodo_sub_spec_ext
    (p : Spec.FrodoKEM.Params)
    (out a : Slice Std.U16) (r c : ℕ)
    (h_a_len : a.length = r * c) (h_out_len : out.length = r * c) :
    frodokem.frodo_sub p.Inst out a
      ⦃ res =>
          ∃ (h_len : res.length = r * c),
            toMatrixQ p.sl (sliceToMatrixU16 res h_len) =
              toMatrixQ p.sl (sliceToMatrixU16 a h_a_len) -
              toMatrixQ p.sl (sliceToMatrixU16 out h_out_len) ⦄ := by
  have h_a : out.length = a.length := by rw [h_a_len, h_out_len]
  step as ⟨res, h_res⟩
  have h_res_len : res.length = r * c := by
    rw [h_res, Slice.length_mapIdx, h_out_len]
  refine ⟨h_res_len, ?_⟩
  apply toMatrixQ_sub_of_visit (r := r) (c := c)
  intro k hk
  have h_k_out : k < out.length := by rw [h_out_len]; exact hk
  have h_k_a : k < a.length := by rw [h_a_len]; exact hk
  have h_k_res : k < res.length := by rw [h_res_len]; exact hk
  -- Per-cell equation: `res.val[k] = wrapping_sub a.val[k] out.val[k]`.
  have h_res_k : res.val[k]'h_k_res =
                   core.num.U16.wrapping_sub (a.val[k]'h_k_a) (out.val[k]'h_k_out) := by
    have h_eq : res[k]'h_k_res =
                  (Slice.mapIdx out (fun j x _ =>
                      core.num.U16.wrapping_sub (a[j]'(by scalar_tac)) x))[k]'
                    (by simp [Slice.length, h_out_len]; exact hk) := by
      congr 1
    show res[k]'h_k_res = _
    rw [h_eq]
    show (out.val.mapFinIdx _)[k]'(by simp; exact h_k_out) = _
    rw [List.getElem_mapFinIdx]; rfl
  rw [getElem!_pos res.val k (by simpa [Slice.length] using h_k_res),
      getElem!_pos a.val k (by simpa [Slice.length] using h_k_a),
      getElem!_pos out.val k (by simpa [Slice.length] using h_k_out),
      h_res_k]
  exact u16ToZq_wrapping_sub p.sl _ _

end Properties.FrodoKEM
