/-
  Shake/AndSample.lean — `shake_and_sample` (prefix-tagged SHAKE +
  little-endian u16 parse + per-coefficient sampling).

  Rust source: `src/frodokem/mod.rs::shake_and_sample` (L639).
  Spec: combines `SHAKE p (#[prefix] ‖ seed) (16 * t.len())` with
  `SampleMatrix` (per Spec.FrodoKEM L526–528 — the keygen and
  encryption flows sample `S`, `E`, `E'`, `E''` by chaining
  `SHAKE` with `SampleMatrix`).

  ## Algorithm

  1. `input = [prefix] ‖ seed` (length `1 + bytesSeedSE`).
  2. `t_bytes = SHAKE(input, 2 * t.len())` (a fresh `Vec<u8>` of
     length `2 * t.length`).
  3. `bytes_to_u16_le_into(t, &t_bytes)`: parse pairs of bytes as
     little-endian u16 into `t`.
  4. `frodo_sample_n::<P>(t)`: per-coefficient inverse-CDF sample.
  5. Wipe both `input` and `t_bytes`.

  ## FC

  Postcondition: viewed as a flat u16 array, the result `t'` mod q
  matches `SampleMatrix sl (SHAKE sl input bits)` flattened, for the
  appropriate matrix shape.

  More concretely (at the slice level): for every `k < t.length`,
  `(t'[k]).toZq sl = Spec.Sample sl (slice (SHAKE ...) (2*k) 2)`.

  ## Bridges

  * `bytes_to_u16_le_into.spec` (Basic/CtHelpers.lean): the
    little-endian u16 view.
  * `frodo_sample_n.spec` (Sampling/FrodoSampleN.lean): per-cell
    `Sample`.
  * Composition: `Sample sl (LE16(t_bytes[2k..2k+2])) = Sample sl
    (slice (SHAKE input bits) (2k) 2)` (by the LE roundtrip — once
    `t[k]` is the u16-LE decode of `t_bytes[2k..2k+2]`, feeding it
    back through `u16ToLE2` recovers the same byte pair).
-/
import Properties.FrodoKEM.Basic
import Properties.FrodoKEM.Basic.CtHelpers
import Properties.FrodoKEM.Sampling.FrodoSampleN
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

/-! ## Bridge helpers for the AndSample closure

The shake input is `[pfx] ++ seed` (a single-byte prefix concatenated
with the seed slice). The output is consumed via
`bytes_to_u16_le_into` + `frodo_sample_n`, so the final FC equation
needs `Sample` applied to a 2-byte slice of the SHAKE output. -/

private theorem replicate_set0_setSlice_cons {α : Type} (a : α) (b : List α) (d : α) :
    ((List.replicate (1 + b.length) d).set 0 a).setSlice! 1 b = a :: b := by
  rw [show (1 + b.length) = b.length + 1 from by ring,
      List.replicate_succ, List.set, List.setSlice!]
  simp

private theorem sliceToSpecBytes_toList'' (s : Slice Std.U8) (n : ℕ) (h : s.length = n) :
    (sliceToSpecBytes s n h).toArray.toList = s.val.map (·.bv) := by
  have hs : s.val.length = n := by simp [Slice.length] at h; exact h
  subst hs
  simp [sliceToSpecBytes, Vector.toArray_ofFn, Array.toList_ofFn,
        List.ofFn_getElem_eq_map s.val (·.bv)]

/-- Bridge: if `s.val = a :: tail.val`, then `s.toSpec = #v[a.bv] ‖ tail.toSpec`
(at the toArray level). -/
private theorem sliceToSpecBytes_cons_toArray
    (s tail : Slice Std.U8) (a : Std.U8) {n_t : ℕ}
    (h_t : tail.length = n_t)
    (h_concat : s.val = a :: tail.val)
    {n : ℕ} (h_n : s.length = n) :
    (s.toSpec n h_n).toArray =
      ((#v[a.bv] : 𝔹 1) ‖ tail.toSpec n_t h_t).toArray := by
  apply Array.toList_inj.mp
  show (sliceToSpecBytes s n h_n).toArray.toList = _
  rw [sliceToSpecBytes_toList'',
      show ((#v[a.bv] : 𝔹 1) ‖ tail.toSpec n_t h_t).toArray =
           (#v[a.bv] : 𝔹 1).toArray ++ (tail.toSpec n_t h_t).toArray from rfl,
      Array.toList_append, sliceToSpecBytes_toList'',
      h_concat, List.map_cons]
  simp

/-- SHAKE equality when input arrays agree and bit-counts agree. -/
private theorem SHAKE_cast_eq''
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

/-- **Master bridge** for the AndSample closure.

Given a Slice `s` that refines a SHAKE output (via `toSpec = Vector.cast (SHAKE ...)`)
whose runtime input slice agrees byte-for-byte with the spec input `#v[a] ‖ inp`,
the SHAKE output indexed at position `j` (under the cast over the goal-side input)
equals `s.val[j].bv`. -/
private theorem shake_slice_index_eq
    (sl : SecurityLevel)
    {m : ℕ}
    (s : Slice Std.U8) (h_s_len : s.length = 2 * m)
    (runtime_input : Slice Std.U8)
    (h_runtime_to_spec :
      s.toSpec _ h_s_len =
        Vector.cast (by omega : (8 * (2 * m)) / 8 = 2 * m)
          (SHAKE sl (runtime_input.toSpec _ rfl) (8 * (2 * m))))
    (a : Std.U8) {n : ℕ} (inp : Slice Std.U8) (h_inp_len : inp.length = n)
    (h_input_bridge :
      (runtime_input.toSpec _ rfl).toArray =
        ((#v[a.bv] : 𝔹 1) ‖ inp.toSpec n h_inp_len).toArray)
    (j : ℕ) (hj : j < 2 * m) :
    ((SHAKE sl ((#v[a.bv] : 𝔹 1) ‖ inp.toSpec n h_inp_len) (2 * m * 8)).cast
      (by simp : (2 * m * 8) / 8 = 2 * m))[j] =
    (s.val[j]'(by simp [Slice.length] at h_s_len; rw [h_s_len]; exact hj)).bv := by
  -- The two SHAKE outputs (runtime input vs goal-side input) are equal as cast Vectors.
  have h_shake_eq :
      (SHAKE sl (runtime_input.toSpec _ rfl) (8 * (2 * m))).cast
        (by omega : (8 * (2 * m)) / 8 = 2 * m) =
      (SHAKE sl ((#v[a.bv] : 𝔹 1) ‖ inp.toSpec n h_inp_len) (2 * m * 8)).cast
        (by simp : (2 * m * 8) / 8 = 2 * m) := by
    apply SHAKE_cast_eq'' sl h_input_bridge
    ring
  -- Indexing both casts at j:
  have h_eq_at_j :
      ((SHAKE sl (runtime_input.toSpec _ rfl) (8 * (2 * m))).cast
        (by omega : (8 * (2 * m)) / 8 = 2 * m))[j] =
      ((SHAKE sl ((#v[a.bv] : 𝔹 1) ‖ inp.toSpec n h_inp_len) (2 * m * 8)).cast
        (by simp : (2 * m * 8) / 8 = 2 * m))[j] := by
    rw [h_shake_eq]
  rw [← h_eq_at_j]
  -- Now: (cast (SHAKE sl runtime_input ...))[j] = s.val[j].bv
  -- via h_runtime_to_spec : s.toSpec = (cast SHAKE ...)
  -- and s.toSpec[j] = sliceToSpecBytes s ... [j] = s.val[j].bv
  have h_s_at : (s.toSpec _ h_s_len)[j]'hj =
    (s.val[j]'(by simp [Slice.length] at h_s_len; rw [h_s_len]; exact hj)).bv := by
    simp [Aeneas.Std.Slice.toSpec, sliceToSpecBytes]
  rw [← h_s_at, h_runtime_to_spec]

/-- `Sample` only cares about the underlying bytes (Array), not the cast proof on `𝔹 2`. -/
private theorem Sample_eq_of_toArray_eq
    (sl : SecurityLevel) (x y : 𝔹 2) (h : x.toArray = y.toArray) :
    Spec.FrodoKEM.Sample sl x = Spec.FrodoKEM.Sample sl y := by
  rw [Vector.toArray_inj.mp h]

/-- The 2-byte slice equality bridging `u16ToLE2` and a byte-pair slice
of the SHAKE output. If `w.val = b0.val + 256 * b1.val`, then
`Sample sl (u16ToLE2 w) = Sample sl ⟨#[b0.bv, b1.bv], _⟩`. -/
private theorem Sample_u16ToLE2_eq_pair
    (sl : SecurityLevel) (w : Std.U16) (b0 b1 : Std.U8)
    (h_w : w.val = b0.val + 256 * b1.val) :
    Spec.FrodoKEM.Sample sl (Properties.FrodoKEM.u16ToLE2 w) =
      Spec.FrodoKEM.Sample sl ⟨#[b0.bv, b1.bv], by simp⟩ := by
  congr 1
  apply Vector.toArray_inj.mp
  unfold Properties.FrodoKEM.u16ToLE2
  simp only [Array.mk.injEq, List.cons.injEq, and_true]
  have h_b0_bv : (b0.val.toUInt8.toBitVec) = b0.bv := by
    rw [show b0.val = b0.bv.toNat from rfl]
    apply BitVec.toNat_inj.mp; simp
  have h_b1_bv : (b1.val.toUInt8.toBitVec) = b1.bv := by
    rw [show b1.val = b1.bv.toNat from rfl]
    apply BitVec.toNat_inj.mp; simp
  have hb0 : b0.val < 256 := by scalar_tac
  have hb1 : b1.val < 256 := by scalar_tac
  refine ⟨?_, ?_⟩
  · -- (w.val % 256).toUInt8.toBitVec = b0.bv
    have h_mod : w.val % 256 = b0.val := by rw [h_w]; omega
    rw [h_mod]; exact h_b0_bv
  · -- (w.val / 256).toUInt8.toBitVec = b1.bv
    have h_div : w.val / 256 = b1.val := by rw [h_w]; omega
    rw [h_div]; exact h_b1_bv

/-- **Spec for `shake_and_sample`** — full FC.

Postcondition: for every `k < t.length`,
`U16.toZq sl (t'[k]) = Spec.Sample sl (slice2 r (2*k))`,
where `r = SHAKE sl (#[prefix] ‖ seed) (16 * t.length)` and
`slice2 r i = ⟨#[r[i], r[i+1]], _⟩ : 𝔹 2`.

Informal proof:
1. `unfold shake_and_sample`; discharge `debug_assert_eq!`.
2. Allocate `input`, copy in `prefix` at index 0 (Vec index write)
   and `seed` at index range `[1..]` (copy_from_slice).
3. Allocate `t_bytes` zeroed, length `2 * t.length`.
4. `step` into per-impl `P.shake.spec`: `t_bytes' = (SHAKE sl
   input.val (2 * t.length * 8)).toList`.
5. `step` into `bytes_to_u16_le_into.spec`: `t'[k] = LE16
   (t_bytes'[2k], t_bytes'[2k+1])`.
6. `step` into `frodo_sample_n.spec`: per-cell `Sample` post.
7. Two `wipe_slice.spec` calls (irrelevant to FC).
8. Compose: `Sample sl (u16ToLE2 (LE16(b0,b1))) = Sample sl (⟨#[b0,b1], _⟩)`
   by the LE roundtrip (TBD bridge `u16ToLE2_LE16_eq`). -/
@[step]
theorem shake_and_sample.spec
    (p : Params)
    (h_std : p.variant = .Standard)
    (t : Slice Std.U16) (seed : Slice Std.U8) (pfx : Std.U8)
    (h_seed : seed.length = bytesSeedSE p)
    (h_t_bound : 2 * t.length ≤ Std.Usize.max) :
    frodokem.shake_and_sample p.Inst t seed pfx
      ⦃ t' =>
          ∃ (h_len : t'.length = t.length),
          (∀ k : ℕ, (h : k < t'.length) →
            u16ToZq p.sl (t'.val[k]'(by simpa using h)) =
              Spec.FrodoKEM.Sample p.sl
                (slice ((SHAKE p.sl
                    (#v[pfx.bv] ‖ seed.toSpec _ h_seed)
                    (2 * t.length * 8)).cast (by simp) : 𝔹 (2 * t.length))
                  (2 * k) 2 (by have := h_len; agrind))) ∧
          (∀ k : ℕ, (h : k < t'.length) →
            (t'.val[k]'(by simpa using h)).val ≤ d p.sl ∨
              2 ^ 16 - d p.sl ≤ (t'.val[k]'(by simpa using h)).val) ⦄ := by
  unfold frodokem.shake_and_sample
  have h_bsse : bytesSeedSE p ≤ 64 := by
    simp [bytesSeedSE, lenSE]
    cases h : p with | mk sl mode _ => cases sl <;> cases mode <;> simp
  let* ⟨ right_val, h_rv ⟩ ← Inst_BYTES_SEED_SE.spec_p p h_std
  step
  let* ⟨ i, h_i ⟩ ← Usize.add_spec
  let* ⟨ input, h_input_val, h_input_len ⟩ ← alloc.vec.from_elem_spec
  let* ⟨ _, back0, h_back0_val, h_back0 ⟩ ← alloc.vec.Vec.index_mut_usize_spec
  let* ⟨ s, back1, h_s_val, h_s_len, h_back1 ⟩ ← alloc.vec.Vec.index_mut_RangeFrom_spec
  · simp [h_back0, alloc.vec.Vec.length, h_input_len, h_i]
  let* ⟨ s1, h_s1 ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  · simp [h_s_len, h_back0, alloc.vec.Vec.length, h_input_len, h_i]; scalar_tac
  let* ⟨ i2, h_i2 ⟩ ← Usize.mul_spec
  let* ⟨ t_bytes, h_tb_val, h_tb_len ⟩ ← alloc.vec.from_elem_spec
  simp only [lift, alloc.vec.Vec.deref_mut]
  let* ⟨ s4, s4_post1, s4_post2 ⟩ ← Params.shake.spec_p
  let* ⟨ t1, t1_post1, t1_post2 ⟩ ← bytes_to_u16_le_into.spec
  · simp [alloc.vec.Vec.deref, Slice.length, s4_post1, h_tb_len, h_i2]
  let* ⟨ t2, t2_post1, t2_post2, t2_post_val ⟩ ← frodo_sample_n.spec_p
  let* ⟨ _wiped_input, _input_len, _input_val ⟩ ← zeroize_vec_u8.spec
  let* ⟨ _wiped_bytes, _bytes_len, _bytes_val ⟩ ← zeroize_vec_u8.spec
  -- The range conjunct is derived from t2_post_val + sampleRuntime_canonical_range.
  have h_range_cell : ∀ k : ℕ, (h : k < t2.length) →
      (t2.val[k]'(by simpa using h)).val ≤ d p.sl ∨
        2 ^ 16 - d p.sl ≤ (t2.val[k]'(by simpa using h)).val := by
    intro k h_k
    have := t2_post_val k h_k
    rw [this]
    exact sampleRuntime_canonical_range p.sl _
  -- Close FC: combine t2_post2 (Sample post), t1_post2 (LE16 post), s4_post2 (SHAKE),
  -- and the input bridge (back1 s1).deref.val = pfx :: seed.val
  refine ⟨by simp [t2_post1, t1_post1], ?_, h_range_cell⟩
  intro k h_k
  -- Step 1: rewrite via t2_post2 to get Sample sl (u16ToLE2 t1[k])
  rw [t2_post2 k h_k]
  have h_t1_len : t1.length = t.length := t1_post1
  have h_k_t1 : k < t1.length := by rw [h_t1_len]; rw [t2_post1, h_t1_len] at h_k; exact h_k
  have h_t1k := t1_post2 k h_k_t1
  -- Reusable size facts
  have h_s4_val_len : s4.val.length = 2 * t.length := by
    simp [s4_post1, Slice.length, h_tb_len, h_i2]
  have h_seedlen : seed.val.length = bytesSeedSE p := by
    have := h_seed; simp [Slice.length] at this; exact this
  have h_i_val : i.val = 1 + bytesSeedSE p := by rw [h_i, h_rv]
  -- Establish: (back1 s1).deref.val = pfx :: seed.val
  have h_back1_val : (back1 s1).val = pfx :: seed.val := by
    have h_b1 : (back1 s1).val = (back0 pfx).val.setSlice! 1 s1.val := h_back1 s1
    have h_b0 : (back0 pfx).val = input.val.set 0 pfx := by rw [h_back0]; simp
    rw [h_b1, h_b0, h_s1, h_input_val, h_i_val, ← h_seedlen]
    exact replicate_set0_setSlice_cons pfx seed.val (0#u8)
  -- s4.val[2k], s4.val[2k+1]
  have h_k_t : k < t.length := by rw [t2_post1, h_t1_len] at h_k; exact h_k
  have h_k2_lt : 2 * k < s4.val.length := by rw [h_s4_val_len]; omega
  have h_k2p1_lt : 2 * k + 1 < s4.val.length := by rw [h_s4_val_len]; omega
  set b0 := s4.val[2 * k]'h_k2_lt with hb0_def
  set b1 := s4.val[2 * k + 1]'h_k2p1_lt with hb1_def
  -- Bridge h_t1k to the b0/b1 form
  have h_t1k' : (((↑t1 : List Std.U16))[k]'(by rw [← Slice.length]; exact h_k_t1)).val = b0.val + 256 * b1.val := by
    have h := h_t1k
    simp only [alloc.vec.Vec.deref] at h
    exact h
  rw [Sample_u16ToLE2_eq_pair p.sl _ b0 b1 h_t1k']
  -- Now goal: Sample sl ⟨#[b0.bv, b1.bv]⟩ = Sample sl (slice (cast SHAKE_spec) (2k) 2 _)
  have h_back1_deref_val : (back1 s1).deref.val = pfx :: seed.val := by
    simp [alloc.vec.Vec.deref, h_back1_val]
  have h_input_bridge :
      ((back1 s1).deref.toSpec ((back1 s1).deref.val.length) rfl).toArray =
        ((#v[pfx.bv] : 𝔹 1) ‖ seed.toSpec (bytesSeedSE p) h_seed).toArray :=
    sliceToSpecBytes_cons_toArray (back1 s1).deref seed pfx h_seed h_back1_deref_val rfl
  have h_tb_len_simpl : Slice.length (⟨↑t_bytes, t_bytes.property⟩ : Slice Std.U8) = 2 * t.length := by
    simp [Slice.length, h_tb_len, h_i2]
  -- Bridge SHAKE: runtime input @ Slice.length outBits ↔ spec input @ 2*t.length*8 outBits,
  -- all at the Array level.
  have h_shake_arr_eq :
      (SHAKE p.sl ((back1 s1).deref.toSpec _ rfl)
            (8 * Slice.length (⟨↑t_bytes, t_bytes.property⟩ : Slice Std.U8))).toArray =
      (SHAKE p.sl ((#v[pfx.bv] : 𝔹 1) ‖ seed.toSpec _ h_seed)
            (2 * t.length * 8)).toArray := by
    have h_n : 8 * Slice.length (⟨↑t_bytes, t_bytes.property⟩ : Slice Std.U8) = 2 * t.length * 8 := by
      rw [h_tb_len_simpl]; ring
    have h_cast := SHAKE_cast_eq'' p.sl h_input_bridge h_n
      (m := 2 * t.length)
      (h_cast1 := by rw [h_tb_len_simpl]; simp)
      (h_cast2 := by simp)
    have := congrArg Vector.toArray h_cast
    rwa [Vector.toArray_cast, Vector.toArray_cast] at this
  -- From s4_post2 at the Array level (cast disappears).
  have h_s4_arr : (s4.toSpec _ s4_post1).toArray =
      (SHAKE p.sl ((back1 s1).deref.toSpec _ rfl)
        (8 * Slice.length (⟨↑t_bytes, t_bytes.property⟩ : Slice Std.U8))).toArray := by
    have := congrArg Vector.toArray s4_post2
    rwa [Vector.toArray_cast] at this
  -- Per-byte equality: chain through both arrays.
  have h_per_byte : ∀ (j : ℕ) (hj : j < 2 * t.length),
      (s4.val[j]'(by rw [h_s4_val_len]; exact hj)).bv =
      (SHAKE p.sl ((#v[pfx.bv] : 𝔹 1) ‖ seed.toSpec _ h_seed)
        (2 * t.length * 8)).toArray[j]'
          (by rw [Vector.size_toArray]; simp; exact hj) := by
    intro j hj
    have hj_sl : j < Slice.length (⟨↑t_bytes, t_bytes.property⟩ : Slice Std.U8) := by
      rw [h_tb_len_simpl]; exact hj
    have hj_r : j < s4.val.length := by rw [h_s4_val_len]; exact hj
    have h_lhs : (s4.val[j]'hj_r).bv =
        (s4.toSpec _ s4_post1).toArray[j]'(by simp; exact hj_sl) := by
      simp [Slice.toSpec, sliceToSpecBytes, Vector.toArray_ofFn, Array.getElem_ofFn]
    rw [h_lhs]
    have h_mid : (s4.toSpec _ s4_post1).toArray[j]'(by simp; exact hj_sl) =
        (SHAKE p.sl ((back1 s1).deref.toSpec _ rfl)
          (8 * Slice.length (⟨↑t_bytes, t_bytes.property⟩ : Slice Std.U8))).toArray[j]'
            (by rw [Vector.size_toArray]; simp; exact hj_sl) := by
      simp only [h_s4_arr]
    rw [h_mid]
    simp only [h_shake_arr_eq]
  -- Close goal.
  apply Sample_eq_of_toArray_eq
  show (#[b0.bv, b1.bv] : Array (BitVec 8)) = _
  simp only [slice, Vector.toArray_ofFn, Array.ofFn_succ, Array.ofFn_zero]
  have heq0 := h_per_byte (2 * k) (by omega)
  have heq1 := h_per_byte (2 * k + 1) (by omega)
  simp only [hb0_def, hb1_def, heq0, heq1, Vector.getElem_toArray]
  rfl

end Properties.FrodoKEM
