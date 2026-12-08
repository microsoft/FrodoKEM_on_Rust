/-
  Shake/PkhMsgSalt.lean — `shake_pkh_msg_salt` (concatenate + SHAKE).

  Rust source: `src/frodokem.rs::shake_pkh_msg_salt`.
  Spec: this helper realises the `SHAKE p (pkh ‖ msg ‖ salt) outBits`
  call from `Spec.Encapsulate` (Spec.lean L582–586): the
  encapsulator computes `(seedSE, k) = SHAKE p (pkh ‖ μ ‖ salt) (lenSE + lensec)`
  by SHAKE-ing the 3-part concatenation.

  ## Algorithm

  1. Allocate `input` of length `2*lensec + lensalt`.
  2. Copy `pkh` into `input[0..lensec]`.
  3. Copy `msg` into `input[lensec..2*lensec]`.
  4. Copy `salt` into `input[2*lensec..]`.
  5. Call `P::shake(out, &input)`.
  6. Wipe `input`.

  ## FC

  Postcondition:
  `out' = (SHAKE sl (pkh ‖ msg ‖ salt) (out.length * 8)).toList`.

  Side condition: `pkh.length = msg.length = bytesLensec sl` and
  `salt.length = bytesSalt sl`.

  ## Trust boundary

  Goes through `Params.shake.spec_p` in `Shake/Bridge.lean`, backed by
  the SHAKE128/SHAKE256 axioms in `Axioms/Shake.lean`.

  ## Bridges

  * `copy_from_slice.step.spec` from the local `Properties/Stdlib.lean`.
  * `zeroize_vec_u8.spec`, the trusted contract for `Vec<u8>::zeroize`.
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

/-- Buffer composition: writing `a`, `b`, `c` into adjacent offsets of a
zero-initialized list of size `a.length + b.length + c.length` yields
`a ++ b ++ c`. -/
private theorem replicate_setSlice_append3 {α : Type} (a b c : List α) (d : α) :
    (((List.replicate (a.length + b.length + c.length) d).setSlice! 0 a).setSlice!
      a.length b).setSlice! (a.length + b.length) c
    = a ++ b ++ c := by
  have hle : b.length ≤ a.length + b.length + c.length - a.length := by agrind
  have hsub : a.length + b.length + c.length - a.length - b.length = c.length := by agrind
  simp +arith [List.setSlice!, min_eq_left hle, hsub]
  have htake : List.take (a.length + b.length) (a ++ (b ++ List.replicate c.length d)) = a ++ b := by
    rw [List.take_append, List.take_of_length_le (show a.length ≤ a.length + b.length from by agrind),
        show a.length + b.length - a.length = b.length from by agrind, List.take_left]
  rw [htake, List.append_assoc]

/-- Reduce `sliceToSpecBytes` to a List via `toArray.toList = .map (·.bv)`. -/
private theorem sliceToSpecBytes_toList (s : Slice Std.U8) (n : ℕ) (h : s.length = n) :
    (sliceToSpecBytes s n h).toArray.toList = s.val.map (·.bv) := by
  have hs : s.val.length = n := by simp [Slice.length] at h; exact h
  subst hs
  simp [sliceToSpecBytes, Vector.toArray_ofFn, Array.toList_ofFn,
        List.ofFn_getElem_eq_map s.val (·.bv)]

/-- Bridge: if a `Slice U8` `s` of length `n` has `s.val = a ++ b ++ c`,
then the underlying `Array` of `s.toSpec n _` equals the underlying `Array`
of `a.toSpec ‖ b.toSpec ‖ c.toSpec`.

This is a `toArray`-level bridge that sidesteps dependent-type mismatches
when the length parameter `n` differs syntactically from `n_a + n_b + n_c`. -/
private theorem sliceToSpecBytes_append3_toArray
    (s a b c : Slice Std.U8) {n_a n_b n_c : ℕ}
    (h_a : a.length = n_a) (h_b : b.length = n_b) (h_c : c.length = n_c)
    (h_concat : s.val = a.val ++ b.val ++ c.val)
    {n : ℕ} (h_n : s.length = n) :
    (s.toSpec n h_n).toArray =
      ((a.toSpec n_a h_a ‖ b.toSpec n_b h_b) ‖ c.toSpec n_c h_c).toArray := by
  apply Array.toList_inj.mp
  show (sliceToSpecBytes s n h_n).toArray.toList = _
  rw [sliceToSpecBytes_toList,
      show (((a.toSpec n_a h_a) ‖ b.toSpec n_b h_b) ‖ c.toSpec n_c h_c).toArray =
           ((a.toSpec n_a h_a).toArray ++ (b.toSpec n_b h_b).toArray) ++
             (c.toSpec n_c h_c).toArray from rfl,
      Array.toList_append, Array.toList_append,
      sliceToSpecBytes_toList, sliceToSpecBytes_toList, sliceToSpecBytes_toList,
      h_concat, List.map_append, List.map_append]

/-- Length-and-input congruence for SHAKE. Bridges two SHAKE applications
whose inputs agree as `Array`s (even if their `Vector` types differ in
length) and whose `outBits` parameters are equal. Avoids dependent rewrites
by stating the type-changing equalities propositionally. -/
private theorem SHAKE_cast_eq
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

/-- **Spec for `shake_pkh_msg_salt`** — full FC.

Informal proof:
1. `unfold shake_pkh_msg_salt`; discharge the three `debug_assert`s via
   `Inst_BYTES_LENSEC.spec` / `Inst_BYTES_SALT.spec`.
2. `step` allocate `from_elem 0 i1` → `input : Vec U8` of length
   `2*lensec + lensalt`, content all zeros.
3. Three pairs of `step` calls
   (`index_mut_RangeTo` / `index_mut_Range` / `index_mut_RangeFrom`)
   followed by `copy_from_slice.step_spec` fill the buffer with
   `pkh.val`, `msg.val`, `salt.val` at offsets `0`, `lensec`,
   `2*lensec` respectively.  Composing via `setSlice!` and applying
   `replicate_setSlice_append3` yields `input3.val = pkh ++ msg ++ salt`.
4. `step` into `Params.shake.spec_refines` lifts the buffer to
   `Spec.FrodoKEM.SHAKE p.sl _ (8 * out.length)`.
5. `step` into `common.wipe_slice.spec` leaves `out` untouched.
6. Close FC via `sliceToSpecBytes_append3_toArray` bridging
   `input3.toSpec _ = pkh.toSpec _ ‖ msg.toSpec _ ‖ salt.toSpec _`. -/
@[step]
theorem shake_pkh_msg_salt.spec
    (p : Params)
    (h_std : p.variant = .Standard)
    (out pkh msg salt : Slice Std.U8)
    (h_pkh : pkh.length = bytesLensec p.sl)
    (h_msg : msg.length = bytesLensec p.sl)
    (h_salt : salt.length = bytesSalt p) :
    frodokem.shake_pkh_msg_salt p.Inst out pkh msg salt
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = out.length),
            out'.toSpec out.length h_out_len' =
              (SHAKE p.sl
                  (pkh.toSpec _ h_pkh ‖
                   msg.toSpec _ h_msg ‖
                   salt.toSpec _ h_salt)
                  (out.length * 8)).cast (by simp) ⦄ := by
  unfold frodokem.shake_pkh_msg_salt
  have h_bls_small : bytesLensec p.sl ≤ 32 := by
    simp [bytesLensec]; cases p.sl <;> simp [lensec]
  have h_bsalt_small : bytesSalt p ≤ 64 := by
    simp [bytesSalt, lensalt]
    cases h : p with | mk sl mode _ => cases sl <;> cases mode <;> simp
  let* ⟨ right_val, h_rv ⟩ ← Inst_BYTES_LENSEC.spec_p
  step
  step
  let* ⟨ right_val1, h_rv1 ⟩ ← Inst_BYTES_SALT.spec_p p h_std
  step
  let* ⟨ i_mul, h_i_mul ⟩ ← Usize.mul_spec
  let* ⟨ i1, h_i1 ⟩ ← Usize.add_spec
  let* ⟨ input, h_input_val, h_input_len ⟩ ← alloc.vec.from_elem_spec
  -- Slab 1: [0, lensec) ← pkh
  let* ⟨ s, back0, h_s_val, h_s_len, h_back0 ⟩ ← alloc.vec.Vec.index_mut_RangeTo_spec
  let* ⟨ s1, h_s1 ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  have h_back0_len : ∀ s', (back0 s').length = input.length := by
    intro s'; have := h_back0 s'
    simp [alloc.vec.Vec.length, this]
  -- Slab 2: [lensec, 2*lensec) ← msg
  let* ⟨ i2, h_i2 ⟩ ← Usize.mul_spec
  let* ⟨ s2, back1, h_s2_val, h_s2_len, h_back1 ⟩ ← alloc.vec.Vec.index_mut_Range_spec
  let* ⟨ s3, h_s3 ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  · scalar_tac
  have h_back1_len : ∀ s', (back1 s').length = input.length := by
    intro s'; have := h_back1 s'
    simp [alloc.vec.Vec.length, this, Slice.setSlice!, h_back0_len]
  -- Slab 3: [2*lensec, len) ← salt
  let* ⟨ i3, h_i3 ⟩ ← Usize.mul_spec
  let* ⟨ s4, back2, h_s4_val, h_s4_len, h_back2 ⟩ ← alloc.vec.Vec.index_mut_RangeFrom_spec
  let* ⟨ s5, h_s5 ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  · have := h_back1_len s3; simp [Slice.length] at *; scalar_tac
  -- SHAKE
  let* ⟨ out1, h_out_len, h_out_eq ⟩ ← Params.shake.spec_p
  -- wipe
  let* ⟨ _wiped, _wipe_len, _wipe_val ⟩ ← zeroize_vec_u8.spec
  -- Close FC: (back2 s5).deref.val = pkh ++ msg ++ salt via replicate_setSlice_append3
  refine ⟨h_out_len, ?_⟩
  have h2 : (back2 s5).val = ((back1 s3).val).setSlice! i3.val s5.val := h_back2 s5
  have h1 : (back1 s3).val = ((back0 s1).val).setSlice! right_val.val s3.val := by
    rw [h_back1 s3, Slice.setSlice!_val]
  have h0 : (back0 s1).val = input.val.setSlice! 0 s1.val := h_back0 s1
  have hrv : (↑right_val : ℕ) = pkh.val.length := by
    have hp := h_pkh; simp only [Slice.length] at hp; scalar_tac
  have h_i1_val : (↑i1 : ℕ) = pkh.val.length + msg.val.length + salt.val.length := by
    have hp := h_pkh; have hm := h_msg; have hs := h_salt
    simp only [Slice.length] at hp hm hs
    rw [h_i1, h_i_mul]; scalar_tac
  have h_back2_val : (back2 s5).val = pkh.val ++ msg.val ++ salt.val := by
    rw [h2, h1, h0, h_s5, h_s3, h_s1, h_input_val, h_i1_val, h_i3,
        show (2 * (↑right_val : ℕ)) = pkh.val.length + msg.val.length from by
          have hp := h_pkh; have hm := h_msg
          simp only [Slice.length] at hp hm
          scalar_tac,
        show (↑right_val : ℕ) = pkh.val.length from hrv]
    have := replicate_setSlice_append3 pkh.val msg.val salt.val 0#u8
    convert this using 2
  rw [h_out_eq]
  have h_deref_val : (back2 s5).deref.val = pkh.val ++ msg.val ++ salt.val := h_back2_val
  -- Close via SHAKE_cast_eq: the SHAKE inputs agree as Arrays via the toArray bridge,
  -- and the outBits arguments are equal up to `mul_comm`.
  apply SHAKE_cast_eq
  · exact sliceToSpecBytes_append3_toArray (s := (back2 s5).deref)
      (a := pkh) (b := msg) (c := salt) h_pkh h_msg h_salt h_deref_val _
  · ring

end Properties.FrodoKEM
