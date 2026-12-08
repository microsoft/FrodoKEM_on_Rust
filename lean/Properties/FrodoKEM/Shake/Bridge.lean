import Properties.FrodoKEM.Basic
import Axioms.Shake

open Aeneas Aeneas.Std Result
open Spec Spec.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

private theorem cast_shake128 {len : Nat} (input : 𝔹 len) {n m : Nat}
    (h : n = m) :
    Spec.SHA3.shake128 input n =
      (Spec.SHA3.shake128 input m).cast h.symm := by
  subst h
  rfl

private theorem cast_shake256 {len : Nat} (input : 𝔹 len) {n m : Nat}
    (h : n = m) :
    Spec.SHA3.shake256 input n =
      (Spec.SHA3.shake256 input m).cast h.symm := by
  subst h
  rfl

@[step]
theorem Frodo640.Insts.FrodokemFrodokemParams.shake.spec
    (out input : Slice U8) :
    frodokem.Frodo640.Insts.FrodokemFrodokemParams.shake out input
    ⦃ (r : Slice U8) =>
      ∃ (hLen : r.length = out.length),
        r.toSpec out.length hLen =
          (Spec.SHA3.shake128 (input.toSpec input.length) out.length).cast
            (by simp) ⦄ := by
  unfold frodokem.Frodo640.Insts.FrodokemFrodokemParams.shake
  step as ⟨r, hLen, hEq⟩
  refine ⟨hLen, ?_⟩
  simpa using hEq

@[step]
theorem Frodo976.Insts.FrodokemFrodokemParams.shake.spec
    (out input : Slice U8) :
    frodokem.Frodo976.Insts.FrodokemFrodokemParams.shake out input
    ⦃ (r : Slice U8) =>
      ∃ (hLen : r.length = out.length),
        r.toSpec out.length hLen =
          (Spec.SHA3.shake256 (input.toSpec input.length) out.length).cast
            (by simp) ⦄ := by
  unfold frodokem.Frodo976.Insts.FrodokemFrodokemParams.shake
  step as ⟨r, hLen, hEq⟩
  refine ⟨hLen, ?_⟩
  simpa using hEq

@[step]
theorem Frodo1344.Insts.FrodokemFrodokemParams.shake.spec
    (out input : Slice U8) :
    frodokem.Frodo1344.Insts.FrodokemFrodokemParams.shake out input
    ⦃ (r : Slice U8) =>
      ∃ (hLen : r.length = out.length),
        r.toSpec out.length hLen =
          (Spec.SHA3.shake256 (input.toSpec input.length) out.length).cast
            (by simp) ⦄ := by
  unfold frodokem.Frodo1344.Insts.FrodokemFrodokemParams.shake
  step as ⟨r, hLen, hEq⟩
  refine ⟨hLen, ?_⟩
  simpa using hEq

@[step]
theorem Params.shake.spec_p
    (p : Spec.FrodoKEM.Params)
    (out input : Slice U8) :
    p.Inst.shake out input
    ⦃ (r : Slice U8) =>
      ∃ (hLen : r.length = out.length),
        r.toSpec out.length hLen =
          (Spec.FrodoKEM.SHAKE p.sl (input.toSpec input.length)
            (8 * out.length)).cast (by simp) ⦄ := by
  rcases p with ⟨sl, variant, prg⟩
  cases h : sl
  · let* ⟨r, hLen, hEq⟩ ← Frodo640.Insts.FrodokemFrodokemParams.shake.spec
    refine ⟨hLen, ?_⟩
    have hDiv : (8 * out.length) / 8 = out.length := by scalar_tac
    simp only [Spec.FrodoKEM.SHAKE]
    rw [hEq, cast_shake128 _ hDiv, Vector.cast_cast]
  · let* ⟨r, hLen, hEq⟩ ← Frodo976.Insts.FrodokemFrodokemParams.shake.spec
    refine ⟨hLen, ?_⟩
    have hDiv : (8 * out.length) / 8 = out.length := by scalar_tac
    simp only [Spec.FrodoKEM.SHAKE]
    rw [hEq, cast_shake256 _ hDiv, Vector.cast_cast]
  · let* ⟨r, hLen, hEq⟩ ← Frodo1344.Insts.FrodokemFrodokemParams.shake.spec
    refine ⟨hLen, ?_⟩
    have hDiv : (8 * out.length) / 8 = out.length := by scalar_tac
    simp only [Spec.FrodoKEM.SHAKE]
    rw [hEq, cast_shake256 _ hDiv, Vector.cast_cast]

theorem Params.shake.byte_eq_of.spec
    {p : Spec.FrodoKEM.Params} {out input r : Slice U8}
    (hLen : r.length = out.length)
    (hEq : r.toSpec out.length hLen =
      (Spec.FrodoKEM.SHAKE p.sl (input.toSpec input.length)
        (8 * out.length)).cast (by simp))
    (j : Nat) (hj : j < out.length) :
    (r.val[j]'(by rw [show r.val.length = r.length from rfl, hLen]; exact hj)).bv =
      (Spec.FrodoKEM.SHAKE p.sl (input.toSpec input.length)
        (8 * out.length)).toArray[j]'
          (by rw [Vector.size_toArray]; simp; exact hj) := by
  have hArr : (r.toSpec out.length hLen).toArray =
      (Spec.FrodoKEM.SHAKE p.sl (input.toSpec input.length)
        (8 * out.length)).toArray := by
    rw [hEq, Vector.toArray_cast]
  have hjr : j < r.val.length := by
    rw [show r.val.length = r.length from rfl, hLen]
    exact hj
  have hLeft :
      (r.toSpec out.length hLen).toArray[j]'(by simp; exact hj) =
        (r.val[j]'hjr).bv := by
    simp [Slice.toSpec, sliceToSpecBytes, Vector.toArray_ofFn,
      Array.getElem_ofFn]
  have hRight :
      (r.toSpec out.length hLen).toArray[j]'(by simp; exact hj) =
        (Spec.FrodoKEM.SHAKE p.sl (input.toSpec input.length)
          (8 * out.length)).toArray[j]'
            (by rw [Vector.size_toArray]; simp; exact hj) := by
    simp only [hArr]
  exact hLeft.symm.trans hRight

end Properties.FrodoKEM
