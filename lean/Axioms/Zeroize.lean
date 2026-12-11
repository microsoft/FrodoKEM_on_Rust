import Code

open Aeneas Aeneas.Std Result
open frodokem

namespace Properties.FrodoKEM

/-! Aeneas extracts the unmodified `zeroize` calls, but currently leaves the
generic `Vec` and array implementations opaque. These contracts are explicit
trust assumptions stating their full length-preserving zeroing behavior. -/

@[step]
axiom zeroize_vec_u8.spec (data : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) data
    ⦃ (data' : alloc.vec.Vec U8) =>
      data'.length = data.length ∧
      ∀ i (h : i < data'.length), data'[i] = 0#u8 ⦄

@[step]
axiom zeroize_vec_u16.spec (data : alloc.vec.Vec U16) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes) data
    ⦃ (data' : alloc.vec.Vec U16) =>
      data'.length = data.length ∧
      ∀ i (h : i < data'.length), data'[i] = 0#u16 ⦄

@[step]
axiom zeroize_array_u16.spec {N : Usize} (data : Array U16 N) :
    Array.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes) data
    ⦃ (data' : Array U16 N) =>
      ∀ i (h : i < data'.length), data'[i] = 0#u16 ⦄

end Properties.FrodoKEM
