import Code
import Spec.SHA3.Spec
import Properties.SliceToSpec

open Aeneas Aeneas.Std Result
open Spec

namespace Properties.FrodoKEM

@[step]
axiom shake128.spec (out input : Slice U8) :
    shake.shake128 out input
    ⦃ (out' : Slice U8) =>
      ∃ (hLen : out'.length = out.length),
        out'.toSpec out.length hLen =
          SHA3.shake128 (input.toSpec input.length) out.length ⦄

@[step]
axiom shake256.spec (out input : Slice U8) :
    shake.shake256 out input
    ⦃ (out' : Slice U8) =>
      ∃ (hLen : out'.length = out.length),
        out'.toSpec out.length hLen =
          SHA3.shake256 (input.toSpec input.length) out.length ⦄

end Properties.FrodoKEM
