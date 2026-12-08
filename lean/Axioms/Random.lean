import Code
import Spec.Defs

open Aeneas Aeneas.Std Result
open Spec

namespace Properties.FrodoKEM

/-- Trusted environment contract: allocation of the requested short random
buffer succeeds and the operating-system random source returns bytes rather
than aborting. The production Rust wrapper allocates a `Vec` and calls `expect`
on RNG failure, so this axiom explicitly assumes both successful allocation and
successful OS RNG operation. -/
@[step]
axiom random_bytes.spec (len : Usize) :
    random.random_bytes len
    ⦃ (bytes : alloc.vec.Vec U8) =>
      ∃ tape : Nat → Byte,
        bytes.length = len.val ∧
        ∀ i (h : i < bytes.length), (bytes.val[i]'h).bv = tape i ⦄

end Properties.FrodoKEM
