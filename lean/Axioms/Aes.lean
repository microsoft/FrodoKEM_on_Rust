import Code
import Spec.AES.ArrayBridge
import Properties.SliceToSpec

open Aeneas Aeneas.Std Result
open Spec
open frodokem.aesgcm

namespace aes

abbrev AesExpandedKey (_keySize : Usize) := aes.autodetect.Aes128

def arrayToAesKey
    (key : Array U8 16#usize) : AES.Key AES.Params.aes128 :=
  Vector.ofFn fun i =>
    (key.val[i.val]'(by
      have hLen := key.property
      simp [AES.Params.Nk] at hLen ⊢)).bv

end aes

namespace Properties.FrodoKEM

/-! The Rust source deliberately exposes a monomorphic AES-128 boundary.
These two contracts are the cryptographic trust assumptions connecting that
opaque boundary to the pure Lean AES specification. -/

def sliceToAesKey (seed : Slice U8) (h : seed.length = 16) :
    AES.Key AES.Params.aes128 :=
  seed.toSpec 16 h

def validAesExpandedKey
    (key : aes.autodetect.Aes128)
    (kSpec : AES.Key AES.Params.aes128) : Prop :=
  key = kSpec

@[step]
axiom cipher.spec (seed : Slice U8) (h : seed.length = 16) :
    frodokem.cipher seed
    ⦃ (key : aes.autodetect.Aes128) =>
      validAesExpandedKey key (sliceToAesKey seed h) ⦄

@[step]
axiom cipher_encrypt_block.spec
    {kSpec : AES.Key AES.Params.aes128}
    (key : aes.autodetect.Aes128)
    (block : Array U8 16#usize)
    (hKey : validAesExpandedKey key kSpec) :
    frodokem.cipher_encrypt_block key block
    ⦃ (out : Array U8 16#usize) =>
      arrayToAesBlock out =
        AES.cipher (arrayToAesBlock block) (AES.keyExpansion kSpec) ⦄

end Properties.FrodoKEM
