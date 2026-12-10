# Extraction provenance

date       : 2026-09-02 14:43 UTC
command    : make extract
rust       : https://github.com/patricklonga/FrodoKEM_on_Rust @ 7db582e (branch fournet/verification-refresh-clean)
source     : src/frodokem.rs sha256 5a5f326dc80504cbeead34b62bbec5a774ac9dd25f839925ea009afa11d04d9b
aeneas     : https://github.com/AeneasVerif/aeneas @ 379890b54b4961dc7729e314c6eefdc09fe50981
charon     : https://github.com/AeneasVerif/charon @ 89ac118194b978d8cf753222c19f313521377aa0
rustc      : project nightly-2026-06-01 / charon-driver nightly-2026-08-18
lean       : leanprover/lean4:v4.31.0
options    : -loops-to-rec; CHARON_OPTIONS=--opaque 'crate::frodokem::cipher' --opaque 'crate::frodokem::cipher_encrypt_block' --opaque 'crate::shake::shake128' --opaque 'crate::shake::shake256' --opaque 'crate::random::random_bytes' --exclude 'crate::frodokem::{core::fmt::Debug<crate::frodokem::FrodoKemKeygenError>}' --hide-marker-traits --hide-allocator ; AENEAS_OPTIONS=
status     : SUCCESS (extraction, post-processing, and Code smoke build)
notes      : TypesExternal.lean models the opaque RustCrypto Aes128 value
             as the AES-128 spec key. AES, SHAKE, randomness, and the derived
             Debug implementation are selected by explicit Charon options.
             Rust zeroize calls are extracted unchanged as opaque operations.
             FunsExternal.lean matches its generated template exactly.
             Axioms/Zeroize.lean supplies the audited zeroization
             contracts; Axioms/Aes.lean supplies the audited AES contracts.

-- 2026-12-10 13:43 UTC ----------------------------------------------
date       : 2026-12-10 13:43 UTC
command    : make extract
rust       : https://github.com/microsoft/FrodoKEM_on_Rust @ 15e099f (tree a045c36)
source     : src/frodokem.rs sha256 48adbcf357acc9d6b52cd2943ea56e071b2d2d10fe17568eec1ac8096e251664
aeneas     : https://github.com/AeneasVerif/aeneas @ 379890b54b4961dc7729e314c6eefdc09fe50981
charon     : https://github.com/AeneasVerif/charon @ 89ac118194b978d8cf753222c19f313521377aa0
rustc      : project nightly-2026-06-01 / charon-driver nightly-2026-08-18
lean       : leanprover/lean4:v4.31.0
options    : -loops-to-rec; CHARON_OPTIONS=--opaque 'crate::frodokem::cipher' --opaque 'crate::frodokem::cipher_encrypt_block' --opaque 'crate::shake::shake128' --opaque 'crate::shake::shake256' --opaque 'crate::random::random_bytes' --exclude 'crate::frodokem::{core::fmt::Debug<crate::frodokem::FrodoKemKeygenError>}' --hide-marker-traits --hide-allocator ; AENEAS_OPTIONS=
status     : SUCCESS (extraction, post-processing, and Code smoke build)
notes      : TypesExternal.lean models the opaque RustCrypto Aes128 value
             as the AES-128 spec key. AES, SHAKE, randomness, and the derived
             Debug implementation are selected by explicit Charon options.
             Rust zeroize calls are extracted unchanged as opaque operations.
             FunsExternal.lean matches its generated template exactly.
             Axioms/Zeroize.lean supplies the audited zeroization
             contracts; Axioms/Aes.lean supplies the audited AES contracts.
