//! Functional tests for FrodoKEM
//!
//! Property/round-trip tests that exercise the public API with fresh
//! randomness across all parameter sets:
//!   * basic KEM correctness (encaps/decaps agree),
//!   * implicit rejection (FO transform) on corrupted ciphertexts,
//!   * length validation for malformed buffers.

use frodokem::frodokem::{
    frodokem_decaps, frodokem_encaps, frodokem_keygen,
    Frodo1344, Frodo640, Frodo976, FrodoKemKeygenError, Params,
};

mod rng;                              // Same DRBG used by test_KAT.rs
use rng::AesCtrDrbg;
use frodokem::random::with_test_rng;
use std::cell::RefCell;

// Generate a fresh keypair into correctly sized buffers
fn generate_key<P: Params>() -> Result<(Vec<u8>, Vec<u8>), FrodoKemKeygenError> {
    let mut pk = vec![0u8; P::PK_LEN];
    let mut sk = vec![0u8; P::SK_LEN];
    frodokem_keygen::<P>(&mut pk, &mut sk)?;
    Ok((pk, sk))
}

// Encapsulate against `pk`, returning (shared_secret, ciphertext)
fn encapsulate<P: Params>(pk: &[u8]) -> Result<(Vec<u8>, Vec<u8>), FrodoKemKeygenError> {
    let mut ct = vec![0u8; P::CT_LEN];
    let mut ss = vec![0u8; P::SS_LEN];
    frodokem_encaps::<P>(&mut ct, &mut ss, pk)?;
    Ok((ss, ct))
}

// -----------------------------------------------------------------------------
// Core correctness
// -----------------------------------------------------------------------------

// Encapsulation and decapsulation must agree on the shared secret
fn roundtrip<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk, sk) = generate_key::<P>()?;
    let (ss_enc, ct) = encapsulate::<P>(&pk)?;

    let mut ss_dec = vec![0u8; P::SS_LEN];
    frodokem_decaps::<P>(&mut ss_dec, &ct, &sk)?;

    assert_eq!(ss_enc, ss_dec, "shared secret mismatch for {name}");
    Ok(())
}

#[test]
fn kem_correctness_roundtrip() -> Result<(), FrodoKemKeygenError> {
    roundtrip::<Frodo640>("Frodo640")?;
    roundtrip::<Frodo976>("Frodo976")?;
    roundtrip::<Frodo1344>("Frodo1344")?;
    Ok(())
}

// -----------------------------------------------------------------------------
// Implicit rejection (FO transform)
// ---------------------------------------------------------------------------->

// A corrupted ciphertext must still decapsulate successfully (constant-time
// path) but yield a different shared secret than the honest one
fn corrupted_ciphertext<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk, sk) = generate_key::<P>()?;
    let (ss_enc, ct) = encapsulate::<P>(&pk)?;

    // Flip a bit in the first ciphertext byte (within ct_1).
    let mut ct_bad = ct.clone();
    ct_bad[0] ^= 0x01;

    let mut ss_bad = vec![0u8; P::SS_LEN];
    frodokem_decaps::<P>(&mut ss_bad, &ct_bad, &sk)?;

    assert_ne!(
        ss_bad, ss_enc,
        "corrupted ciphertext should not yield the honest shared secret for {name}"
    );
    Ok(())
}

// Flip one bit in a chosen ciphertext region. Honest decaps must reject (FO)
fn corrupt_region<P: Params>(name: &str, region: &str, idx: usize) -> Result<(), FrodoKemKeygenError> {
    let (pk, sk) = generate_key::<P>()?;
    let (ss_honest, ct) = encapsulate::<P>(&pk)?;

    let mut ct_bad = ct.clone();
    ct_bad[idx] ^= 0x01;

    let mut ss_bad = vec![0u8; P::SS_LEN];
    frodokem_decaps::<P>(&mut ss_bad, &ct_bad, &sk)?;
    assert_ne!(ss_bad, ss_honest, "{name}: corrupting {region} must trigger implicit rejection");
    Ok(())
}

// A different (valid) secret key must not recover the honest shared secret
fn foreign_sk_rejected<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk_a, _sk_a) = generate_key::<P>()?;
    let (_pk_b, sk_b) = generate_key::<P>()?;
    let (ss_honest, ct) = encapsulate::<P>(&pk_a)?;

    let mut ss_foreign = vec![0u8; P::SS_LEN];
    frodokem_decaps::<P>(&mut ss_foreign, &ct, &sk_b)?;
    assert_ne!(ss_foreign, ss_honest, "{name}: foreign secret key must not recover the honest secret");
    Ok(())
}

// On a valid ciphertext the FO check passes, so the leading implicit-rejection
// secret `s` is never selected: tampering it must not change the shared secret
fn tampered_sk_rejection_secret_is_inert<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk, mut sk) = generate_key::<P>()?;
    let (ss_honest, ct) = encapsulate::<P>(&pk)?;

    sk[0] ^= 0xFF; // first byte of `s`
    let mut ss = vec![0u8; P::SS_LEN];
    frodokem_decaps::<P>(&mut ss, &ct, &sk)?;
    assert_eq!(ss, ss_honest, "{name}: tampering `s` changed the secret on a valid ct");
    Ok(())
}

// Corrupting the embedded public key (seed_a) makes Bpp != Bp -> rejection
fn tampered_sk_pk_region_triggers_rejection<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk, mut sk) = generate_key::<P>()?;
    let (ss_honest, ct) = encapsulate::<P>(&pk)?;

    sk[P::BYTES_LENSEC] ^= 0x01;  // first byte of seed_a inside the embedded pk
    let mut ss = vec![0u8; P::SS_LEN];
    frodokem_decaps::<P>(&mut ss, &ct, &sk)?;
    assert_ne!(ss, ss_honest, "{name}: corrupting embedded pk should trigger rejection");
    Ok(())
}

#[test]
fn decapsulate_corrupted_ciphertext_is_rejected() -> Result<(), FrodoKemKeygenError> {
    corrupted_ciphertext::<Frodo640>("Frodo640")?;
    corrupted_ciphertext::<Frodo976>("Frodo976")?;
    corrupted_ciphertext::<Frodo1344>("Frodo1344")?;
    Ok(())
}

#[test]
fn negative_rejection() -> Result<(), FrodoKemKeygenError> {
    fn run<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
        corrupt_region::<P>(name, "ct_1", 0)?;
        corrupt_region::<P>(name, "ct_2", P::CT1_LEN)?;
        corrupt_region::<P>(name, "salt", P::CT1_LEN + P::CT2_LEN)?;
        foreign_sk_rejected::<P>(name)?;
        tampered_sk_rejection_secret_is_inert::<P>(name)?;
        tampered_sk_pk_region_triggers_rejection::<P>(name)?;
        Ok(())
    }
    run::<Frodo640>("Frodo640")?;
    run::<Frodo976>("Frodo976")?;
    run::<Frodo1344>("Frodo1344")?;
    Ok(())
}

// -----------------------------------------------------------------------------
// Length validation
// ---------------------------------------------------------------------------->

// Malformed buffers must produce the appropriate length error instead of
// panicking. Buffer contents are irrelevant: the length checks run first
fn wrong_lengths<P: Params>(name: &str) {
    // keygen: wrong public-key length
    assert!(
        matches!(
            frodokem_keygen::<P>(&mut vec![0u8; P::PK_LEN + 1], &mut vec![0u8; P::SK_LEN]),
            Err(FrodoKemKeygenError::WrongPublicKeyLen { .. })
        ),
        "{name}: keygen should reject wrong public-key length"
    );

    // keygen: wrong secret-key length
    assert!(
        matches!(
            frodokem_keygen::<P>(&mut vec![0u8; P::PK_LEN], &mut vec![0u8; P::SK_LEN - 1]),
            Err(FrodoKemKeygenError::WrongSecretKeyLen { .. })
        ),
        "{name}: keygen should reject wrong secret-key length"
    );

    // encaps: wrong public-key length
    assert!(
        matches!(
            frodokem_encaps::<P>(
                &mut vec![0u8; P::CT_LEN],
                &mut vec![0u8; P::SS_LEN],
                &vec![0u8; P::PK_LEN + 1]
            ),
            Err(FrodoKemKeygenError::WrongPublicKeyLen { .. })
        ),
        "{name}: encaps should reject wrong public-key length"
    );

    // encaps: wrong ciphertext length
    assert!(
        matches!(
            frodokem_encaps::<P>(
                &mut vec![0u8; P::CT_LEN - 1],
                &mut vec![0u8; P::SS_LEN],
                &vec![0u8; P::PK_LEN]
            ),
            Err(FrodoKemKeygenError::WrongCiphertextLen { .. })
        ),
        "{name}: encaps should reject wrong ciphertext length"
    );

    // encaps: wrong shared-secret length
    assert!(
        matches!(
            frodokem_encaps::<P>(
                &mut vec![0u8; P::CT_LEN],
                &mut vec![0u8; P::SS_LEN + 1],
                &vec![0u8; P::PK_LEN]
            ),
            Err(FrodoKemKeygenError::WrongSharedSecretLen { .. })
        ),
        "{name}: encaps should reject wrong shared-secret length"
    );

    // decaps: wrong secret-key length
    assert!(
        matches!(
            frodokem_decaps::<P>(
                &mut vec![0u8; P::SS_LEN],
                &vec![0u8; P::CT_LEN],
                &vec![0u8; P::SK_LEN - 1]
            ),
            Err(FrodoKemKeygenError::WrongSecretKeyLen { .. })
        ),
        "{name}: decaps should reject wrong secret-key length"
    );

    // decaps: wrong ciphertext length
    assert!(
        matches!(
            frodokem_decaps::<P>(
                &mut vec![0u8; P::SS_LEN],
                &vec![0u8; P::CT_LEN + 1],
                &vec![0u8; P::SK_LEN]
            ),
            Err(FrodoKemKeygenError::WrongCiphertextLen { .. })
        ),
        "{name}: decaps should reject wrong ciphertext length"
    );

    // decaps: wrong shared-secret length
    assert!(
        matches!(
            frodokem_decaps::<P>(
                &mut vec![0u8; P::SS_LEN - 1],
                &vec![0u8; P::CT_LEN],
                &vec![0u8; P::SK_LEN]
            ),
            Err(FrodoKemKeygenError::WrongSharedSecretLen { .. })
        ),
        "{name}: decaps should reject wrong shared-secret length"
    );
}

#[test]
fn rejects_wrong_buffer_lengths() {
    wrong_lengths::<Frodo640>("Frodo640");
    wrong_lengths::<Frodo976>("Frodo976");
    wrong_lengths::<Frodo1344>("Frodo1344");
}

// Two independent keygens must differ (i.e., randomness is consumed)
fn keys_are_independent<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk1, sk1) = generate_key::<P>()?;
    let (pk2, sk2) = generate_key::<P>()?;
    assert_ne!(pk1, pk2, "{name}: two keygens produced identical public keys");
    assert_ne!(sk1, sk2, "{name}: two keygens produced identical secret keys");
    Ok(())
}

// Encapsulation is salted: same pk, two calls -> distinct ct and ss
fn encaps_is_randomized<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk, _sk) = generate_key::<P>()?;
    let (ss_a, ct_a) = encapsulate::<P>(&pk)?;
    let (ss_b, ct_b) = encapsulate::<P>(&pk)?;
    assert_ne!(ct_a, ct_b, "{name}: identical ciphertext across two encapsulations");
    assert_ne!(ss_a, ss_b, "{name}: identical shared secret across two encapsulations");
    Ok(())
}

// Check keygen output layout: sk = s || pk || S || pkh, so pk is embedded properly
fn sk_embeds_pk<P: Params>(name: &str) -> Result<(), FrodoKemKeygenError> {
    let (pk, sk) = generate_key::<P>()?;
    let start = P::BYTES_LENSEC;
    let end = start + P::PK_LEN;
    assert_eq!(&sk[start..end], &pk[..], "{name}: sk does not embed pk at the right offset");
    Ok(())
}

// -----------------------------------------------------------------------------
// Seeded iteration harness
// -----------------------------------------------------------------------------
// Drives the library RNG from a NIST CTR-DRBG seeded by the iteration index, so
// every iteration is reproducible: a failure at "(iter N)" replays identically.

// Per-set iteration count; override them with FRODO_TEST_ITERS=N
fn iters(default: u64) -> u64 {
    std::env::var("FRODO_TEST_ITERS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

// 48-byte DRBG seed derived from the iteration index
fn seed48(i: u64) -> [u8; 48] {
    let mut s = [0u8; 48];
    s[..8].copy_from_slice(&i.to_le_bytes());
    s
}

// Install a seeded DRBG as the library RNG for the duration of `f`
fn with_seeded_rng<R>(i: u64, f: impl FnOnce() -> R) -> R {
    let drbg = RefCell::new(AesCtrDrbg::new(&seed48(i)));
    with_test_rng(move |out: &mut [u8]| drbg.borrow_mut().generate(out), f)
}

// Run an existing per-set helper `n` times under seeded randomness. The helper's
// own `{name}` assertion messages carry the iteration index for free
fn iterate(base: &str, n: u64, body: fn(&str) -> Result<(), FrodoKemKeygenError>)
    -> Result<(), FrodoKemKeygenError> {
    let n = n.max(1);                      // FRODO_TEST_ITERS=0 still runs once
    let step = (n / 10).max(1);            // ~10 progress lines regardless of n
    println!("[{base}] running {n} iteration(s)");
    for i in 0..n {
        with_seeded_rng(i, || body(&format!("{base} (iter {i})")))?;
        if (i + 1) % step == 0 || i + 1 == n {
            println!("[{base}] {}/{n} done", i + 1);
        }
    }
    Ok(())
}

#[test]
fn positive_properties() -> Result<(), FrodoKemKeygenError> {
    for f in [
        keys_are_independent::<Frodo640>, encaps_is_randomized::<Frodo640>, sk_embeds_pk::<Frodo640>,
        keys_are_independent::<Frodo976>, encaps_is_randomized::<Frodo976>, sk_embeds_pk::<Frodo976>,
        keys_are_independent::<Frodo1344>, encaps_is_randomized::<Frodo1344>, sk_embeds_pk::<Frodo1344>,
    ] {
        f("frodo")?;
    }
    Ok(())
}

#[test]
fn iterate_frodo640() -> Result<(), FrodoKemKeygenError> {
    iterate("Frodo640", iters(100), |name| {
        roundtrip::<Frodo640>(name)?;
        corrupted_ciphertext::<Frodo640>(name)?;
        corrupt_region::<Frodo640>(name, "ct_1", 0)?;
        corrupt_region::<Frodo640>(name, "ct_2", Frodo640::CT1_LEN)?;
        corrupt_region::<Frodo640>(name, "salt", Frodo640::CT1_LEN + Frodo640::CT2_LEN)?;
        foreign_sk_rejected::<Frodo640>(name)?;
        tampered_sk_rejection_secret_is_inert::<Frodo640>(name)?;
        tampered_sk_pk_region_triggers_rejection::<Frodo640>(name)?;
        Ok(())
    })
}

#[test]
fn iterate_frodo976() -> Result<(), FrodoKemKeygenError> {
    iterate("Frodo976", iters(100), |name| {
        roundtrip::<Frodo976>(name)?;
        corrupted_ciphertext::<Frodo976>(name)?;
        corrupt_region::<Frodo976>(name, "ct_1", 0)?;
        corrupt_region::<Frodo976>(name, "ct_2", Frodo976::CT1_LEN)?;
        corrupt_region::<Frodo976>(name, "salt", Frodo976::CT1_LEN + Frodo976::CT2_LEN)?;
        foreign_sk_rejected::<Frodo976>(name)?;
        tampered_sk_rejection_secret_is_inert::<Frodo976>(name)?;
        tampered_sk_pk_region_triggers_rejection::<Frodo976>(name)?;
        Ok(())
    })
}

#[test]
fn iterate_frodo1344() -> Result<(), FrodoKemKeygenError> {
    iterate("Frodo1344", iters(100), |name| {
        roundtrip::<Frodo1344>(name)?;
        corrupted_ciphertext::<Frodo1344>(name)?;
        corrupt_region::<Frodo1344>(name, "ct_1", 0)?;
        corrupt_region::<Frodo1344>(name, "ct_2", Frodo1344::CT1_LEN)?;
        corrupt_region::<Frodo1344>(name, "salt", Frodo1344::CT1_LEN + Frodo1344::CT2_LEN)?;
        foreign_sk_rejected::<Frodo1344>(name)?;
        tampered_sk_rejection_secret_is_inert::<Frodo1344>(name)?;
        tampered_sk_pk_region_triggers_rejection::<Frodo1344>(name)?;
        Ok(())
    })
}