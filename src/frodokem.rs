//! Verified Rust implementation of FrodoKEM
//! Copyright (c) Microsoft Corporation
//! 
//! Website: https://github.com/microsoft/FrodoKEM_on_Rust
//! Released under MIT license
//! 
//! The implementation follows the IETF/ISO specification:
//! https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/
//! 
//! - All intermediate buffers storing sensitive data are zeroed
//! before returning.
//! - Inputs and outputs are stored as <u8> (“unsigned char” arrays).

// RustCrypto's AES 
use aes::Aes128;
use aes::cipher::{BlockEncrypt, KeyInit};

// RustCrypto's SHAKE
use crate::shake::{shake128, shake256};

// random_bytes
use crate::random::random_bytes;

use zeroize::Zeroize;

#[inline(always)]
fn cipher(s: &[u8]) -> Aes128 {
    Aes128::new(s.into())
}

// This indirection lets verification axiomatize AES block encryption.
#[inline(always)]
fn cipher_encrypt_block(cipher: &Aes128, block: &mut [u8; 16]) {
    cipher.encrypt_block(block.into());
}

#[derive(Debug)]
// Keygen's error list
pub enum FrodoKemKeygenError {
    // Caller-provided public_key had the wrong length
    WrongPublicKeyLen { got: usize, expected: usize },
    // Caller-provided secret_key had the wrong length
    WrongSecretKeyLen { got: usize, expected: usize },
    // Caller-provided ciphertext had the wrong length
    WrongCiphertextLen { got: usize, expected: usize },
    // Caller-provided shared_secret had the wrong length
    WrongSharedSecretLen { got: usize, expected: usize },
    // Internal failure (rng/shake, etc.); keep generic to not leak details
    InternalError(&'static str),
}

macro_rules! ensure_len {
    ($slice:expr, $expected:expr, $variant:ident) => {{
        let got = $slice.len();
        let expected = $expected;
        if got != expected {
            Err(FrodoKemKeygenError::$variant { got, expected })
        } else {
            Ok(())
        }
    }};
}

// -----------------------------------------------------------------------------
// Parameter trait
// -----------------------------------------------------------------------------

const NBAR: usize = 8;
const BYTES_SEED_A: usize = 16;

pub trait Params {
    // Dimensions and modulus bits
    const N: usize;
    const LOGQ: usize;

    // Security-dependent lengths 
    const BYTES_LENSEC: usize;
    const BYTES_SALT: usize;
    const BYTES_SEED_SE: usize;

    // Derived lengths and mask
    const PACKED_LEN: usize = (Self::N * NBAR * Self::LOGQ) / 8;
    const PK_LEN    : usize = BYTES_SEED_A + Self::PACKED_LEN;
    const SK_LEN    : usize = Self::BYTES_LENSEC + Self::PK_LEN + 2 * Self::N * NBAR + Self::BYTES_LENSEC;
    const CT1_LEN   : usize = Self::PACKED_LEN;
    const CT2_LEN   : usize = (NBAR * NBAR * Self::LOGQ) / 8;
    const CT_LEN    : usize = Self::CT1_LEN + Self::CT2_LEN + Self::BYTES_SALT;
    const SS_LEN    : usize = Self::BYTES_LENSEC;
    const QMASK : u16 = ((1u32 << Self::LOGQ) - 1) as u16;

    // Inverse-CDF table for the error distribution χ
    const CDF_TABLE: &'static [u16];

    // Adapter for SHAKE
    fn shake(out: &mut [u8], input: &[u8]);
}

// -----------------------------------------------------------------------------
// Parameter sets
// -----------------------------------------------------------------------------
pub struct Frodo640;
impl Params for Frodo640 {
    const N: usize = 640;
    const LOGQ: usize = 15;
    const BYTES_LENSEC: usize = 16;
    const BYTES_SALT: usize = 32;
    const BYTES_SEED_SE: usize = 32;
    const CDF_TABLE: &'static [u16] = &[4643, 13363, 20579, 25843, 29227, 31145, 32103, 
                                        32525, 32689, 32745, 32762, 32766, 32767];
    fn shake(out: &mut [u8], input: &[u8]) { shake128(out, input) }
}

pub struct Frodo976;
impl Params for Frodo976 {
    const N: usize = 976;
    const LOGQ: usize = 16;
    const BYTES_LENSEC: usize = 24;
    const BYTES_SALT: usize = 48;
    const BYTES_SEED_SE: usize = 48;
    const CDF_TABLE: &'static [u16] = &[5638, 15915, 23689, 28571, 31116,
                                        32217, 32613, 32731, 32760, 32766, 32767];
    fn shake(out: &mut [u8], input: &[u8]) { shake256(out, input) }
}

pub struct Frodo1344;
impl Params for Frodo1344 {
    const N: usize = 1344;
    const LOGQ: usize = 16;
    const BYTES_LENSEC: usize = 32;
    const BYTES_SALT: usize = 64;
    const BYTES_SEED_SE: usize = 64;
    const CDF_TABLE: &'static [u16] = &[9142, 23462, 30338, 32361, 32725, 32765, 32767];
    fn shake(out: &mut [u8], input: &[u8]) { shake256(out, input) }
}

/// Convert `src` (little-endian byte pairs) into `dst[i]` u16s
#[inline]
pub fn bytes_to_u16_le_into(dst: &mut [u16], src: &[u8]) {
    debug_assert_eq!(src.len(), 2 * dst.len());
    for i in 0..dst.len() {
        dst[i] = u16::from_le_bytes([src[2 * i], src[2 * i + 1]]);
    }
}

/// Convert `src` u16s into `dst` little-endian byte pairs
#[inline]
pub fn u16_to_bytes_le_into(dst: &mut [u8], src: &[u16]) {
    debug_assert_eq!(dst.len(), 2 * src.len());
    for i in 0..src.len() {
        let b = src[i].to_le_bytes();
        dst[2 * i]     = b[0];
        dst[2 * i + 1] = b[1];
    }
}

/// Error sampler
/// A stream of n 16-bit pseudorandom values are passed in `buf`, where n is the size of `buf`.
/// Fills vector `buf` (in-place) with n samples from the noise distribution.
/// The distribution is specified by its CDF.
fn sample_z<P: Params>(word: u16) -> u16 {
    let sign: u16 = word & 0x0001;    // The least significant bit is the sign
    let prnd: u16 = word >> 1;        // Drop the sign

    let mut sample: u16 = 0;

    // Constant-time inverse-CDF: count how many thresholds are < prnd.
    // (cdf - prnd) >> 15 == 1 iff prnd > cdf, else 0.
    for &cdf in &P::CDF_TABLE[..P::CDF_TABLE.len() - 1] {
        sample = sample.wrapping_add((cdf.wrapping_sub(prnd)) >> 15);
    }

    // Constant-time sign application:
    //  sign=0 -> sample
    //  sign=1 -> -sample
    ((0u16.wrapping_sub(sign)) ^ sample).wrapping_add(sign)
}

pub fn frodo_sample_n<P: Params>(buf: &mut [u16]) {
    for i in 0..buf.len() {
        buf[i] = sample_z::<P>(buf[i]);
    }
}

/// Matrix multiply-add A*S + E (used in keygen)
/// AES variant: matrix A is generated from `seed_a` using AES128.
/// Computes out = A*S + E, with A expanded row-wise from seed_a and computing 4 rows at a time.
/// Inputs are seed_a, S, and E (passed in `out`), the resulting matrix is written in `out` (u16 coefficients).
pub fn frodo_mul_add_as_plus_e<P: Params>(out: &mut [u16], s: &[u16], seed_a: &[u8]) {
    debug_assert_eq!(out.len(), P::N * NBAR);
    debug_assert_eq!(s.len(), P::N * NBAR);
    debug_assert_eq!(seed_a.len(), 16);

    const STRIPE: usize = 8;  // Number of u16s per AES block
    const ROWS: usize = 4;    // Number of rows processed at once; tweakable for performance (1,2,4,8,16)
    assert!(P::N % ROWS == 0);

    // AES "key schedule"
    let cipher = cipher(seed_a);

    // Buffers for rows of A for each tile  
    let mut a_row = vec![0u16; ROWS * P::N]; 

    // Computation tiled to process a few rows at a time
    for i in (0..P::N).step_by(ROWS) {

        // Generate a few rows of A using AES
        for r in 0..ROWS {
            for j in (0..P::N).step_by(STRIPE) {
                // Build the 16-byte AES input block directly: (i+r, j, 0, …)
                // packed as two little-endian u16s in bytes [0..4]
                let mut block: [u8; 16] = [0; 16];
                let row_bytes = ((i + r) as u16).to_le_bytes();
                let j_bytes   = (j as u16).to_le_bytes();
                block[0] = row_bytes[0];
                block[1] = row_bytes[1];
                block[2] = j_bytes[0];
                block[3] = j_bytes[1];

                cipher_encrypt_block(&cipher, &mut block);

                for k in 0..STRIPE {
                    a_row[r * P::N + j + k] =
                        u16::from_le_bytes([block[2 * k], block[2 * k + 1]]);
                }
            }
        }
                
        // Multiply rows by S and add to `out` (E)
        let r0 = &a_row[0 * P::N..1 * P::N];
        let r1 = &a_row[1 * P::N..2 * P::N];
        let r2 = &a_row[2 * P::N..3 * P::N];
        let r3 = &a_row[3 * P::N..4 * P::N];
        for k in 0..NBAR {
            let s_k = &s[k * P::N..(k + 1) * P::N];
            let mut a0: u16 = 0;
            let mut a1: u16 = 0;
            let mut a2: u16 = 0;
            let mut a3: u16 = 0;
            for j in 0..P::N {
                let sj = s_k[j];
                a0 = a0.wrapping_add(r0[j].wrapping_mul(sj));
                a1 = a1.wrapping_add(r1[j].wrapping_mul(sj));
                a2 = a2.wrapping_add(r2[j].wrapping_mul(sj));
                a3 = a3.wrapping_add(r3[j].wrapping_mul(sj));
            }
            out[(i + 0) * NBAR + k] = out[(i + 0) * NBAR + k].wrapping_add(a0);
            out[(i + 1) * NBAR + k] = out[(i + 1) * NBAR + k].wrapping_add(a1);
            out[(i + 2) * NBAR + k] = out[(i + 2) * NBAR + k].wrapping_add(a2);
            out[(i + 3) * NBAR + k] = out[(i + 3) * NBAR + k].wrapping_add(a3);
        }
    }
    // Coefficients are left in Z_16, frodo_pack() takes care of any final reduction to Z_q  
    // No need to zeroize cipher or a_row because A is public                  
}

/// Matrix multiply-add S*A + E
/// AES variant: matrix A is generated from `seed_a` using AES128.
/// Computes out = S*A + E, with A expanded column-wise from seed_a.
/// Inputs are seed_a, S, and E (passed in `out`), the resulting matrix is written in `out` (u16 coefficients).
pub fn frodo_mul_add_sa_plus_e<P: Params>(out: &mut [u16], s: &[u16], seed_a: &[u8]) {
    debug_assert_eq!(out.len(), P::N * NBAR);
    debug_assert_eq!(s.len(), P::N * NBAR);

    // AES "key schedule"
    let cipher = cipher(seed_a);
 
    const STRIPE: usize = 8;  // Picking 4 or 16 also works

    let mut a = vec![0u16; STRIPE * P::N];
    
    // Start matrix multiplication
    for i in (0..P::N).step_by(STRIPE) {
        // AES-ECB for the whole stripe, encrypt 8 blocks at a time for better pipelining
        for q in 0..STRIPE {
            for j in (0..P::N).step_by(STRIPE) {
                // Build the 16-byte AES input block directly
                let mut block: [u8; 16] = [0; 16];
                let row_bytes = ((i + q) as u16).to_le_bytes();
                let j_bytes   = (j as u16).to_le_bytes();
                block[0] = row_bytes[0];
                block[1] = row_bytes[1];
                block[2] = j_bytes[0];
                block[3] = j_bytes[1];
                
                cipher_encrypt_block(&cipher, &mut block);

                let idx = q * P::N + j;
                for k in 0..STRIPE {
                    a[idx + k] = u16::from_le_bytes([block[2 * k], block[2 * k + 1]]);
                }
            }
        }

        for jn in (0..NBAR * P::N).step_by(P::N) {
            let s_ji = &s[jn + i .. jn + i + STRIPE];

            for q in 0..P::N {
                let mut sum : u16 = out[jn + q];
                for p in 0..STRIPE {
                    sum = sum.wrapping_add(s_ji[p].wrapping_mul(a[p * P::N + q]));
                }
                out[jn + q] = sum;
            }
        }
    }
}

/// Matrix multiply-add S*B + E
/// Inputs are S and E (passed in `out`), the resulting matrix is written in `out` (u16 coefficients).
fn frodo_mul_add_sb_plus_e<P: Params>(out: &mut [u16], s: &[u16], b: &[u16]) {
    debug_assert_eq!(s.len(), P::N * NBAR);
    debug_assert_eq!(b.len(), P::N * NBAR);
    debug_assert_eq!(out.len(), NBAR * NBAR);
    
    for k in 0..NBAR {
        for i in 0..NBAR {
            let idx = k * NBAR + i;

            for j in 0..P::N {
                let sp_kj = s[k * P::N + j];
                let b_ji  = b[j * NBAR + i];
                out[idx] = out[idx].wrapping_add(sp_kj.wrapping_mul(b_ji));
            }
        }
    }
    // Coefficients are left in Z_16, final reduction to Z_q is left to frodo_pack() or done explicitly
    // during decapsulation
}

/// Matrix multiply-add B*S
/// Inputs are B and S, the resulting matrix is written in `out` (u16 coefficients).
fn frodo_mul_bs<P: Params>(out: &mut [u16], b: &[u16], s: &[u16]) {
    debug_assert_eq!(out.len(), NBAR * NBAR);
    debug_assert_eq!(b.len(), NBAR * P::N);
    debug_assert_eq!(s.len(), NBAR * P::N);

    for i in 0..NBAR {
        for j in 0..NBAR {
            let mut acc: i32 = 0;
            for k in 0..P::N {
                let b_ik = b[i * P::N + k] as i32;
                let s_jk = (s[j * P::N + k] as i16) as i32;
                acc = acc.wrapping_add(b_ik.wrapping_mul(s_jk));
            }
            out[i * NBAR + j] = acc as u16;
        }
    }
    // Coefficients are left in Z_16, final reduction to Z_q is left to frodo_decode()
}

// Matrix addition out = a + b (b is passed in `out`)
fn frodo_add<P: Params>(out: &mut [u16], a: &[u16]) {
    debug_assert_eq!(out.len(), a.len());

    for i in 0..out.len() {
        out[i] = a[i].wrapping_add(out[i]);
    }
    // Coefficients are left in Z_16, final reduction to Z_q is left to frodo_pack() or done explicitly
    // during decapsulation
}

// Matrix subtraction out = a - b (b is passed in `out`)
fn frodo_sub<P: Params>(out: &mut [u16], a: &[u16]) {
    debug_assert_eq!(out.len(), a.len());

    for i in 0..out.len() {
        out[i] = a[i].wrapping_sub(out[i]);
    }
    // Coefficients are left in Z_16, final reduction to Z_q is left to frodo_decode()
}

fn reverse_low_bits(mut x: u16, d: u8) -> u16 {
    let mut y = 0u16;
    for _ in 0..d {
        y = (y << 1) | (x & 1);
        x >>= 1;
    }
    y
}

// this is just x.reverse_bits() 
fn reverse_byte_bits(mut x: u8) -> u8 {
    let mut y = 0u8;
    for _ in 0..8 {
        y = (y << 1) | (x & 1);
        x >>= 1;
    }
    y
}

/// Matrix packing
/// Packs `input` (u16 coefficients, each using the lowest `LOGQ` bits) into byte array `out`.
fn frodo_pack<P: Params>(out: &mut [u8], input: &[u16]) {
    assert!(input.len() == P::N * NBAR || input.len() == NBAR * NBAR);
    assert_eq!(out.len(), (input.len() * P::LOGQ) / 8);

    let d = P::LOGQ as u8;
    let mut buffer: u32 = 0;
    let mut bits: u8 = 0;
    let mut in_idx: usize = 0;

    for out_idx in 0..out.len() {
        while bits < 8 {
            let v = reverse_low_bits(input[in_idx], d) as u32;
            buffer |= v << bits;
            bits += d;
            in_idx += 1;
        }
        out[out_idx] = reverse_byte_bits((buffer & 0xFF) as u8);
        buffer >>= 8;
        bits -= 8;
    }
    debug_assert_eq!(in_idx, input.len());
    debug_assert_eq!(bits, 0);
}

/// Matrix unpacking
/// Unpacks byte array `input` into n1 x n2 matrix (u16 coefficients, each `LOGQ` bits long).
fn frodo_unpack<P: Params>(out: &mut [u16], input: &[u8]) {
    let d = P::LOGQ as u8;
    let mut buffer: u32 = 0;
    let mut bits: u8 = 0;
    let mut in_idx: usize = 0;

    for out_idx in 0..out.len() {
        while bits < d {
            let b = reverse_byte_bits(input[in_idx]);
            buffer |= (b as u32) << bits;
            in_idx += 1;
            bits += 8;
        }
        let v = (buffer & ((1u32 << d) - 1)) as u16;
        buffer >>= d;
        bits -= d;
        out[out_idx] = reverse_low_bits(v, d);
    }
    debug_assert_eq!(in_idx, input.len());
    debug_assert_eq!(bits, 0);
}

/// Matrix encoding
/// Encodes B * NBAR * NBAR bits as NBAR^2 matrix coefficients
fn frodo_encode<P: Params>(out: &mut [u16], in_bits: &[u8]) {
    debug_assert_eq!(in_bits.len(), P::BYTES_LENSEC);
    debug_assert_eq!(out.len(), NBAR * NBAR);

    let b = (8 * P::BYTES_LENSEC) / (NBAR * NBAR);  // 2, 3, or 4 bits per coefficient
    let mask = (1u64 << b) - 1;
    let shift = P::LOGQ - b;
    let mut in_index = 0usize;
    
    // Each iteration encodes 2*b bytes into 16 coefficients
    for i in (0..(NBAR * NBAR)).step_by(16) {
        let mut bytes = [0u8; 8];
        bytes[..2 * b].copy_from_slice(&in_bits[in_index..in_index + 2 * b]);
        let mut word = u64::from_le_bytes(bytes);
        in_index += 2 * b;
        
        for j in 0..16 {
            let piece = (word & mask) as u16;
            out[i + j] = piece << shift;
            word >>= b;
        }
    }
}

/// Matrix decoding
/// Converts NBAR^2 matrix coefficients to B * NBAR * NBAR bits
fn frodo_decode<P: Params>(out: &mut [u8], m: &[u16]) {
    debug_assert_eq!(m.len(), NBAR * NBAR);
    debug_assert_eq!(out.len(), P::BYTES_LENSEC);

    let b = (8 * P::BYTES_LENSEC) / (NBAR * NBAR);  // 2, 3, or 4 bits per coefficient
    let mask = (1u16 << b) - 1;
    let rounding = 1u16 << (P::LOGQ - b - 1);
    let shift = P::LOGQ - b;
    let mut out_index = 0usize;
    
    // Each iteration decodes 16 coefficients into 2*b bytes
    for i in (0..(NBAR * NBAR)).step_by(16) {
        let mut word = 0u64;
        for j in 0..16 {
            let x = m[i + j] & P::QMASK;
            let extracted = (x.wrapping_add(rounding) >> shift) & mask;
            word |= (extracted as u64) << (b * j);
        }
        let bytes = word.to_le_bytes();
        out[out_index..out_index + 2 * b].copy_from_slice(&bytes[..2 * b]);
        out_index += 2 * b;
    }
}

/// Constant-time equality mask
/// Returns 0xFF if the byte arrays are equal, else 0x00
fn ct_equal_u16(a: &[u16], b: &[u16]) -> u8 {
    debug_assert_eq!(a.len(), b.len());
    let mut diff: u16 = 0;
    for i in 0..a.len() {
        diff |= a[i] ^ b[i];
    }
    // Map diff==0 -> 0xFF, diff!=0 -> 0x00 in constant time
    // If diff == 0, (diff - 1) underflows => high byte becomes 0xFF
    let m = (((diff as u32).wrapping_sub(1)) >> 16) as u8;
    m
}

/// Constant-time select
/// dst[i] = mask? a[i] : b[i], where mask is 0xFF or 0x00.
fn ct_select_bytes(dst: &mut [u8], a: &[u8], b: &[u8], mask: u8) {
    debug_assert_eq!(dst.len(), a.len());
    debug_assert_eq!(dst.len(), b.len());
    let nmask = !mask;
    for i in 0..dst.len() {
        dst[i] = (a[i] & mask) | (b[i] & nmask);
    }
}

/// Convert a byte slice (little-endian pairs) into a freshly allocated Vec<u16>
fn bytes_to_u16_le(src: &[u8]) -> Vec<u16> {
    debug_assert!(src.len() % 2 == 0);
    let n = src.len() / 2;
    let mut dst = vec![0u16; n];
    bytes_to_u16_le_into(&mut dst, src);
    dst
}

#[inline]
fn shake_pkh_msg_salt<P: Params>(out: &mut [u8], pkh: &[u8], msg: &[u8], salt: &[u8]) {
    debug_assert_eq!(pkh.len(), P::BYTES_LENSEC);
    debug_assert_eq!(msg.len(), P::BYTES_LENSEC);
    debug_assert_eq!(salt.len(), P::BYTES_SALT);
    let mut input = vec![0u8; 2 * P::BYTES_LENSEC + P::BYTES_SALT];
    input[..P::BYTES_LENSEC].copy_from_slice(pkh);
    input[P::BYTES_LENSEC..2 * P::BYTES_LENSEC].copy_from_slice(msg);
    input[2 * P::BYTES_LENSEC..].copy_from_slice(salt);
    P::shake(out, &input);
    input.zeroize();
}

#[inline]
fn shake_and_sample<P: Params>(t: &mut [u16], seed: &[u8], prefix: u8) {
    debug_assert_eq!(seed.len(), P::BYTES_SEED_SE);
    let mut input = vec![0u8; 1 + P::BYTES_SEED_SE];
    input[0] = prefix;
    input[1..].copy_from_slice(seed);
    // SHAKE into a fresh byte buffer of length `2 * t.len()` and then
    // re-parse each pair as a little-endian u16    
    let mut t_bytes = vec![0u8; 2 * t.len()];
    P::shake(&mut t_bytes, &input);
    bytes_to_u16_le_into(t, &t_bytes);
    frodo_sample_n::<P>(t);
    input.zeroize();
    t_bytes.zeroize();
}

/// SHAKE over `ciphertext || tail`, where `tail` is BYTES_LENSEC; zeroizes intermediate buffer
#[inline]
fn shake_shared_secret<P: Params>(shared_secret: &mut [u8], ciphertext: &[u8], k: &[u8]) {
    debug_assert_eq!(shared_secret.len(), P::BYTES_LENSEC);
    debug_assert_eq!(ciphertext.len(), P::CT_LEN);
    debug_assert_eq!(k.len(), P::BYTES_LENSEC);
    let mut shake_ss = vec![0u8; P::CT_LEN + P::BYTES_LENSEC];
    shake_ss[..P::CT_LEN].copy_from_slice(ciphertext);
    shake_ss[P::CT_LEN..].copy_from_slice(k);
    P::shake(shared_secret, &shake_ss);
    shake_ss.zeroize();
}

/// FrodoKEM's key generation:
/// 1) Draw BYTES_LENSEC + BYTES_SEED_SE + BYTES_SEED_A random bytes.
///    Split into randomness_s, randomness_seedSE, randomness_z.
/// 2) pk_seedA = SHAKE(randomness_z) -> BYTES_SEED_A (u8).
/// 3) Generate matrix A = Gen(pk_seedA)
///    This step is done internally in step 7.
/// 4) T = SHAKE( 0x5F || randomness_seedSE ) ->
///        2*N*NBAR*sizeof(u16) bytes.
/// 5) frodo_sample_n(T[0..]) -> S (u16, 2*N*NBAR bytes)
/// 6) frodo_sample_n(T[1..]) -> E (u16, 2*N*NBAR bytes)
/// 7) B = frodo_mul_add_as_plus_e(pk_seedA, S, E) (u16, same length)
/// 8) pk_b = frodo_pack(B) -> (FRODOKEM_PUBLICKEYBYTES - BYTES_SEED_A) bytes
/// 9) pkh  = SHAKE(pk_seedA || pk_b) -> BYTES_LENSEC bytes
/// 10) public_key = pk_seedA || pk_b
///     secret_key = randomness_s || pk_seedA || pk_b || S(bytes) || pkh
/// (*) Wipe temporaries containing sensitive data.
///
/// Outputs: `public_key`, `secret_key` as <u8>.
fn keygen_internal<P: Params>(public_key: &mut [u8], secret_key: &mut [u8], rnd: &[u8]) {
    debug_assert_eq!(public_key.len(), P::PK_LEN);
    debug_assert_eq!(secret_key.len(), P::SK_LEN);
    debug_assert_eq!(rnd.len(), P::BYTES_LENSEC + P::BYTES_SEED_SE + BYTES_SEED_A);

    // Split output public_key = pk_seedA || pk_b 
    // and secret key = randomness_s || pk_seedA || pk_b || S(bytes) || pkh 
    let (seed_a, pk_b) = public_key.split_at_mut(BYTES_SEED_A);
    let (sk_randomness, rest) = secret_key.split_at_mut(P::BYTES_LENSEC);
    let (sk_public, rest) = rest.split_at_mut(P::PK_LEN);
    let (sk_bytes, pkh) = rest.split_at_mut(2 * P::N * NBAR);

    // --- 1) Split input randomness into s, seed_se, and z ---
    let (randomness_s, rest) = rnd.split_at(P::BYTES_LENSEC);
    let (seed_se, randomness_a) = rest.split_at(P::BYTES_SEED_SE);
    sk_randomness.copy_from_slice(randomness_s);

    // --- 2) pk_seedA = SHAKE(randomness_a) ---
    P::shake(seed_a, randomness_a);

    // --- 4) T = SHAKE(0x5F || randomness_seedSE); 5) and 6) sample S,E ---
    let mut t = vec![0u16; 2 * P::N * NBAR];
    shake_and_sample::<P>(&mut t, seed_se, 0x5F);
    let (s, e) = t.split_at_mut(P::N * NBAR);

    // --- 7) B = A*S + E (result stored in `e`). Internally, 3) generate A from pk_seedA ---
    frodo_mul_add_as_plus_e::<P>(e, s, seed_a);

    // --- 8) pk_b = pack(B) ---
    frodo_pack::<P>(pk_b, e);

    // --- 9) pkh = SHAKE(pk_seedA || pk_b), and finish setting public_key = pk_seedA || pk_b --- 
    P::shake(pkh, public_key);

    // --- 10) Finish setting secret_key = randomness_s || pk_seedA || pk_b || S(bytes) || pkh --- 
    sk_public.copy_from_slice(&public_key);
    u16_to_bytes_le_into(sk_bytes, s);

    t.zeroize();
}

pub fn frodokem_keygen<P: Params>(public_key: &mut [u8], secret_key: &mut [u8])
    -> Result<(), FrodoKemKeygenError> {
    ensure_len!(public_key, P::PK_LEN, WrongPublicKeyLen)?;
    ensure_len!(secret_key, P::SK_LEN, WrongSecretKeyLen)?;

    // --- 1) Draw combined randomness ---
    let mut rnd = random_bytes(P::BYTES_LENSEC + P::BYTES_SEED_SE + BYTES_SEED_A);

    keygen_internal::<P>(public_key, secret_key, &mut rnd);
    rnd.zeroize();
    Ok(())
}

/// FrodoKEM's encapsulation:
/// 1) Draw BYTES_LENSEC + BYTES_SALT random bytes.
///    Split into u and salt.
/// 2) pkh  = SHAKE(pk) -> BYTES_LENSEC bytes
/// 3) seedSE || k = SHAKE(pkh || u || salt) -> BYTES_SEED_SE + BYTES_LENSEC bytes
/// 4) T = SHAKE(0x96 || seedSE) -> 2 * (2 * NBAR * N + NBAR^2) bytes
/// 5) frodo_sample_n(T[0..]) -> Sp (u16, 2*N*NBAR bytes)
/// 6) frodo_sample_n(T[1..]) -> Ep (u16, 2*N*NBAR bytes)
/// 7) Generate matrix A = Gen(pk_seedA)
///    This step is done internally in step 8.
/// 8) Bp = frodo_mul_add_sa_plus_e(pk_seedA, Sp, Ep) (u16, same length)
/// 9) ct_1 = frodo_pack(Bp) -> N*LOGQ bytes
/// 10) frodo_sample_n(T[2..]) -> Epp (u16, 2*NBAR*NBAR bytes)
/// 11) B = frodo_unpack(pk_b) -> (u16, 2*N*NBAR bytes)
/// 12) V = frodo_mul_add_sb_plus_e(Sp, B, Epp) (u16, 2*NBAR*NBAR bytes)
/// 13) C = frodo_add(ut, V) (u16, same length),
///     where ut is computed as ut = frodo_encode(u) -> NBAR*LOGQ bytes 
/// 14) ct_2 = frodo_pack(C) -> NBAR*LOGQ bytes
/// 15) shared_secret = SHAKE(ct_1 || ct_2 || salt || k) -> BYTES_LENSEC bytes
/// 16) ciphertext = ct_1 || ct_2 || salt
/// 
/// (*) Wipe temporaries containing sensitive data.
/// Input:   `public_key` as <u8>.
/// Outputs: `ciphertext`, `shared_secret` as <u8>.
fn encaps_internal<P: Params>(ciphertext: &mut [u8], shared_secret: &mut [u8], public_key: &[u8], rnd: &[u8]) {
    debug_assert_eq!(ciphertext.len(), P::CT_LEN);
    debug_assert_eq!(shared_secret.len(), P::SS_LEN);
    debug_assert_eq!(public_key.len(), P::PK_LEN);
    debug_assert_eq!(rnd.len(), P::BYTES_LENSEC + P::BYTES_SALT);

    // Split public key input pk = seedA || pk_b 
    let (seed_a, pk_b) = public_key.split_at(BYTES_SEED_A); 

    // Split ciphertext output ct = ct_1 || ct_2 || salt 
    let (ct_1, rest) = ciphertext.split_at_mut(P::CT1_LEN);
    let (ct_2, salt0) = rest.split_at_mut(P::CT2_LEN);

    // --- 1) Split input randomness into u and salt ---
    let (u, salt) = rnd.split_at(P::BYTES_LENSEC);

    // --- 2) pkh = SHAKE(pk) ---
    let mut pkh = vec![0u8; P::BYTES_LENSEC];
    P::shake(&mut pkh, public_key);
    
    // --- 3) seedSE || k = SHAKE(pkh || u || salt) ---
    let mut seedse_k = vec![0u8; P::BYTES_SEED_SE + P::BYTES_LENSEC];
    shake_pkh_msg_salt::<P>(&mut seedse_k, &pkh, u, salt);
    let (seed_se, k) = seedse_k.split_at(P::BYTES_SEED_SE); 
    
    // --- 4) T = SHAKE(0x96 || seedSE) and sample ---
    let mut t = vec![0u16; P::N * NBAR + P::N * NBAR + NBAR * NBAR];
    shake_and_sample::<P>(&mut t, seed_se, 0x96);

    // --- 5), 6) and 10) Split T into Sp, Ep, Epp ---
    let (sp, rest) = t.split_at_mut(P::N * NBAR);
    let (mut ep, mut epp) = rest.split_at_mut(P::N * NBAR);

    // --- 8) Bp = Sp*A + Ep (result stored in `ep`). Internally, 7) generate A from pk_seedA ---
    frodo_mul_add_sa_plus_e::<P>(&mut ep, &sp, seed_a);

    // --- 9) ct_1 = pack(Bp) ---
    frodo_pack::<P>(ct_1, &ep);

    // --- 11) B = frodo_unpack(pk_b) ---
    let mut b_mat = vec![0u16; P::N * NBAR];
    frodo_unpack::<P>(&mut b_mat, pk_b);

    // --- 12) V = Sp*B + Epp (result stored in `epp`) ---
    frodo_mul_add_sb_plus_e::<P>(&mut epp, &sp, &b_mat);

    // --- 13) C = V + encode(u) (result stored in `epp`) ---
    let mut ut = [0u16; NBAR * NBAR];
    frodo_encode::<P>(&mut ut, u);
    frodo_add::<P>(&mut epp, &ut);

    // --- 14) ct_2 = frodo_pack(C) ---
    frodo_pack::<P>(ct_2, &epp);

    // --- 15) and 16) ciphertext = ct_1 || ct_2 || salt, and shared_secret = SHAKE(ciphertext || k) ---
    salt0.copy_from_slice(salt);
    shake_shared_secret::<P>(shared_secret, ciphertext, k);

    // Zero all temporaries with sensitive data
    seedse_k.zeroize();
    t.zeroize();
    ut.zeroize();
}

pub fn frodokem_encaps<P: Params>(ciphertext: &mut [u8], shared_secret: &mut [u8], public_key: &[u8])
    -> Result<(), FrodoKemKeygenError> {
    ensure_len!(public_key, P::PK_LEN, WrongPublicKeyLen)?;
    ensure_len!(ciphertext, P::CT_LEN, WrongCiphertextLen)?;
    ensure_len!(shared_secret, P::SS_LEN, WrongSharedSecretLen)?;

    // --- 1) Draw combined randomness ---
    let mut rnd = random_bytes(P::BYTES_LENSEC + P::BYTES_SALT);

    encaps_internal::<P>(ciphertext, shared_secret, public_key, &rnd);
    rnd.zeroize();
    Ok(())
}

/// Procedure for FrodoKEM's decapsulation:
/// 1) Bp = frodo_unpack(ct_1) -> (u16, 2*N*NBAR bytes).
/// 2) C = frodo_unpack(ct_2) -> (u16, 2*NBAR*NBAR bytes).
/// 3) M = frodo_mul_bs(Bp, S) and then
///    M = frodo_sub(C, M) (u16, 2*NBAR*NBAR bytes)
/// 4) up = frodo_decode(M) -> B*NBAR*NBAR bits
/// 5) seedSEp || kp = SHAKE(pkh || up || salt) -> BYTES_SEED_SE + BYTES_LENSEC bytes
/// 6) T = SHAKE(0x96 || seedSEp) -> 16 * (2 * NBAR * N + NBAR^2) bytes
/// 7) frodo_sample_n(T[0..]) -> Sp (u16, 2*N*NBAR bytes)
/// 8) frodo_sample_n(T[1..]) -> Ep (u16, 2*N*NBAR bytes)
/// 9) Generate matrix A = Gen(pk_seedA)
///    This step is done internally in step 10.
/// 10) Bpp = frodo_mul_add_sa_plus_e(pk_seedA, Sp, Ep) (u16, same length)
/// 11) frodo_sample_n(T[2..]) -> Epp (u16, 2*NBAR*NBAR bytes)
/// 12) B = frodo_unpack(pk_b) -> (u16, 2*N*NBAR bytes)
/// 13) V = frodo_mul_add_sb_plus_e(Sp, B, Epp) (u16, 2*NBAR*NBAR bytes)
/// 14) Cp = frodo_add(ut, V) (u16, same length),
///     where ut is computed as ut = frodo_encode(up) -> NBAR*LOGQ bytes 
/// 15) If Bp = Bpp and C = Cp then kbar = kp else kbar = s (in constant time)
/// 16) shared_secret = SHAKE(ct_1 || ct_2 || salt || kbar) -> BYTES_LENSEC bytes
/// 
/// (*) Wipe temporaries containing sensitive data.
/// Inputs: `ciphertext`, `secret_key` as <u8>.
/// Output: `shared_secret` as <u8>.
pub fn frodokem_decaps<P: Params>(shared_secret: &mut [u8], ciphertext: &[u8], secret_key: &[u8])
    -> Result<(), FrodoKemKeygenError> {

    ensure_len!(secret_key, P::SK_LEN, WrongSecretKeyLen)?;
    ensure_len!(ciphertext, P::CT_LEN, WrongCiphertextLen)?;
    ensure_len!(shared_secret, P::SS_LEN, WrongSharedSecretLen)?;

    // Split ciphertext input ct = ct_1 || ct_2 || salt ---
    let (ct_12, salt) = ciphertext.split_at(P::CT1_LEN + P::CT2_LEN);

    // Split secret key input sk = s || pk || S(bytes) || pkh
    let (s_sec, rest) = secret_key.split_at(P::BYTES_LENSEC);
    let (pk, rest) = rest.split_at(P::PK_LEN);
    let s_bytes_len = 2 * P::N * NBAR;
    let (s_bytes, pkh) = rest.split_at(s_bytes_len);

    // Split public key input pk = pk_seedA || pk_b
    let (seed_a, pk_b) = pk.split_at(BYTES_SEED_A);

    // --- 1) Bp = unpack(ct_1)  ---
    // --- 2) C = unpack(ct_2) ---
    let mut unpacked = vec![0u16; P::N * NBAR + NBAR * NBAR];
    frodo_unpack::<P>(&mut unpacked, ct_12);
    let (bp, c_mat) = unpacked.split_at(P::N * NBAR);
 
    // --- 3) M = C - Bp*S (result stored in `m_mat`) ---
    let mut s_mat = bytes_to_u16_le(s_bytes);
    let mut m_mat = [0u16; NBAR * NBAR];
    frodo_mul_bs::<P>(&mut m_mat, &bp, &s_mat);
    frodo_sub::<P>(&mut m_mat, &c_mat);

    // --- 4) up = decode(M) ---
    let mut up = vec![0u8; P::BYTES_LENSEC];
    frodo_decode::<P>(&mut up, &m_mat);
    s_mat.zeroize();
    m_mat.zeroize();

    // --- 5) seedSEp || kp = SHAKE(pkh || up || salt) ---
    let mut seedse_kp = vec![0u8; P::BYTES_SEED_SE + P::BYTES_LENSEC];
    shake_pkh_msg_salt::<P>(&mut seedse_kp, pkh, &up, salt);
    let (seed_se_p, kp) = seedse_kp.split_at(P::BYTES_SEED_SE);

    // --- 6) T = SHAKE(0x96 || seedSEp) ---
    // --- 7), 8), 11) Sample Sp, Ep, Epp ---
    let mut t = vec![0u16; P::N * NBAR + P::N * NBAR + NBAR * NBAR];
    shake_and_sample::<P>(&mut t, seed_se_p, 0x96);
    let (sp, rest) = t.split_at_mut(P::N * NBAR);
    let (mut ep, mut epp) = rest.split_at_mut(P::N * NBAR);

    // --- 10) Bpp = Sp*A + Ep  (result stored in `ep`) ---
    frodo_mul_add_sa_plus_e::<P>(&mut ep, &sp, &seed_a);

    // Normalize Bpp to LOGQ bits before comparison with Bp
    for i in 0..P::N * NBAR {
        ep[i] &= P::QMASK;
    }

    // --- 12) B = unpack(pk_b) ---
    let mut b_mat = vec![0u16; P::N * NBAR];
    frodo_unpack::<P>(&mut b_mat, pk_b);

    // --- 13) V = Sp*B + Epp (result stored in `epp`) ---
    frodo_mul_add_sb_plus_e::<P>(&mut epp, &sp, &b_mat);

    // --- 14) Cp = V + encode(up) (result stored in `epp`) ---
    let mut ut = [0u16; NBAR * NBAR];
    frodo_encode::<P>(&mut ut, &up);
    frodo_add::<P>(&mut epp, &ut);
    up.zeroize();
    ut.zeroize();

    // Normalize Cp to LOGQ bits before comparison with C
    for i in 0..NBAR * NBAR {
        epp[i] &= P::QMASK;
    }

    // --- 15) Constant-time check and select kbar ---
    let eq_bp = ct_equal_u16(&bp, &ep);      // 0xFF if Bp = Bpp equal, else 0
    let eq_c  = ct_equal_u16(&c_mat, &epp);  // 0xFF if C = Cp equal, else 0
    let mask_ok = eq_bp & eq_c;              // 0xFF iff both are equal
    let mut kbar = vec![0u8; P::BYTES_LENSEC];
    ct_select_bytes(&mut kbar, kp, s_sec, mask_ok);
    t.zeroize();

    // --- 16) shared_secret = SHAKE(ct_1 || ct_2 || salt || kbar) ---
    shake_shared_secret::<P>(shared_secret, ciphertext, &kbar);
    
    // Zero all temporaries with sensitive data
    seedse_kp.zeroize(); 
    kbar.zeroize();

    Ok(())
}