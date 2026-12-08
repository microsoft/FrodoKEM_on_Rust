//! KAT parser + validator, compatible with the NIST KAT harness
//! KAT files available at `tests/KAT/*.rsp`.

mod rng;                         // <-- integrates DRBG in tests/rng.rs
use rng::AesCtrDrbg;

use hex::FromHex;
use regex::Regex;
use std::{fs, path::{Path, PathBuf}};

use frodokem::random::with_test_rng;
use frodokem::frodokem::{frodokem_keygen, frodokem_encaps, frodokem_decaps, 
                         FrodoKemKeygenError, Frodo640, Frodo976, Frodo1344};

#[derive(Debug)]
struct KatCase {
    seed: Vec<u8>,
    pk: Vec<u8>,
    sk: Vec<u8>,
    ct: Vec<u8>,
    ss: Vec<u8>
}

fn parse_rsp(path: &Path) -> Vec<KatCase> {
    let raw = fs::read_to_string(path).expect("read .rsp");
    let mut text = raw.replace("\r\n", "\n").to_lowercase();

    for key in ["count =", "seed =", "pk =", "sk =", "ct =", "ss ="] {
        let needle = key;
        let repl = format!("\n{key}");
        text = text.replace(needle, &repl);
    }

    let r_count = Regex::new(r"(?m)^count\s*=\s*(\d+)\s*$").unwrap();
    let r_seed  = Regex::new(r"(?m)^seed\s*=\s*([0-9a-f]+)\s*$").unwrap();
    let r_pk    = Regex::new(r"(?m)^pk\s*=\s*([0-9a-f]+)\s*$").unwrap();
    let r_sk    = Regex::new(r"(?m)^sk\s*=\s*([0-9a-f]+)\s*$").unwrap();
    let r_ct    = Regex::new(r"(?m)^ct\s*=\s*([0-9a-f]+)\s*$").unwrap();
    let r_ss    = Regex::new(r"(?m)^ss\s*=\s*([0-9a-f]+)\s*$").unwrap();

    let mut bounds = Vec::new();
    for m in r_count.find_iter(&text) {
        bounds.push(m.start());
    }
    bounds.push(text.len());

    let mut out = Vec::new();
    for w in bounds.windows(2) {
        let chunk = &text[w[0]..w[1]];
        let seed = r_seed.captures(chunk).map(|c| Vec::from_hex(&c[1]).unwrap());
        let pk   = r_pk.captures(chunk).map(|c| Vec::from_hex(&c[1]).unwrap());
        let sk   = r_sk.captures(chunk).map(|c| Vec::from_hex(&c[1]).unwrap());
        let ct   = r_ct.captures(chunk).map(|c| Vec::from_hex(&c[1]).unwrap());
        let ss   = r_ss.captures(chunk).map(|c| Vec::from_hex(&c[1]).unwrap());

        if let (Some(seed), Some(pk), Some(sk), Some(ct), Some(ss)) = (seed, pk, sk, ct, ss) {
            out.push(KatCase {
                seed,
                pk,
                sk,
                ct,
                ss
            });
        }
    }
    out
}

fn kat_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.push("tests");
    dir.push("KAT");
    dir
}

fn run_kat_for<P: frodokem::frodokem::Params>(kat_filename: &str)
    -> Result<(), FrodoKemKeygenError>
{
    let mut pk = vec![0u8; P::PK_LEN];
    let mut sk = vec![0u8; P::SK_LEN];
    let mut ct = vec![0u8; P::CT_LEN];
    let mut ss = vec![0u8; P::SS_LEN];
    let mut path = kat_root();
    path.push(kat_filename);
    let cases = parse_rsp(&path);
    assert!(!cases.is_empty(), "No cases parsed from {}", path.display());

    for (i, c) in cases.iter().enumerate() {
        assert_eq!(c.seed.len(), 48, "KAT seed must be 48 bytes in {}", path.display());

        with_kat_seed(c.seed.clone(), || -> Result<(), FrodoKemKeygenError> {
            frodokem_keygen::<P>(&mut pk, &mut sk)?;
            assert_eq!(pk, c.pk, "pk mismatch at case #{i} ({})", path.display());
            assert_eq!(sk, c.sk, "sk mismatch at case #{i} ({})", path.display());

            frodokem_encaps::<P>(&mut ct, &mut ss, &pk)?;
            assert_eq!(ct, c.ct, "ct mismatch at case #{i} ({})", path.display());
            assert_eq!(ss, c.ss, "ss (enc) mismatch at case #{i} ({})", path.display());

            frodokem_decaps::<P>(&mut ss, &ct, &sk)?;
            assert_eq!(ss, c.ss, "ss (dec) mismatch at case #{i} ({})", path.display());
            Ok(())
        })?;
    }
    Ok(())
}

fn with_kat_seed<R>(seed48: Vec<u8>, f: impl FnOnce() -> R) -> R {
    use std::cell::RefCell;

    let drbg = RefCell::new(Some(AesCtrDrbg::new(&seed48)));

    with_test_rng(
        move |out: &mut [u8]| {
            let mut guard = drbg.borrow_mut();
            let d = guard.as_mut().expect("DRBG not present");
            d.generate(out);
        },
        f
    )
}

// -----------------------------------------------------------------------------
// KAT tests for all three security levels
// -----------------------------------------------------------------------------

// Frodo640
#[test]
fn frodokem_640_aes_kat_tests() -> Result<(), FrodoKemKeygenError> {
    run_kat_for::<Frodo640>("PQCkemKAT_19888.rsp")
}

// Frodo976
#[test]
fn frodokem_976_aes_kat_tests() -> Result<(), FrodoKemKeygenError> {
    run_kat_for::<Frodo976>("PQCkemKAT_31296.rsp")
}

// Frodo1344
#[test]
fn frodokem_1344_aes_kat_tests() -> Result<(), FrodoKemKeygenError> {
    run_kat_for::<Frodo1344>("PQCkemKAT_43088.rsp")
}