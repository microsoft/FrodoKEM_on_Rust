use sha3::{Shake128, Shake256};
use sha3::digest::{Update, ExtendableOutput, XofReader};

pub fn shake128(shake_output: &mut [u8], shake_input: &[u8]) {
    let mut hasher = Shake128::default();
    hasher.update(shake_input);
    let mut reader = hasher.finalize_xof();
    reader.read(shake_output);
}

pub fn shake256(shake_output: &mut [u8], shake_input: &[u8]) {
    let mut hasher = Shake256::default();
    hasher.update(shake_input);
    let mut reader = hasher.finalize_xof();
    reader.read(shake_output);
}