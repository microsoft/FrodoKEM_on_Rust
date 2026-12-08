//! Minimal AES-256 CTR-DRBG compatible with the NIST KAT harness
use aes::Aes256;
use aes::cipher::{BlockEncrypt, KeyInit};
use aes::cipher::generic_array::GenericArray;

// AES-256 CTR-DRBG with 48-byte seed
pub struct AesCtrDrbg {
    key: [u8; 32],
    v: [u8; 16],
}

impl AesCtrDrbg {
    pub fn new(seed48: &[u8]) -> Self {
        assert_eq!(seed48.len(), 48, "KAT seed must be 48 bytes");
        let mut s = Self { key: [0u8; 32], v: [0u8; 16] };
        s.update(Some(seed48.try_into().unwrap()));
        s
    }

    fn inc(v: &mut [u8; 16]) {
        for i in (0..16).rev() { v[i] = v[i].wrapping_add(1); if v[i] != 0 { break; } }
    }
    fn enc(key: &[u8; 32], block: &mut [u8; 16]) {
        let c = Aes256::new(GenericArray::from_slice(key));
        let mut b = GenericArray::clone_from_slice(block);
        c.encrypt_block(&mut b);
        block.copy_from_slice(&b);
    }
    fn update(&mut self, provided: Option<&[u8; 48]>) {
        let mut temp = [0u8; 48];
        for i in 0..3 {
            Self::inc(&mut self.v);
            let mut blk = self.v;
            Self::enc(&self.key, &mut blk);
            temp[i*16..(i+1)*16].copy_from_slice(&blk);
        }
        if let Some(pd) = provided {
            for (t, p) in temp.iter_mut().zip(pd.iter()) { *t ^= *p; }
        }
        self.key.copy_from_slice(&temp[..32]);
        self.v.copy_from_slice(&temp[32..]);
    }
    pub fn generate(&mut self, out: &mut [u8]) {
        let mut off = 0usize;
        while off < out.len() {
            Self::inc(&mut self.v);
            let mut blk = self.v;
            Self::enc(&self.key, &mut blk);
            let n = (out.len() - off).min(16);
            out[off..off+n].copy_from_slice(&blk[..n]);
            off += n;
        }
        self.update(None);
    }
}
