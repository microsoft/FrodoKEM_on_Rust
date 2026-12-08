//! Implementation of random_bytes
//! Randomness source:
//!     - In production: OS RNG via getrandom().
//!     - In tests: thread-local override installed by the test harness.
//! 
//! Two variants:
//!     - random_random: allocate and return `len` random bytes.
//!     - fill_random: fill an existing buffer with random bytes (no allocation).

pub fn random_bytes(len: usize) -> Vec<u8> {
    let mut v = vec![0u8; len];

    if test_hook::try_call(&mut v).is_some() {
        return v;
    }
    getrandom::fill(&mut v).expect("OS RNG failed");
    v
}

// Fill an existing buffer with random bytes (no allocation).
// Prefer this in performance-sensitive code to avoid temporary allocations.
pub fn fill_random(out: &mut [u8]) {
    if test_hook::try_call(out).is_some() {
        return;
    }
    getrandom::fill(out).expect("OS RNG failed");
}

// ---- Test override (KAT) ----
mod test_hook {
    use std::cell::RefCell;

    thread_local! {
        static OVERRIDE: RefCell<Option<Box<dyn FnMut(&mut [u8])>>> = RefCell::new(None);
    }

    pub fn with_test_rng<F, R>(f_rng: impl FnMut(&mut [u8]) + 'static, f: F) -> R
    where
        F: FnOnce() -> R,
    {
        OVERRIDE.with(|slot| *slot.borrow_mut() = Some(Box::new(f_rng)));
        let out = f();
        OVERRIDE.with(|slot| *slot.borrow_mut() = None);
        out
    }

    pub fn try_call(out: &mut [u8]) -> Option<()> {
        OVERRIDE.with(|slot| {
            if let Some(h) = slot.borrow_mut().as_mut() {
                h(out);
                Some(())
            } else {
                None
            }
        })
    }
}

pub use test_hook::with_test_rng;
