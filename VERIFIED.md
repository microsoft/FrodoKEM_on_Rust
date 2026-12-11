# Verifying our Rust implementation of FrodoKEM

This repository includes formal proofs of functional correctness and panic freedom
for the reference Rust implementation of FrodoKEM.

The Rust code is translated to [Lean](https://lean-lang.org/) using
[Aeneas](https://github.com/aeneasverif/aeneas), then verified against the
formalization of the corresponding IETF specification. The included proofs can
be independently re-checked using the Lean kernel.

This page is the entry point to understand **what is verified** vs reviewed,
tested, or assumed; **where the code, specs and proofs live** in the source
tree; and **how to reproduce** the build, extraction, and proof check.

---

## 1. Scope

- **Specification**: `lean/Spec/FrodoKEM/Spec.lean`, a direct Lean
  formalization of IETF
  [draft-longa-cfrg-frodokem-03](https://www.ietf.org/archive/id/draft-longa-cfrg-frodokem-03.txt)
  ("FrodoKEM: key encapsulation from learning with errors"),
  annotated with the draft's section and equation numbers. Sanity
  checks include Known-Answer-Test (KAT) round-trips for all six
  parameter-set / PRG combinations
  (`lean/SpecTests/FrodoKEM/TestVectors.lean`, run via
  `lake exe FrodoKEMTests`).

- **Implementation**: the `frodokem` module of the reference Rust crate
  (`src/frodokem.rs`), excluding tests. The module is generic over a
  `Params` trait with three `impl`s: `Frodo640`, `Frodo976`, `Frodo1344`.

- **Parameter sets**: FrodoKEM-640, FrodoKEM-976, FrodoKEM-1344 are the
  **Standard** (non-ephemeral) variant with **AES**-based matrix-`A`
  generation.

- **Verification**: every public function (see §3) is verified against
  the draft under the trust assumptions listed in §6.

- **Out of scope**:
  - The **SHAKE** matrix-`A` PRG variant (§6.7.2 of the draft) and the
    **Ephemeral** variant are specified but not implemented.
  - Performance, side-channel resistance, and constant-time properties.
  - Cryptographic security of FrodoKEM itself (the draft is treated as
    the trusted reference).

---

## 2. From Rust to Lean — how the proofs are organized

Using the Rust → Charon → Aeneas → Lean pipeline, all Rust code subject to
verification is mechanically translated to Lean definitions under
`lean/Code/`. The translation of every Rust function is then equipped with an
`@[step]`-tagged theorem with precise pre- and post-conditions expressed using
the Spec.

The file layout under `lean/`:

```text
lean/
├── Spec/              Standard specifications and auxiliary properties
├── SpecTests/         Specification-level test vectors
├── Code/              Rust model extracted by Aeneas
├── Axioms/            Trusted AES, SHAKE, randomness, and zeroization boundaries
└── Properties/        Rust properties and proofs
```

The FrodoKEM proof includes:

| Path | Contents |
|---|---|
| `lean/Properties/FrodoKEM/Basic.lean` + `Basic/` | Abstraction functions and auxiliary definitions and properties for constant-time helpers and little/big-endian conversions |
| `lean/Properties/FrodoKEM/Encoding/` | Pack / Unpack (§6.4), Encode / Decode of the payload matrix (§6.3), bit-reversal helpers, and `dc`-correspondence |
| `lean/Properties/FrodoKEM/Matrix/` | Matrix arithmetic over `ZMod q`: X + Y, X - Y, B·S, S·B + E, A·S + E, S·A + E |
| `lean/Properties/FrodoKEM/Sampling/` | Error-distribution sampling (§6.6) |
| `lean/Properties/FrodoKEM/Shake/` | SHA3 adaptor for randomness expansion |
| `lean/Properties/FrodoKEM/KeyGen.lean` + `Encaps.lean` + `Decaps.lean` | Top-level algorithms |

---

## 3. Verified API

The `frodokem` module exposes three public functions, all generic over
the `Params` trait. Each has a corresponding `@[step]`-tagged Lean
theorem stated directly against the draft's spec function.

| Rust function | Lean theorem | Standard reference |
|---|---|---|
| `frodokem_keygen` | `Properties.FrodoKEM.frodokem_keygen.spec` | `KeyGen` (§7.1) |
| `frodokem_encaps` | `Properties.FrodoKEM.frodokem_encaps.spec` | `Encapsulate` (§7.2) |
| `frodokem_decaps` | `Properties.FrodoKEM.frodokem_decaps.spec` | `Decapsulate` (§7.3) |

---

## 4. Main Theorems

This section summarizes the theorem for each public entry point in §3.

### 4.0. Notations

- `p : Spec.FrodoKEM.Params` gathers the specification parameters
  `⟨sl, variant, prg⟩` — a security level
  `sl ∈ {SL640, SL976, SL1344}`, a usage
  `variant ∈ {.Standard, .Ephemeral}`, and a PRG for matrix A
  `prg ∈ {.AES, .SHAKE}` (§1). In Rust, `p.Inst` yields the
  corresponding `Params` trait instance.

- `pkLen p`, `skLen p`, `ctLen p`, `ssLen p`
  yield the specified byte lengths of the public key, secret key,
  ciphertext, and shared secret.

- `Slice.toSpec` lifts a Rust `Slice U8` of known length `n` to
  the bit-vector type `𝔹 n` used in the specification.

- `RandomTape` (`lean/Properties/FrodoKEM/Basic/Conversions.lean`) models randomness
  for keygen and encaps. Because the tape is opaque, `keygen`/`encaps`
  theorems are of the form "there exists a tape such that the
  runtime output equals the spec algorithm applied to the bytes read
  off it".

### 4.1. `frodokem_keygen.spec`

`frodokem_keygen` fills the public-key and secret-key output buffers with a
fresh keypair generated from `BYTES_LENSEC + BYTES_SEED_SE + BYTES_SEED_A`
random bytes. Its theorem says that, when the two buffer lengths are correct,
it succeeds and the resulting keys match those produced by the KeyGen algorithm
applied to the bytes read off the random tape:

```text
(pk', sk') = Spec.FrodoKEM.KeyGen p s seedSE z
```

Otherwise it returns a precise length-mismatch error (`WrongPublicKeyLen` /
`WrongSecretKeyLen`) and leaves both buffers unchanged.

### 4.2. `frodokem_encaps.spec`

`frodokem_encaps` takes a public key, draws `BYTES_LENSEC + BYTES_SALT` random
bytes, and writes the resulting ciphertext and shared secret to output buffers.
Its theorem says that, when the three lengths (ciphertext, shared secret, and
public key) are correct, it succeeds and the resulting values match those
produced by the Encaps algorithm applied to that public key and the bytes read
off the random tape. Otherwise it returns a precise length-mismatch error
(`WrongPublicKeyLen` / `WrongCiphertextLen` / `WrongSharedSecretLen`) and leaves
both output buffers unchanged.

### 4.3. `frodokem_decaps.spec`

`frodokem_decaps` takes a ciphertext
and a secret key, and returns
a shared secret in an output buffer.
Like keygen and encaps, it dynamically validates all three lengths,
so it takes no length preconditions.
Its theorem says that, when the 3 lengths are correct,
it succeeds and returns the same result as the Decaps algorithm
applied to the same arguments (lifted to bitstrings).
Otherwise, it returns a precise length mismatch error
and leaves the output buffer unchanged.

The error postconditions also pin the exact `got` and `expected` payloads and
record the earlier successful length checks.

---

## 5. Differences between spec and implementation

Whereas the spec uses integers modulo `q` and bit vectors,
the implementation uses lower-level arrays of signed and unsigned machine integers
and defers their normalization, notably for `q = 2^15`.
See e.g. the distributivity lemmas `u16ToZq_wrapping_{add,mul,sub}`.
It also involves conversions between big-endian and little-endian bit order,
notably for packing.

---

## 6. Trust assumptions

Formal theorems apply only in a model of the Rust code and the system that uses
it. We summarize below the main trust assumptions this entails in this case:

- We trust the Rust toolchain, notably its compiler and its platform-specific
  back-ends. We also trust that code that uses our verified code is safe and
  complies with its pre-conditions.

- We trust the Charon/Aeneas toolchain correctly extracts code from Rust to
  Lean, and the soundness of its axiomatization of the Rust standard library.

- We trust the runtime platform meets the toolchain's expectations. We verify
  safety, panic-freedom, and functional correctness but not leakage resistance.
  Panic-freedom assumes allocation and the OS random source succeed (§6.1).

- We trust the soundness of the Lean kernel that validates all proofs in our
  formal developments, as well as native tactics such as `bv_decide` and
  `native_decide`.

- We trust the formal specification accurately captures the standard. To
  facilitate human review, we strive to keep the two aligned
  (symbol-by-symbol, line-by-line for pseudocode) and we test the specification
  itself by executing it within Lean on standard test vectors.

- We trust the verified pre- and post-conditions of its public interface
  capture the intended functional behaviour. Similarly, this can be reviewed
  by Lean theorem inspection.

Conversely, we need not review the bulk of the Lean proofs and additional
lower-level helpers, properties and specs attached to the code (intermediate
pre- and post-conditions, loop invariants, range hypotheses, etc) since they are
systematically checked by Lean.

### 6.1. FrodoKEM external operations

For verification, we axiomatize eight opaque operations: AES-128 key
construction and block encryption, SHAKE128 and SHAKE256, operating-system
randomness, and zeroization of `Vec<u8>`, `Vec<u16>`, and `[u16; N]`. Their
contracts are in `lean/Axioms/` (`Aes.lean`, `Shake.lean`, `Random.lean`,
`Zeroize.lean`). The randomness contract assumes allocation and
`getrandom::fill` succeed: on failure the Rust code aborts (allocation) or
panics (`expect` on the RNG result), which these proofs exclude by assumption.
The zeroization contracts require every element to be set to zero.

---

## 7. Building and inspecting the proofs

### Prerequisites and tools for reproducing extraction and proof-checking

| Component | Tool / install | Pinned version we used |
|---|---|---|
| Rust toolchain | [rust-lang.org](https://www.rust-lang.org/) · install via [`rustup`](https://rustup.rs/) | `nightly-2026-06-01` (`rust-toolchain.toml`) |
| Lean 4 | [leanprover.github.io](https://leanprover.github.io/) · install via [`elan`](https://leanprover-community.github.io/get_started.html) | `v4.31.0` (`lean/lean-toolchain`) |
| Aeneas | [github.com/AeneasVerif/aeneas](https://github.com/AeneasVerif/aeneas) | `379890b54b4961dc7729e314c6eefdc09fe50981` (`lean/Code/EXTRACTION.md`) |
| Charon | [github.com/AeneasVerif/charon](https://github.com/AeneasVerif/charon) | `89ac118194b978d8cf753222c19f313521377aa0` (`lean/Code/EXTRACTION.md`) |

Aeneas should be checked out locally, and Charon is typically checked out
within Aeneas (see the Aeneas README).

Since the Aeneas-extracted `lean/Code/` is committed, reviewing and checking the
Lean development only requires Lean 4 and a checked-out copy of the Aeneas
repository (not a full Aeneas installation).

The Lean 4 VS Code extension (and similarly the Lean 4 mode for Emacs and the
JetBrains plugin) provides interactive goal display, hover information on
tactics and definitions, and on-the-fly proof checking, which is the
recommended way to walk through theorem statements and proofs.

Re-running the Aeneas extraction additionally requires an Aeneas + Charon
install. See
[Aeneas installation instructions](https://github.com/AeneasVerif/aeneas#installation--build).

### Build steps

```bash
# (0) Configure the local Aeneas Lean dependency.
make setup-lean AENEAS_HOME=/path/to/aeneas

# (1) Proof-only audit — replays the committed Lean proofs against the
#     committed `lean/Code/`.
cd lean
lake exe cache get                   # optional one-time: fetch prebuilt Mathlib oleans
lake build

# (2) Aeneas extraction (overwrites lean/Code/).
cd ..
make extract AENEAS_HOME=/path/to/aeneas

# (3) Rebuild the Lean proofs against the freshly-extracted Code/.
cd lean && lake build
```

### Running the Lean spec on test vectors

```bash
cd lean

# (4) Run the spec on test vectors.
lake exe FrodoKEMTests
```

### Inspecting the top-level theorems

```lean
import Properties

#print axioms Properties.FrodoKEM.frodokem_keygen.spec
#print axioms Properties.FrodoKEM.frodokem_encaps.spec
#print axioms Properties.FrodoKEM.frodokem_decaps.spec
```

`lean/Code/EXTRACTION.md` records the provenance of `lean/Code/`: toolchain pins,
make target, source hash, and post-extraction edits.

---

## 8. References

- **draft-longa-cfrg-frodokem-03** — *FrodoKEM: key encapsulation from
  learning with errors*, IETF CFRG Internet-Draft.
  Public URL:
  [draft-longa-cfrg-frodokem-03.txt](https://www.ietf.org/archive/id/draft-longa-cfrg-frodokem-03.txt).
  Local copy: `lean/Spec/FrodoKEM/draft-longa-cfrg-frodokem-03.txt`.
- **ISO/IEC 18033-2:2006/Amd 2:2026** — published ISO standard amendment containing
  FrodoKEM. Public metadata was cross-referenced.
- **FrodoKEM KATs** — reference Known-Answer Tests for
  FrodoKEM-{640,976,1344} in both AES and SHAKE variants. Replayed in
  `lean/SpecTests/FrodoKEM/TestVectors.lean` against
  `lean/Spec/FrodoKEM/kat_*.txt`.
