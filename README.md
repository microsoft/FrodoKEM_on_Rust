Verified Rust implementation of FrodoKEM
========================================

This repository includes a formally verified Rust implementation of **FrodoKEM**, a conservative IND-CCA secure key encapsulation (KEM) protocol based on the plain Learning with Errors (LWE) problem [1,2], which in turn has close connections to conjectured-hard problems on generic, "algebraically unstructured" lattices. **FrodoKEM** is conjectured to be secure against quantum computer attacks.

The implementation currently supports standard **FrodoKEM** using AES, as specified in [3,4].
Concretely, this library includes the following KEM schemes using AES128 for the generation of the public matrix "A":

* FrodoKEM-640-AES : matching the post-quantum security of AES128.
* FrodoKEM-976-AES : matching the post-quantum security of AES192.
* FrodoKEM-1344-AES: matching the post-quantum security of AES256.

The verification package can be found in the [Lean](lean) folder. The [verification overview](VERIFIED.md) describes the functional-correctness
and panic-freedom proofs, their exact scope and trust assumptions, and how to reproduce the Lean build and Rust-to-Lean extraction.

This work is a collaboration between the [Cryptography team](https://www.microsoft.com/en-us/research/group/msr-cryptography/) at Microsoft Research and [Azure Research](https://www.microsoft.com/en-us/research/group/azure-security-privacy/).

## Instructions for the implementation

To enable the use of AES-NI and AVX2 instructions set RUSTFLAGS as follows.

On Windows: 

```sh
$env:RUSTFLAGS="-C target-cpu=native -C target-feature=+aes"
```

On Linux:   

```sh
export RUSTFLAGS='-C target-cpu=native -C target-feature=+aes'
```

On 64-bit ARM, the repository's `.cargo/config.toml` enables the ARMv8 AES
instructions in the `aes` crate (`--cfg aes_armv8`). Setting `RUSTFLAGS`
overrides that file, so include the flag explicitly:

```sh
export RUSTFLAGS='-C target-cpu=native --cfg aes_armv8'
```

To run functional tests:

On Windows: 

```sh
$env:FRODO_TEST_ITERS=2000; cargo test --release --features kat --test test_functional -- --nocapture
```

On Linux: 

```sh
export FRODO_TEST_ITERS='200'; cargo test --release --features kat --test test_functional -- --nocapture
```

To run KAT tests, execute: 

```sh
cargo test --features kat --test test_KAT -- --nocapture
```

To get performance results (in clock cycles), execute: 

```sh
cargo bench --bench cycles -- --nruns 10000 --nocapture
```

## License

This software is licensed under the MIT License; see the [license](LICENSE) file for details.

# References

[1]  Erdem Alkim, Joppe W. Bos, Léo Ducas, Lewis Glabush, Karen Easterbrook, Brian LaMacchia, Patrick Longa, Ilya Mironov, Michael Naehrig, Valeria Nikolaenko, Chris Peikert, Ananth Raghunathan, Douglas Stebila, and Fernando Virdia, 
"FrodoKEM: Learning With Errors Key Encapsulation". Official website: https://frodokem.org/.

[2] Lewis Glabush, Patrick Longa, Michael Naehrig, Chris Peikert, Douglas Stebila, and Fernando Virdia,
"FrodoKEM: A CCA-Secure Learning With Errors Key Encapsulation Mechanism". IACR Communications in Cryptology, 2025.

[3] Patrick Longa, Joppe W. Bos, Stephan Ehlen, and Douglas Stebila, "FrodoKEM: key encapsulation from learning with errors (draft-longa-cfrg-frodokem-03)", IETF CFRG Internet-Draft.
Public URL: [draft-longa-cfrg-frodokem-03.txt](https://www.ietf.org/archive/id/draft-longa-cfrg-frodokem-03.txt).
Local copy: `lean/Spec/FrodoKEM/draft-longa-cfrg-frodokem-03.txt`.

[4] ISO/IEC 18033-2:2006/Amd 2:2026 — Information technology — Security techniques — Encryption algorithms — Part 2: Asymmetric ciphers, Amendment 2.
Published ISO standard amendment containing FrodoKEM.

# Contributing

This project welcomes contributions and suggestions. Most contributions require you to
agree to a Contributor License Agreement (CLA) declaring that you have the right to,
and actually do, grant us the rights to use your contribution. For details, visit
https://cla.microsoft.com.

When you submit a pull request, a CLA-bot will automatically determine whether you need
to provide a CLA and decorate the PR appropriately (e.g., label, comment). Simply follow the
instructions provided by the bot. You will only need to do this once across all repositories using our CLA.

This project has adopted the [Microsoft Open Source Code of Conduct](https://opensource.microsoft.com/codeofconduct/).
For more information see the [Code of Conduct FAQ](https://opensource.microsoft.com/codeofconduct/faq/)
or contact [opencode@microsoft.com](mailto:opencode@microsoft.com) with any additional questions or comments.
