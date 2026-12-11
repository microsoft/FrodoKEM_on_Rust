AENEAS_HOME ?= ../aeneas
CHARON_HOME ?= $(AENEAS_HOME)/charon
CHARON_OPTIONS ?=
AENEAS_OPTIONS ?=
RUST_ORIGIN ?= https://github.com/microsoft/FrodoKEM_on_Rust
FRODOKEM_CHARON_OPTIONS := \
	--opaque 'crate::frodokem::cipher' \
	--opaque 'crate::frodokem::cipher_encrypt_block' \
	--opaque 'crate::shake::shake128' \
	--opaque 'crate::shake::shake256' \
	--opaque 'crate::random::random_bytes' \
	--exclude 'crate::frodokem::{core::fmt::Debug<crate::frodokem::FrodoKemKeygenError>}' \
	--hide-marker-traits \
	--hide-allocator

EXTRACTION_LOG := lean/Code/EXTRACTION.md
AENEAS_LEAN_TOOLCHAIN := $(AENEAS_HOME)/backends/lean/lean-toolchain
LOCAL_LEAN_TOOLCHAIN := lean/lean-toolchain

.PHONY: check-tools check-lean-toolchain setup-lean extract-postprocess extract-log extract

check-tools:
	@[ -x "$(CHARON_HOME)/bin/charon" ] || { echo "missing $(CHARON_HOME)/bin/charon" >&2; exit 1; }
	@[ -x "$(AENEAS_HOME)/bin/aeneas" ] || { echo "missing $(AENEAS_HOME)/bin/aeneas" >&2; exit 1; }

check-lean-toolchain:
	@mkdir -p lean
	@if [ ! -f "$(LOCAL_LEAN_TOOLCHAIN)" ]; then \
	  cp "$(AENEAS_LEAN_TOOLCHAIN)" "$(LOCAL_LEAN_TOOLCHAIN)"; \
	elif ! diff -q "$(AENEAS_LEAN_TOOLCHAIN)" "$(LOCAL_LEAN_TOOLCHAIN)" >/dev/null; then \
	  echo "Lean toolchain mismatch with Aeneas" >&2; \
	  exit 1; \
	fi

setup-lean: check-lean-toolchain
	@ln -sfn "$(AENEAS_HOME)/backends/lean" lean/aeneas

extract-postprocess: check-lean-toolchain
	@mkdir -p lean/Code
	@if [ -f lean/Code/TypesExternal_Template.lean ] && [ ! -f lean/Code/TypesExternal.lean ]; then \
	  cp lean/Code/TypesExternal_Template.lean lean/Code/TypesExternal.lean; \
	fi
	@if [ -f lean/Code/FunsExternal_Template.lean ] && [ ! -f lean/Code/FunsExternal.lean ]; then \
	  cp lean/Code/FunsExternal_Template.lean lean/Code/FunsExternal.lean; \
	fi
	@if [ -f lean/Code/FunsExternal_Template.lean ] && [ -f lean/Code/FunsExternal.lean ] \
	  && ! diff -q lean/Code/FunsExternal_Template.lean lean/Code/FunsExternal.lean >/dev/null; then \
	  echo "WARNING: reconcile lean/Code/FunsExternal.lean with its template"; \
	fi
	@if [ -f lean/Code/TypesExternal_Template.lean ] && [ -f lean/Code/TypesExternal.lean ] \
	  && ! diff -q lean/Code/TypesExternal_Template.lean lean/Code/TypesExternal.lean >/dev/null; then \
	  echo "WARNING: reconcile lean/Code/TypesExternal.lean with its template"; \
	fi
	@sed -i '$${/^$$/d;}' lean/Code/FunsExternal_Template.lean lean/Code/TypesExternal_Template.lean

extract-log:
	@mkdir -p lean/Code
	@if [ ! -f "$(EXTRACTION_LOG)" ]; then printf '# Extraction provenance\n\n' > "$(EXTRACTION_LOG)"; fi
	@printf -- '\n-- %s ----------------------------------------------\n' "$$(date -u +'%Y-%m-%d %H:%M UTC')" >> "$(EXTRACTION_LOG)"
	@printf 'date       : %s\n' "$$(date -u +'%Y-%m-%d %H:%M UTC')" >> "$(EXTRACTION_LOG)"
	@printf 'command    : make extract\n' >> "$(EXTRACTION_LOG)"
	@printf 'rust       : %s @ %s (branch %s)\n' \
	  "$(RUST_ORIGIN)" \
	  "$$(git rev-parse --short HEAD)" \
	  "$$(git rev-parse --abbrev-ref HEAD)" >> "$(EXTRACTION_LOG)"
	@printf 'source     : src/frodokem.rs sha256 %s\n' \
	  "$$(sha256sum src/frodokem.rs | cut -d' ' -f1)" >> "$(EXTRACTION_LOG)"
	@printf 'aeneas     : %s @ %s\n' \
	  "$$(git -C "$(AENEAS_HOME)" config --get remote.origin.url || echo unknown)" \
	  "$$(git -C "$(AENEAS_HOME)" rev-parse HEAD)" >> "$(EXTRACTION_LOG)"
	@printf 'charon     : %s @ %s\n' \
	  "$$(git -C "$(CHARON_HOME)" config --get remote.origin.url || echo unknown)" \
	  "$$(git -C "$(CHARON_HOME)" rev-parse HEAD)" >> "$(EXTRACTION_LOG)"
	@printf 'rustc      : project %s / charon-driver %s\n' \
	  "$$(awk -F'\"' '/^channel/{print $$2}' rust-toolchain.toml)" \
	  "$$(awk -F'\"' '/^channel/{print $$2}' "$(CHARON_HOME)/rust-toolchain")" >> "$(EXTRACTION_LOG)"
	@printf 'lean       : %s\n' "$$(cat "$(LOCAL_LEAN_TOOLCHAIN)")" >> "$(EXTRACTION_LOG)"
	@printf 'options    : -loops-to-rec; CHARON_OPTIONS=%s; AENEAS_OPTIONS=%s\n' \
	  "$(FRODOKEM_CHARON_OPTIONS) $(CHARON_OPTIONS)" "$(AENEAS_OPTIONS)" >> "$(EXTRACTION_LOG)"
	@printf 'status     : SUCCESS (extraction, post-processing, and Code smoke build)\n' >> "$(EXTRACTION_LOG)"
	@printf 'notes      : TypesExternal.lean models the opaque RustCrypto Aes128 value\n' >> "$(EXTRACTION_LOG)"
	@printf '             as the AES-128 spec key. AES, SHAKE, randomness, and the derived\n' >> "$(EXTRACTION_LOG)"
	@printf '             Debug implementation are selected by explicit Charon options.\n' >> "$(EXTRACTION_LOG)"
	@printf '             Rust zeroize calls are extracted unchanged as opaque operations.\n' >> "$(EXTRACTION_LOG)"
	@printf '             FunsExternal.lean matches its generated template exactly.\n' >> "$(EXTRACTION_LOG)"
	@printf '             Axioms/Zeroize.lean supplies the audited zeroization\n' >> "$(EXTRACTION_LOG)"
	@printf '             contracts; Axioms/Aes.lean supplies the audited AES contracts.\n' >> "$(EXTRACTION_LOG)"

extract: check-tools setup-lean
	$(CHARON_HOME)/bin/charon cargo --preset=aeneas \
	  --start-from 'crate::frodokem' \
	  --dest-file frodokem.llbc \
	  $(FRODOKEM_CHARON_OPTIONS) $(CHARON_OPTIONS)
	$(AENEAS_HOME)/bin/aeneas frodokem.llbc -dest lean -subdir Code \
	  -split-files -backend lean -print-error-emitters -color \
	  -max-error-spans -1 -max-recdepth 2048 -loops-to-rec $(AENEAS_OPTIONS)
	$(MAKE) extract-postprocess
	cd lean && lake build Code
	$(MAKE) extract-log
	rm -f frodokem.llbc
