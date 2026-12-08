import Spec.FrodoKEM.Spec

/-!
# FrodoKEM Properties

Parameter consistency checks and functional properties of the FrodoKEM spec.

## §5 Parameter Constraints

The standard requires (§5):
- `D > 0`, `D ≤ 16`
- `n > 0`, `8 ∣ n`
- `B > 0`, `B ≤ D`
- `nbar = 8`
- `lenA = 128`
- `lensec > 0`, `lensec = B * nbar * nbar`
- `lenSE > 0`, `lenSE = 2 * lensec` (standard variant)
- `lensalt > 0`, `lensalt = 2 * lensec` (standard variant)

## §6.3 ec/dc Roundtrip

The standard states: "With these definitions, it is the case that
`dc(ec(val)) = val` for all `0 ≤ val < 2^B`."

## §6.5 Sample

Tests against specific inputs derived from the reference implementation.

## §9.1 Table 5 — Distribution Table Consistency

`P_X` and `T_X` are two representations of the same distribution:
- `T_X` is the CDF
- `P_X` gives individual weights summing to `2^16`
- `T_X[i+1] - T_X[i] = P_X[i+1]` for all valid `i`
- `P_X[0] = 2 * T_X[0] + 2`

## §9.1 Table 6 — Key/Ciphertext Sizes
-/

open Spec.FrodoKEM

/-! ## §5 Parameter Constraints -/

section ParameterConstraints

lemma D_pos : ∀ sl : SecurityLevel, D sl > 0 := by
  intro sl; cases sl <;> decide

lemma D_leq_16 : ∀ sl : SecurityLevel, D sl ≤ 16 := by
  intro sl; cases sl <;> decide

lemma n_pos : ∀ sl : SecurityLevel, n sl > 0 := by
  intro sl; cases sl <;> decide

lemma n_div_by_8 : ∀ sl : SecurityLevel, 8 ∣ n sl := by
  intro sl; cases sl <;> decide

lemma nbar_pos : nbar > 0 := by decide

lemma nbar_div_by_8 : 8 ∣ nbar := by decide

lemma B_pos : ∀ sl : SecurityLevel, B sl > 0 := by
  intro sl; cases sl <;> decide

lemma B_le_D : ∀ sl : SecurityLevel, B sl ≤ D sl := by
  intro sl; cases sl <;> decide

lemma lenA_pos : lenA > 0 := by decide

lemma lensec_pos : ∀ sl : SecurityLevel, lensec sl > 0 := by
  intro sl; cases sl <;> decide

lemma lensec_eq_B_nbar_sq : ∀ sl : SecurityLevel, lensec sl = B sl * nbar * nbar := by
  intro sl; cases sl <;> rfl

/-- For the standard variant, `lenSE = 2 * lensec`. -/
lemma lenSE_eq_2_lensec (sl : SecurityLevel) :
    lenSE ⟨sl, .Standard, prg⟩ = 2 * lensec sl := by
  cases sl <;> cases prg <;> rfl

/-- For the standard variant, `lensalt = 2 * lensec`. -/
lemma lensalt_eq_2_lensec (sl : SecurityLevel) :
    lensalt ⟨sl, .Standard, prg⟩ = 2 * lensec sl := by
  cases sl <;> cases prg <;> rfl

/-- For the ephemeral variant, `lensalt = 0`. -/
lemma lensalt_ephemeral (sl : SecurityLevel) :
    lensalt ⟨sl, .Ephemeral, prg⟩ = 0 := by
  cases sl <;> cases prg <;> rfl

end ParameterConstraints

/-! ## §9.1 Table 5 — Distribution Table Consistency -/

section DistributionTables

/-- `T_X` has `d + 1` entries (already encoded in the type, but useful as a Nat lemma). -/
lemma T_X_size : ∀ sl : SecurityLevel, (T_X sl).size = d sl + 1 := by
  intro sl; cases sl <;> rfl

/-- `P_X` and `T_X` have the same length. -/
lemma P_X_size_eq_T_X : ∀ sl : SecurityLevel, (P_X sl).size = (T_X sl).size := by
  intro sl; cases sl <;> rfl

/-- `P_X[0] = 2 * T_X[0] + 2`. -/
lemma P_X_zero_eq : ∀ sl : SecurityLevel, (P_X sl)[0] = 2 * (T_X sl)[0] + 2 := by
  intro sl; cases sl <;> rfl

/-- The weights sum to `2^16`: `P_X[0] + 2 * ∑ P_X[1:] = 2^16`. -/
lemma sum_P_X : ∀ sl : SecurityLevel,
    (P_X sl)[0] + 2 * (P_X sl).toList.tail.sum = 2 ^ 16 := by
  intro sl; cases sl <;> native_decide

end DistributionTables

/-! ## §6.3 — ec/dc Roundtrip

`dc(ec(val)) = val` for all `0 ≤ val < 2^B`. -/

section EcDcRoundtrip

-- FrodoKEM-640: B = 2, so val ∈ {0, 1, 2, 3}
#guard dc .SL640 (ec .SL640 0) == 0
#guard dc .SL640 (ec .SL640 1) == 1
#guard dc .SL640 (ec .SL640 2) == 2
#guard dc .SL640 (ec .SL640 3) == 3

-- FrodoKEM-976: B = 3, so val ∈ {0, ..., 7}
#guard dc .SL976 (ec .SL976 0) == 0
#guard dc .SL976 (ec .SL976 1) == 1
#guard dc .SL976 (ec .SL976 7) == 7

-- FrodoKEM-1344: B = 4, so val ∈ {0, ..., 15}
#guard dc .SL1344 (ec .SL1344 0) == 0
#guard dc .SL1344 (ec .SL1344 1) == 1
#guard dc .SL1344 (ec .SL1344 15) == 15

end EcDcRoundtrip

/-! ## §6.5 — Sample Function Tests -/

section SampleTests

-- Input 0x0000: v=0, t=0, sign=+. t=0 ≤ T_X(0)=4643 for all, so e=0.
#guard (Sample .SL640 ⟨#[0, 0], rfl⟩).val == 0

-- Input 0x0001: v=1, t=0, sign=−. e=0, so (−1)^1 * 0 = 0.
#guard (Sample .SL640 ⟨#[1, 0], rfl⟩).val == 0

-- Input 0xFFFF: v=65535, t=32767, sign=−. t=32767 > all T_X entries → e=d=12.
-- (−1)^1 * 12 = −12. In ZMod 32768, −12 = 32756.
#guard (Sample .SL640 ⟨#[0xFF, 0xFF], rfl⟩).val == 32768 - 12

-- Input 0xFFFE: v=65534, t=32767, sign=+. e=12.
#guard (Sample .SL640 ⟨#[0xFE, 0xFF], rfl⟩).val == 12

-- Input where t just exceeds T_X(0)=4643 for SL640.
-- t = 4644 means v = 2*4644 = 9288. 9288 = 0x2448. LE bytes: [0x48, 0x24].
-- e = 1 (only T_X(0)=4643 < 4644), sign = + (v even).
#guard (Sample .SL640 ⟨#[0x48, 0x24], rfl⟩).val == 1

end SampleTests

/-! ## §9.1 Table 6 — Key/Ciphertext/Shared-Secret Sizes (in bytes) -/

section SizeTests

-- FrodoKEM-640 (Standard) — PRG doesn't affect sizes, use AES variant
#guard skLen FrodoKEM640_AES == 19888
#guard pkLen .SL640 == 9616
#guard ctLen FrodoKEM640_AES == 9752
#guard ssLen .SL640 == 16

-- eFrodoKEM-640 (Ephemeral)
#guard skLen eFrodoKEM640_AES == 19888
#guard ctLen eFrodoKEM640_AES == 9720
#guard ssLen .SL640 == 16

-- FrodoKEM-976 (Standard)
#guard skLen FrodoKEM976_AES == 31296
#guard pkLen .SL976 == 15632
#guard ctLen FrodoKEM976_AES == 15792
#guard ssLen .SL976 == 24

-- eFrodoKEM-976 (Ephemeral)
#guard ctLen eFrodoKEM976_AES == 15744

-- FrodoKEM-1344 (Standard)
#guard skLen FrodoKEM1344_AES == 43088
#guard pkLen .SL1344 == 21520
#guard ctLen FrodoKEM1344_AES == 21696
#guard ssLen .SL1344 == 32

-- eFrodoKEM-1344 (Ephemeral)
#guard ctLen eFrodoKEM1344_AES == 21632

end SizeTests
