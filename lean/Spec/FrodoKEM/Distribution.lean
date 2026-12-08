import Spec.FrodoKEM.Spec
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Base

-- Mathlib's `instConditionallyCompleteLinearOrder : ConditionallyCompleteLinearOrder ℤ`
-- is `noncomputable`, and instance synthesis prefers it when elaborating
-- `Finset.Icc (a : ℤ) b`, which then makes the surrounding definition noncomputable
-- and breaks `native_decide`. Removing the instance for this file forces synthesis
-- to use the computable `Int.instLinearOrder`-based path. The file does not use
-- `sSup`/`sInf` on `ℤ`, so removing the instance is safe.
attribute [-instance] Int.instConditionallyCompleteLinearOrder

/-!
# FrodoKEM Error Distribution and FrodoPKE Decryption Failure Analysis

The FrodoKEM error distribution χ is a symmetric discrete probability distribution
over the integers with support {-d, ..., -1, 0, 1, ..., d}, where d depends on
the parameter set (d = 12, 10, or 6 for SL640, SL976, SL1344).

The probability of each value k is `P_X[|k|] / 2^16`, where P_X is the weight
table from the FrodoKEM specification ([ISO, Table A.2], [CFRG, Table 7]).

This file formalizes the error distribution and its properties (symmetry,
normalization, mean zero, variance), the product and convolution distributions
needed for the decryption error analysis, and the correctness of FrodoPKE's
encode/decode under bounded noise (Lemma 1). It then develops the fixed-point
cyclic convolution machinery — both sparse Array-based computation and a parallel
mathematical `Fin q → ℕ` layer — proves their equivalence, and establishes
two-sided bounds connecting the fixed-point approximation to the exact failure
probability. The main results are formal proofs that the decryption failure
exponents for SL640, SL976, and SL1344 match the values
from the specification to within 0.05 bits, and that the total failure
probability (union bound over all 64 ciphertext coefficients) is at most 1.

### Modeling assumption: decryption error distribution

The decryption error weight `χ_error_weight p k` is *defined* as the convolution
of `2n` i.i.d. copies of the product distribution `χ_prod_weight` (representing
the `X·Y` terms) with one copy of `χ_weight` (representing the `E''` term).
This matches the FrodoKEM decryption error `e_ij = Σ_l S'_il·E_lj - Σ_l E'_il·S_lj + E''_ij`
under the assumptions that:
1. All noise entries `S, S', E, E', E''` are sampled independently from χ.
2. Each term `S'_il·E_lj` and `E'_il·S_lj` has distribution `χ_prod_weight`
   (which follows from the symmetry `χ_weight(-k) = χ_weight(k)`).
3. The sign flip in `-(E'_il·S_lj)` does not change the distribution (by symmetry
   of `χ_prod_weight`).

These facts are standard and follow directly from the definitions, but are not
formally derived from the FrodoKEM decryption specification in this file. The
connection between the FrodoKEM algorithm and `χ_error_weight` is therefore a
modeling assumption, not a proved theorem. Formally bridging this gap would
require formalizing the FrodoKEM decryption algorithm and proving that the error
term is a sum of independent products with the distributions stated above.

The connection between Lemma 1 and the failure region *is* formally established:
`dc_failure_implies_large_error` proves that decoding failure at a coefficient
implies the mod-`q` error lies in the tail region summed by
`exactFailureTailWeight`, and `failure_in_tail_region` specializes this to the
concrete FrodoKEM parameters. This means the failure probability is formally
bounded *above* by the tail weight (given the error distribution assumption).

## Main Definitions

### Error distribution and convolution

- `χ_weight p k`: the integer weight of value `k` under the error distribution
  for parameter set `p`. Equals `P_X[|k|]` when `|k| ≤ d`, and `0` otherwise.
  The probability of `k` is `χ_weight p k / 2^16`.
- `χ_pmf p`: the error distribution χ as a Mathlib `PMF ℤ`.
- `χ_first_moment p`: the weighted first moment `Σ_{k=-d}^{d} k · χ_weight(p, k)`,
  equal to `2^16 · E[X]`.
- `χ_second_moment p`: the weighted second moment `Σ_{k=-d}^{d} k² · χ_weight(p, k)`,
  equal to `2^16 · E[X²]`.
- `χ_prod_weight p n`: the integer weight of value `n` in the product distribution
  `X · Y` where `X, Y ~ χ` independently. `P(X·Y = n) = χ_prod_weight p n / 2^32`.
- `χ_prod_pmf p`: the product distribution `X · Y` as a Mathlib `PMF ℤ`.
- `χ_prod_second_moment p`: the weighted second moment of the product distribution.
- `χ_prod_first_moment p`: the weighted first moment of the product distribution.
- `conv_weight w₁ s₁ w₂ n`: discrete convolution of weight functions `w₁`, `w₂`
  with `s₁` as the support bound for `w₁`. Gives the weight of `n` in the sum
  distribution `X + Y`.
- `iter_conv_weight w s m n`: weight of `n` in the `m`-fold iterated convolution
  of `w` with support bound `s`. Represents the sum of `m` i.i.d. copies.
- `χ_error_weight p k`: the integer weight of value `k` in the decryption error
  distribution for one ciphertext coefficient. The error is the sum of `2n` i.i.d.
  product terms (`X·Y` with `X, Y ~ χ`) plus one `χ` term.
  `P(e_ij = k) = χ_error_weight p k / ((2^32)^(2n) · 2^16)`.

### List-based fast convolution

- `listConv l₁ l₂`: convolution of coefficient lists (polynomial multiplication).
- `nfoldListConv m l`: `m`-fold convolution via binary method (repeated squaring),
  enabling efficient computation via `native_decide`.
- `χ_weight_list p`, `χ_prod_weight_list p`: coefficient list representations of
  `χ_weight` and `χ_prod_weight`.

### Fixed-point cyclic convolution

- `arrayConvMod q a₁ a₂`: cyclic (mod `q`) convolution of dense arrays.
- `fpArrayConvMod q K a₁ a₂`: fixed-point cyclic convolution (convolve then
  right-shift by `K` bits).
- `nfoldFpArrayConvMod q K m a`: `m`-fold fixed-point cyclic convolution via
  binary method.
- `SparseArray`: sparse representation of a distribution mod `q` as
  `Array (ℕ × ℕ)` of `(index, value)` pairs.
- `toSparse`, `toDense`: conversions between dense and sparse representations.
- `sparseConvMod q s₁ s₂`: sparse cyclic convolution mod `q`.
- `fpSparseConvMod q K s₁ s₂`: fixed-point sparse convolution.
- `nfoldFpSparseConvMod q K m s`: `m`-fold fixed-point sparse convolution.
- `sparseTailWeight q B s`: failure tail weight from sparse representation.

### FrodoKEM failure probability computation

- `symmetricModArray q halfWeights`: build a mod-`q` array from symmetric
  half-weights.
- `χ_prod_modq_scaled p K`, `χ_modq_scaled p K`: scaled mod-`q` arrays for the
  product and noise distributions.
- `tailWeight q B a`: sum of entries at failure indices in a dense array.
- `frodoFailureNumerator p K`, `frodoFailureNumeratorSparse p K`: per-coefficient
  failure numerator via dense and sparse fixed-point pipelines.

### Cyclic convolution algebra (mathematical layer)

- `cyclicConv q f g`: cyclic convolution of `Fin q → ℕ` functions.
- `iterCyclicConv q m f`: `m`-fold iterated cyclic convolution.
- `modqReduce q f S`: reduce an integer weight function to `Fin q`.
- `χ_weight_modq p`, `χ_prod_weight_modq p`: mod-`q` weight functions.
- `χ_error_weight_modq_cyc p`: exact mod-`q` error weight via cyclic convolution.
- `χ_error_weight_modq p`: direct mod-`q` reduction of `χ_error_weight`.
- `fpCyclicConv q K f g`: fixed-point cyclic convolution on `Fin q → ℕ`.
- `nfoldFpCyclicConv q K m f`: `m`-fold fixed-point cyclic convolution.
- `nfoldCyclicConv q m f`: `m`-fold exact cyclic convolution (binary method).
- `arrayEval q a`, `sparseEval q s`: interpret arrays as `Fin q → ℕ`.
- `funTailWeight q B f`: tail weight of a `Fin q → ℕ` function.
- `frodoFailureNumeratorMath q K B prod_f noise_f m`: mathematical version of the
  failure numerator pipeline.

### Exact failure probability

- `errorTotalWeight p`: total weight `(2^32)^(2n) · 2^16` of the error distribution.
- `exactFailureTailWeight p`: exact per-coefficient failure tail weight.
- `exactFailureProbPerCoeff p`: exact per-coefficient failure probability.
- `frodoFailureProb_640`, `frodoFailureProb_976`, `frodoFailureProb_1344`:
  approximate total failure probabilities (union bound, K=300 fixed-point).
- `frodoFailureWeight_640`, `frodoFailureWeight_976`, `frodoFailureWeight_1344`:
  total failure weights `64 · frodoFailureNumeratorSparse`.

## Main Results

### Encode/decode correctness

- `ec_dc_correctness`: **Lemma 1** — `dc(ec(k) + e) = k` when `0 ≤ k < 2^B`
  and `-2^(D-B-1) ≤ e < 2^(D-B-1)`
- `ec_dc_correctness_zmod`: **ZMod version of Lemma 1** — `dc(ec(k) + ε) = k`
  when `min(ε.val, q - ε.val) < q / 2^(B+1)`
- `dc_failure_implies_large_error`: **Contrapositive** — if `dc(ec(k) + ε) ≠ k`,
  then `min(ε.val, q - ε.val) ≥ q / 2^(B+1)`, connecting Lemma 1 to the
  failure region in `exactFailureTailWeight`
- `failure_in_tail_region`: **Failure region match** — specializes the above to
  FrodoKEM parameters, showing decoding failure implies the error index satisfies
  the guard in `exactFailureTailWeight`

### Error distribution properties

- `χ_weight_symm`: Symmetry — `χ_weight p (-k) = χ_weight p k`
- `χ_weight_zero_outside`: Zero outside support — weight is `0` when `|k| > d`
- `χ_weight_total`: Normalization — `P_X[0] + 2·(P_X[1] + ⋯ + P_X[d]) = 2^16`
- `χ_weight_sum`: Sum over full support `{-d, ..., d}` equals `2^16`
- `χ_first_moment_eq_zero`: Mean is zero (discrete sum, by involution)
- `χ_mean_eq_zero`: `E[X] = 0` using Mathlib's Bochner integral
- `χ_variance_eq`: `Var[X] = χ_second_moment p / 2^16`
- `χ_prod_weight_symm`: Product distribution symmetry — `χ_prod_weight p (-n) = χ_prod_weight p n`
- `χ_prod_weight_zero_outside`: Product weight is `0` when `|n| > d²`
- `χ_prod_weight_sum`: Total product weight equals `2^32`
- `χ_prod_first_moment_eq_zero`: Product first moment is zero
- `χ_prod_mean_eq_zero`: `E[X·Y] = 0` using Mathlib's Bochner integral

### Convolution properties

- `conv_weight_zero_outside`: Convolution vanishes outside `{-(s₁+s₂), ..., s₁+s₂}`
- `conv_weight_sum`: Total weight of convolution is `T₁ · T₂`
- `conv_weight_symm`: Convolution preserves symmetry
- `iter_conv_weight_zero_outside`: Iterated convolution vanishes outside `{-(m·s), ..., m·s}`
- `iter_conv_weight_sum`: Total weight of `m`-fold convolution is `T^m`
- `iter_conv_weight_symm`: Iterated convolution preserves symmetry
- `χ_error_weight_zero_outside`: Error weight vanishes outside `{-(2n·d²+d), ..., 2n·d²+d}`
- `χ_error_weight_sum`: Total error weight equals `(2^32)^(2n) · 2^16`
- `χ_error_weight_symm`: Error weight is symmetric

### Cyclic convolution algebra

- `cyclicConv_assoc`: Associativity of cyclic convolution
- `iterCyclicConv_add`: Splitting `iterCyclicConv (a+b) = cyclicConv (iter a) (iter b)`
- `nfoldCyclicConv_eq_iterCyclicConv`: Binary method = left-associated iteration
- `cyclicConv_modqReduce_eq`: Cyclic convolution of mod-`q` reductions equals
  mod-`q` reduction of non-cyclic convolution
- `χ_error_weight_modq_cyc_eq`: Cyclic computation = direct mod-`q` reduction

### Sparse–math bridge

- `toDense_toSparse_getD`: `toDense ∘ toSparse` round-trips to original values
- `sparseEval_toSparse`: `sparseEval ∘ toSparse = arrayEval`
- `arrayEval_sparseConvMod`: sparse convolution computes cyclic convolution
- `sparseEval_fpSparseConvMod`: sparse fp convolution computes `fpCyclicConv`
- `sparseEval_nfoldFpSparseConvMod`: `m`-fold sparse fp = `nfoldFpCyclicConv`
- `sparseTailWeight_eq_funTailWeight`: sparse tail weight = mathematical version
- `frodoFailureNumeratorSparse_eq_mathP`: full sparse pipeline = mathematical version

### Fixed-point bounds

- `nfoldFpCyclicConv_le`: fp pipeline ≤ exact iterCyclicConv scaled by `2^K`
- `nfoldFpCyclicConv_le_real`: tight ℕ-valued bound for binary-method fp pipeline
- `frodoFailureNumeratorMath_le`: fp numerator ≤ exact tail weight scaled by `2^K`
- `frodoFailureNumeratorSparse_le_exact`: fp numerator is lower bound on exact
- `frodoFailureNumeratorSparse_ge_exact`: fp numerator + rounding error is upper bound

### Failure probability results

- `exactFailureProbPerCoeff_le_one`: per-coefficient failure probability ≤ 1
- `totalFailureProb_le`: **Union bound** — `nbar² · exactFailureProbPerCoeff p ≤ 1`
- `frodoFailureExponent_1344`: **SL1344** `-log₂(prob) ∈ (252.45, 252.55)` via `Real.logb`
- `frodoFailureExponent_976`: **SL976** `-log₂(prob) ∈ (199.55, 199.65)` via `Real.logb`
- `frodoFailureExponent_640`: **SL640** `-log₂(prob) ∈ (138.70, 138.75)` via `Real.logb`

## References

- [CIC] Glabush et al., FrodoKEM: A CCA-Secure Learning With Errors Key Encapsulation
  Mechanism, IACR Communications in Cryptology, 2025. https://cic.iacr.org/p/2/3/25/pdf
- [ISO] ISO standard proposal, Table A.2: https://frodokem.org/files/FrodoKEM_standard_proposal_20241205.pdf
- [CFRG] CFRG Internet Draft, Section 9.1, Table 7
-/

namespace Spec.Frodo

/- Override `get_elem_tactic` (used to discharge the index bounds of `xs[i]`
   notation) with `scalar_tac`. -/
namespace Notations
scoped macro_rules
  | `(tactic| get_elem_tactic) => `(tactic| scalar_tac)
end Notations

open Notations

-- Parameter sets, parameters, and the distribution table come straight from the spec.
-- `P_X p : Vector ℕ (d p + 1)` holds the support weights `{0, ±1, …, ±d}`.
open Spec.FrodoKEM (SecurityLevel n D B d nbar P_X)

/-! ### Correctness of Encode/Decode (Lemma 1)

Lemma 1 is stated directly about the spec's `Spec.FrodoKEM.ec`/`Spec.FrodoKEM.dc`.
The one auxiliary kept generic is `floor_rounding_exact`, a pure ℚ-rounding fact
parametrised by an arbitrary modulus exponent `D`. -/

section EncodeDecode

variable (D : ℕ)

/-- Rounding to nearest integer recovers the integer part when the fractional perturbation
    is in `[-1/2, 1/2)`.

    Given `v = z * 2^a + e_int - 2^(a+b) * m` (integers), with `-2^(a-1) ≤ e_int < 2^(a-1)`,
    we have `⌊v * (2^b / 2^(a+b)) + 1/2⌋ = z - m * 2^b`.

    This is because `v * 2^b / 2^(a+b) = z + e_int/2^a - m*2^b`,
    and `e_int/2^a + 1/2 ∈ [0, 1)`, so the floor is `z - m*2^b`. -/
private theorem floor_rounding_exact
    (v : ℕ) (k_nat : ℕ) (b : ℕ) (m : ℤ) (e : ℤ)
    (hBD : b + 1 ≤ D)
    (hv_eq : (v : ℤ) = ↑(k_nat * 2 ^ (D - b)) + e - ↑(2 ^ D : ℕ) * m)
    (he_lo : -(2 ^ (D - b - 1) : ℤ) ≤ e)
    (he_hi : e < 2 ^ (D - b - 1)) :
    ⌊(v : ℚ) * ((2 : ℚ) ^ b / (2 : ℚ) ^ D) + 1 / 2⌋ =
      ↑k_nat - m * ↑(2 ^ b : ℕ) := by
  -- Positivity facts
  have hDb_pos : (0 : ℚ) < 2 ^ (D - b) := by positivity
  -- Key power identities
  have hpow_D : (2 : ℚ) ^ D = (2 : ℚ) ^ (D - b) * (2 : ℚ) ^ b := by
    rw [← pow_add]; congr 1; omega
  have hpow_Db : (2 : ℚ) ^ (D - b) = 2 * (2 : ℚ) ^ (D - b - 1) := by
    conv_lhs => rw [show D - b = (D - b - 1) + 1 from by omega, pow_succ]
    ring
  -- Cast hv_eq to ℚ
  have hv_rat : (v : ℚ) = ↑k_nat * 2 ^ (D - b) + ↑e - 2 ^ D * ↑m := by
    exact_mod_cast hv_eq
  -- ═══════════════════════════════════════════════════════════
  -- Algebraic identity:
  -- v * (2^b / 2^D) + 1/2 = (k_nat - m*2^b) + (e/2^(D-b) + 1/2)
  -- ═══════════════════════════════════════════════════════════
  have halg : (v : ℚ) * (2 ^ b / 2 ^ D) + 1 / 2 =
      ((↑k_nat : ℚ) - ↑m * 2 ^ b) + ((↑e : ℚ) / 2 ^ (D - b) + 1 / 2) := by
    rw [hv_rat, hpow_D]; field_simp; ring
  rw [halg]
  -- ═══════════════════════════════════════════════════════════
  -- Separate integer and fractional parts using Int.floor_intCast_add
  -- ═══════════════════════════════════════════════════════════
  conv_lhs => rw [show ((↑k_nat : ℚ) - ↑m * 2 ^ b) =
      ((↑k_nat - m * ↑(2 ^ b : ℕ) : ℤ) : ℚ) from by push_cast; ring]
  rw [Int.floor_intCast_add]
  -- Goal: ↑k_nat - m * ↑(2^b) + ⌊(↑e : ℚ) / 2^(D-b) + 1/2⌋ = ↑k_nat - m * ↑(2^b)
  suffices h : ⌊(↑e : ℚ) / 2 ^ (D - b) + 1 / 2⌋ = 0 by omega
  -- ═══════════════════════════════════════════════════════════
  -- Show ⌊(↑e) / 2^(D-b) + 1/2⌋ = 0 by bounding the fraction in [0, 1)
  -- Rewrite: e/2^(D-b) + 1/2 = (e + 2^(D-b-1)) / 2^(D-b)
  -- ═══════════════════════════════════════════════════════════
  rw [show (1 : ℚ) / 2 = (2 : ℚ) ^ (D - b - 1) / (2 : ℚ) ^ (D - b) from by
    rw [hpow_Db]; field_simp, ← add_div]
  -- Bounds on numerator: 0 ≤ (↑e + 2^(D-b-1)) < 2^(D-b)
  have he_lo_rat : -(2 : ℚ) ^ (D - b - 1) ≤ (↑e : ℚ) := by exact_mod_cast he_lo
  have he_hi_rat : (↑e : ℚ) < (2 : ℚ) ^ (D - b - 1) := by exact_mod_cast he_hi
  have hnum_lo : (0 : ℚ) ≤ (↑e : ℚ) + 2 ^ (D - b - 1) := by linarith
  have hnum_hi : (↑e : ℚ) + 2 ^ (D - b - 1) < 2 ^ (D - b) := by rw [hpow_Db]; linarith
  have h1 : 0 ≤ ⌊((↑e : ℚ) + 2 ^ (D - b - 1)) / 2 ^ (D - b)⌋ :=
    Int.floor_nonneg.mpr (div_nonneg hnum_lo (le_of_lt hDb_pos))
  have h2 : ⌊((↑e : ℚ) + 2 ^ (D - b - 1)) / 2 ^ (D - b)⌋ < 1 :=
    Int.floor_lt.mpr ((div_lt_one hDb_pos).mpr hnum_hi)
  omega

end EncodeDecode

-- The coefficient modulus `q p = 2 ^ D p`, from the spec.
open Spec.FrodoKEM (q)

/-- The `.val` of `ec p k + e` in `ZMod (q p)` is congruent to `k * 2^(D-B) + e`
    modulo `2^D`: there is an integer `m` with
    `(ec p k + e).val = k * 2^(D p - B p) + e - 2^(D p) * m`. -/
private theorem ec_val_cong (p : SecurityLevel) (k : ℕ) (e : ℤ) :
    ∃ m : ℤ, ((Spec.FrodoKEM.ec p k + (↑e : ZMod (q p))).val : ℤ) =
      ↑(k * 2 ^ (D p - B p)) + e - ↑(2 ^ D p : ℕ) * m := by
  set c := Spec.FrodoKEM.ec p k + (↑e : ZMod (q p)) with hc
  have hec : Spec.FrodoKEM.ec p k = (↑(k * 2 ^ (D p - B p)) : ZMod (q p)) := by
    unfold Spec.FrodoKEM.ec; push_cast; ring
  have hdvd : (↑(2 ^ D p : ℕ) : ℤ) ∣ (↑(k * 2 ^ (D p - B p)) + e - ↑c.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    rw [sub_eq_zero, ZMod.natCast_zmod_val, hec.symm]
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨m, by linarith⟩

/-- **Lemma 1** ([CIC, Lemma 1]): Correctness of encode/decode under small errors.

    For any message `k < 2 ^ B p` and integer error `e` with
    `-q/2^(B+1) ≤ e < q/2^(B+1)`, decoding the encoded value plus the error recovers
    the original: `dc(ec(k) + e) = k`. Stated directly about the spec's
    `Spec.FrodoKEM.ec`/`Spec.FrodoKEM.dc`.

    Reference: https://cic.iacr.org/p/2/3/25/pdf -/
theorem ec_dc_correctness (p : SecurityLevel) (k : ℕ) (e : ℤ)
    (hk : k < 2 ^ B p)
    (he_lo : -((q p / 2 ^ (B p + 1) : ℕ) : ℤ) ≤ e)
    (he_hi : e < ((q p / 2 ^ (B p + 1) : ℕ) : ℤ)) :
    Spec.FrodoKEM.dc p (Spec.FrodoKEM.ec p k + e) = k := by
  have hBD : B p + 1 ≤ D p := by cases p <;> decide
  have hbound : (q p / 2 ^ (B p + 1) : ℕ) = 2 ^ (D p - B p - 1) := by
    simp only [Spec.FrodoKEM.q]; exact Nat.pow_div hBD (by norm_num)
  rw [hbound] at he_lo he_hi
  obtain ⟨m, hv_eq⟩ := ec_val_cong p k e
  set c := Spec.FrodoKEM.ec p k + (↑e : ZMod (q p)) with hc
  have hfloor : ⌊(c.val : ℚ) * ((2 : ℚ) ^ B p / (2 : ℚ) ^ D p) + 1 / 2⌋
      = ↑k - m * ↑(2 ^ B p : ℕ) :=
    floor_rounding_exact (D p) c.val k (B p) m e hBD hv_eq he_lo he_hi
  have hge : (0 : ℤ) ≤ ↑k - m * ↑(2 ^ B p : ℕ) := by
    rw [← hfloor]; exact Int.floor_nonneg.mpr (by positivity)
  simp only [Spec.FrodoKEM.dc, Aeneas.rat_round, Spec.FrodoKEM.q, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (↑c.val * 2 ^ B p / 2 ^ D p + 1 / 2 : ℚ)
        = ↑c.val * (2 ^ B p / 2 ^ D p) + 1 / 2 from by ring, hfloor]
  -- goal: (↑k - m * ↑(2 ^ B p)).toNat % 2 ^ B p = k ; the floor `↑k - m·2^B ≥ 0`
  -- reduces mod `2^B` to `k` since `0 ≤ k < 2^B`.
  have h1 : ((↑k - m * ↑(2 ^ B p : ℕ) : ℤ).toNat : ℤ) % (↑(2 ^ B p : ℕ) : ℤ) = (k : ℤ) := by
    rw [Int.toNat_of_nonneg hge,
      show (↑k - m * ↑(2 ^ B p : ℕ) : ℤ) = ↑k + (-m) * ↑(2 ^ B p : ℕ) from by ring,
      Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg k) (by exact_mod_cast hk)
  omega

/-- **ZMod version of Lemma 1**: correctness under small mod-`q` errors. If the
    centered representative of `ε : ZMod (q p)` is small —
    `min(ε.val, q - ε.val) < q / 2^(B+1)` — then `dc(ec(k) + ε) = k`. Picks the
    centered integer lift of `ε` and applies `ec_dc_correctness`. -/
theorem ec_dc_correctness_zmod (p : SecurityLevel) (k : ℕ) (hk : k < 2 ^ B p)
    (ε : ZMod (q p))
    (hε : min ε.val (q p - ε.val) < q p / 2 ^ (B p + 1)) :
    Spec.FrodoKEM.dc p (Spec.FrodoKEM.ec p k + ε) = k := by
  haveI : NeZero (q p) := ⟨by simp only [Spec.FrodoKEM.q]; positivity⟩
  set threshold := q p / 2 ^ (B p + 1)
  by_cases hle : ε.val < threshold
  · -- ε.val < threshold: take the non-negative lift e = ε.val
    have hε_cast : ε = (↑(ε.val : ℤ) : ZMod (q p)) := by simp
    rw [hε_cast]
    apply ec_dc_correctness p k (ε.val : ℤ) hk
    · have : 0 ≤ (ε.val : ℤ) := Int.natCast_nonneg _
      linarith
    · exact_mod_cast hle
  · -- ε.val ≥ threshold, so q - ε.val < threshold: take the negative lift e = ε.val - q
    push Not at hle
    have hqε : q p - ε.val < threshold := by omega
    have hε_cast : ε = (↑((ε.val : ℤ) - ↑(q p)) : ZMod (q p)) := by
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, sub_zero]
    rw [hε_cast]
    apply ec_dc_correctness p k ((ε.val : ℤ) - ↑(q p)) hk
    · have hval_lt : ε.val < q p := ZMod.val_lt ε
      omega
    · have hval_lt : ε.val < q p := ZMod.val_lt ε
      omega

/-- **Failure implies large error**: the contrapositive of `ec_dc_correctness_zmod`.
    If decoding fails (`dc(ec(k) + ε) ≠ k`) then the centered mod-`q` error lies in
    the failure tail `min(ε.val, q - ε.val) ≥ q / 2^(B+1)` — exactly the summation
    region of `exactFailureTailWeight`. -/
theorem dc_failure_implies_large_error (p : SecurityLevel) (k : ℕ) (hk : k < 2 ^ B p)
    (ε : ZMod (q p))
    (hfail : Spec.FrodoKEM.dc p (Spec.FrodoKEM.ec p k + ε) ≠ k) :
    q p / 2 ^ (B p + 1) ≤ min ε.val (q p - ε.val) := by
  by_contra h
  push Not at h
  exact hfail (ec_dc_correctness_zmod p k hk ε h)

section ErrorDistribution

variable (p : SecurityLevel)

/-- Weight of integer `k` in the error distribution χ.
    Equals `P_X[|k|]` when `|k| ≤ d`, and `0` otherwise.
    The probability of sampling `k` is `χ_weight p k / 2^16`. -/
def χ_weight (k : ℤ) : ℕ :=
  if h : k.natAbs ≤ d p then
    -- `P_X p : Vector ℕ (d p + 1)`, so the index bound is `k.natAbs < d p + 1`.
    (P_X p)[k.natAbs]'(by omega)
  else
    0

/-! ### Basic Properties -/

/-- Symmetry: the error distribution is invariant under negation. -/
@[simp]
theorem χ_weight_symm (k : ℤ) : χ_weight p (-k) = χ_weight p k := by
  simp [χ_weight, Int.natAbs_neg]

/-- The weight is zero for values outside the support `[-d, d]`. -/
theorem χ_weight_zero_outside (k : ℤ) (h : k.natAbs > d p) :
    χ_weight p k = 0 := by
  unfold χ_weight; exact dif_neg (by omega)

/-- For `|k| ≤ d`, the weight equals the corresponding `P_X` entry. -/
theorem χ_weight_eq_P_X (k : ℤ) (h : k.natAbs ≤ d p) :
    χ_weight p k = (P_X p)[k.natAbs]'(by omega) := by
  unfold χ_weight; simp [h]

/-- The weight of 0 equals `P_X[0]`. -/
theorem χ_weight_at_zero :
    χ_weight p 0 = (P_X p)[0]'(by omega) := by
  exact χ_weight_eq_P_X p 0 (by omega)

/-- The weight at 0 is positive for all parameter sets. -/
theorem χ_weight_zero_pos : 0 < χ_weight p 0 := by
  cases p <;> native_decide

/-! ### Normalization -/

/-- Total weight equals `2^16 = 65536`.
    Since probability = weight / 2^16, this means probabilities sum to 1.
    Expressed as: `P_X[0] + 2 * (P_X[1] + ⋯ + P_X[d]) = 2^16`. -/
theorem χ_weight_total :
    χ_weight p 0 + 2 * (Finset.range (d p)).sum (fun i => χ_weight p (↑(i + 1))) = 2 ^ 16 := by
  cases p <;> native_decide

/-! ### Concrete Values -/

example : χ_weight .SL640 0 = 9288 := by native_decide
example : χ_weight .SL640 1 = 8720 := by native_decide
example : χ_weight .SL640 (-1) = 8720 := by native_decide
example : χ_weight .SL640 12 = 1 := by native_decide
example : χ_weight .SL640 13 = 0 := by native_decide

example : χ_weight .SL976 0 = 11278 := by native_decide
example : χ_weight .SL976 5 = 1101 := by native_decide
example : χ_weight .SL976 (-5) = 1101 := by native_decide

example : χ_weight .SL1344 0 = 18286 := by native_decide
example : χ_weight .SL1344 6 = 2 := by native_decide
example : χ_weight .SL1344 7 = 0 := by native_decide

/-! ### Full support sum and PMF construction -/

/-- Sum of weights over the full support `{-d, ..., d}` equals `2^16 = 65536`. -/
theorem χ_weight_sum :
    (Finset.Icc (-(d p : ℤ)) (d p)).sum (fun k => χ_weight p k) = 2 ^ 16 := by
  cases p <;> native_decide

/-- The FrodoKEM error distribution χ as a formal probability mass function on ℤ.
    For each integer `k`, the probability is `χ_weight p k / 2^16`. -/
noncomputable def χ_pmf : PMF ℤ :=
  PMF.ofFinset
    (fun k => (χ_weight p k : ENNReal) / 2 ^ 16)
    (Finset.Icc (-(d p : ℤ)) (d p))
    (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      suffices h : (Finset.Icc (-(d p : ℤ)) (d p)).sum
          (fun k => (χ_weight p k : ENNReal)) = 2 ^ 16 by
        rw [h]; exact ENNReal.mul_inv_cancel (by positivity) (by norm_num)
      exact_mod_cast χ_weight_sum p)
    (by
      intro k hk
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      have : k.natAbs > d p := by omega
      simp [χ_weight_zero_outside p k this])

/-! ### Mean and Variance -/

/-- The weighted first moment: `Σ_{k=-d}^{d} k * χ_weight(p, k)`.
    This is `2^16 * E[X]`, i.e. the mean times the normalizing constant. -/
def χ_first_moment : ℤ :=
  (Finset.Icc (-(d p : ℤ)) (d p)).sum (fun k => k * χ_weight p k)

/-- **Mean is zero**: the weighted first moment vanishes by symmetry.
    The involution `k ↦ -k` pairs each term `k · w(k)` with `-k · w(-k) = -k · w(k)`,
    and these cancel since `w(-k) = w(k)`. -/
theorem χ_first_moment_eq_zero : χ_first_moment p = 0 := by
  unfold χ_first_moment
  apply Finset.sum_involution (fun k _ => -k)
  · -- Cancellation: k * w(k) + (-k) * w(-k) = 0
    intro k _
    simp only [χ_weight_symm, neg_mul, add_neg_cancel]
  · -- The involution has no fixed points (unless k = 0)
    intro k _ hk
    simp only [ne_eq]
    intro heq
    have : k = 0 := by linarith
    simp [this] at hk
  · -- Involution: -(-k) = k
    intro k _
    exact neg_neg k
  · -- Closure: -k ∈ {-d, ..., d} when k ∈ {-d, ..., d}
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨by linarith, by linarith⟩

/-- The weighted second moment: `Σ_{k=-d}^{d} k² * χ_weight(p, k)`.
    This is `2^16 * E[X²]`. Since the mean is zero, `E[X²] = Var(X)`,
    so the variance is `χ_second_moment p / 2^16`. -/
def χ_second_moment : ℕ :=
  (Finset.Icc (-(d p : ℤ)) (d p)).sum (fun k => (k ^ 2).toNat * χ_weight p k)

-- Concrete second moments (variance numerators).
example : χ_second_moment .SL640 = 519160 := by native_decide
example : χ_second_moment .SL976 = 352072 := by native_decide
example : χ_second_moment .SL1344 = 133854 := by native_decide

/-! #### Variance matches the FrodoKEM specification's σ values

The FrodoKEM specification gives approximate standard deviations
σ = 2.8, 2.3, 1.4 for the three parameter sets ([ISO, Table A.1]).
We define the exact variance `χ_var p = χ_second_moment p / 2^16`
and prove `(σ - 0.05)² < χ_var p < (σ + 0.05)²`, confirming that the
spec's one-decimal-place σ values are consistent with the distribution
tables. -/

/-- The exact variance of the error distribution χ.
    Since E[X] = 0 (by `χ_first_moment_eq_zero`), we have
    `Var(X) = E[X²] = χ_second_moment p / 2^16`. -/
noncomputable def χ_var : ℝ := (χ_second_moment p : ℝ) / 2 ^ 16

/-- SL640: exact second moment = 519160. -/
theorem χ_second_moment_640 : χ_second_moment .SL640 = 519160 := by native_decide

/-- SL976: exact second moment = 352072. -/
theorem χ_second_moment_976 : χ_second_moment .SL976 = 352072 := by native_decide

/-- SL1344: exact second moment = 133854. -/
theorem χ_second_moment_1344 : χ_second_moment .SL1344 = 133854 := by native_decide

/-- SL640: σ² ∈ (2.75², 2.85²), i.e., σ rounds to **2.8**. -/
theorem χ_sigma_640 :
    (2.75 : ℝ) ^ 2 < χ_var .SL640 ∧ χ_var .SL640 < (2.85 : ℝ) ^ 2 := by
  unfold χ_var; rw [χ_second_moment_640]; constructor
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 16)]; norm_num
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 16)]; norm_num

/-- SL976: σ² ∈ (2.25², 2.35²), i.e., σ rounds to **2.3**. -/
theorem χ_sigma_976 :
    (2.25 : ℝ) ^ 2 < χ_var .SL976 ∧ χ_var .SL976 < (2.35 : ℝ) ^ 2 := by
  unfold χ_var; rw [χ_second_moment_976]; constructor
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 16)]; norm_num
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 16)]; norm_num

/-- SL1344: σ² ∈ (1.35², 1.45²), i.e., σ rounds to **1.4**. -/
theorem χ_sigma_1344 :
    (1.35 : ℝ) ^ 2 < χ_var .SL1344 ∧ χ_var .SL1344 < (1.45 : ℝ) ^ 2 := by
  unfold χ_var; rw [χ_second_moment_1344]; constructor
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 16)]; norm_num
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 16)]; norm_num


/-! ### Connection to Mathlib's integral (expected value) -/

/-- The support of χ_pmf is finite. -/
theorem χ_pmf_support_finite : (χ_pmf p).support.Finite := by
  apply Set.Finite.subset (Finset.Icc (-(d p : ℤ)) (d p)).finite_toSet
  intro k hk
  rw [PMF.mem_support_iff] at hk
  by_contra h
  simp only [Finset.mem_coe, Finset.mem_Icc] at h
  push Not at h
  have : k.natAbs > d p := by omega
  simp [χ_pmf, PMF.ofFinset_apply, χ_weight_zero_outside p k this] at hk

/-- The identity function ℤ → ℝ is integrable w.r.t. χ_pmf.toMeasure.
    This holds because the PMF has finite support. -/
theorem χ_integrable_id :
    MeasureTheory.Integrable (fun k : ℤ => (k : ℝ)) (χ_pmf p).toMeasure := by
  rw [← PMF.restrict_toMeasure_support (χ_pmf p)]
  exact MeasureTheory.IntegrableOn.of_finite (χ_pmf_support_finite p)

/-- **E[X] = 0**: The expected value (mean) of the error distribution is zero,
    proved using Mathlib's Bochner integral. -/
theorem χ_mean_eq_zero :
    ∫ k : ℤ, (k : ℝ) ∂(χ_pmf p).toMeasure = 0 := by
  rw [PMF.integral_eq_tsum _ _ (χ_integrable_id p)]
  -- Goal: ∑' k, (χ_pmf p k).toReal • (k : ℝ) = 0
  -- Convert tsum to a finite sum over the support, then use symmetry
  have hfin := χ_pmf_support_finite p
  rw [tsum_eq_sum (s := hfin.toFinset) (by
    intro k hk
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hk
    simp [hk])]
  apply Finset.sum_involution (fun k _ => -k)
  · -- Cancellation: f(k) + f(-k) = 0
    intro k _
    have : χ_pmf p (-k) = χ_pmf p k := by
      simp [χ_pmf, PMF.ofFinset_apply, χ_weight_symm]
    simp [this, smul_eq_mul]
  · -- No fixed points with nonzero contribution
    intro k _ hk
    simp only [ne_eq, smul_eq_mul] at hk
    intro heq
    have : k = 0 := by linarith
    simp [this] at hk
  · -- Involution: -(-k) = k
    intro k _
    exact neg_neg k
  · -- Closure: -k ∈ support when k ∈ support
    intro k hk
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff] at hk ⊢
    rwa [show χ_pmf p (-k) = χ_pmf p k from by
      simp [χ_pmf, PMF.ofFinset_apply, χ_weight_symm]]

/-- Each PMF value, as a real number, equals χ_weight / 2^16. -/
private lemma χ_pmf_apply_toReal (k : ℤ) :
    (χ_pmf p k).toReal = (χ_weight p k : ℝ) / 2 ^ 16 := by
  simp only [χ_pmf, PMF.ofFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Casting helper: `(k²).toNat` cast to ℝ equals `(k : ℝ)²`. -/
private lemma sq_toNat_cast_real (k : ℤ) : (((k ^ 2).toNat : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
  exact_mod_cast Int.toNat_of_nonneg (sq_nonneg k)

/-- The second moment cast to ℝ equals the real-valued weighted sum of k². -/
private lemma χ_second_moment_eq_real_sum :
    (χ_second_moment p : ℝ) =
      (Finset.Icc (-(d p : ℤ)) (d p)).sum (fun k => (k : ℝ) ^ 2 * (χ_weight p k : ℝ)) := by
  unfold χ_second_moment
  push_cast
  congr 1; ext k
  rw [sq_toNat_cast_real, mul_comm]

/-- k² is integrable w.r.t. χ_pmf.toMeasure (finite support). -/
theorem χ_integrable_sq :
    MeasureTheory.Integrable (fun k : ℤ => ((k : ℝ) ^ 2)) (χ_pmf p).toMeasure := by
  rw [← PMF.restrict_toMeasure_support (χ_pmf p)]
  exact MeasureTheory.IntegrableOn.of_finite (χ_pmf_support_finite p)

/-- The function `k ↦ (k : ℝ)` is AEMeasurable w.r.t. χ_pmf.toMeasure. -/
theorem χ_aemeasurable_id :
    AEMeasurable (fun k : ℤ => (k : ℝ)) (χ_pmf p).toMeasure :=
  (χ_integrable_id p).aemeasurable

/-- **Var[X] = χ_second_moment / 2^16**: the Mathlib variance of the error distribution
    equals the weighted second moment divided by the normalizing constant.

    Since E[X] = 0, we have `Var[X] = E[X²]`, which we compute as a tsum and
    then convert to a finite sum matching `χ_second_moment`. -/
theorem χ_variance_eq :
    ProbabilityTheory.variance (fun k : ℤ => (k : ℝ)) (χ_pmf p).toMeasure =
      χ_second_moment p / 2 ^ 16 := by
  -- Since E[X] = 0, Var[X] = E[X²]
  rw [ProbabilityTheory.variance_of_integral_eq_zero (χ_aemeasurable_id p)
    (χ_mean_eq_zero p)]
  -- Now goal is: ∫ k, (k : ℝ)^2 ∂χ_pmf.toMeasure = χ_second_moment p / 2^16
  rw [PMF.integral_eq_tsum _ _ (χ_integrable_sq p)]
  -- Convert tsum to finite sum over the support
  have hfin := χ_pmf_support_finite p
  rw [tsum_eq_sum (s := hfin.toFinset) (by
    intro k hk
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hk
    simp [hk])]
  -- Convert sum from support to Icc (-d, d)
  have hsub : hfin.toFinset ⊆ Finset.Icc (-(d p : ℤ)) (d p) := by
    intro k hk
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff] at hk
    simp only [Finset.mem_Icc]
    by_contra h; push Not at h
    have : k.natAbs > d p := by omega
    exact hk (by simp [χ_pmf, PMF.ofFinset_apply, χ_weight_zero_outside p k this])
  rw [Finset.sum_subset hsub (by
    intro k _ hk
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hk
    simp [hk])]
  -- Expand (χ_pmf p k).toReal and simplify
  simp_rw [smul_eq_mul, χ_pmf_apply_toReal]
  -- Factor out / 2^16 and match with χ_second_moment
  rw [show (Finset.Icc (-(d p : ℤ)) (d p)).sum
      (fun k => (χ_weight p k : ℝ) / 2 ^ 16 * (k : ℝ) ^ 2) =
      (Finset.Icc (-(d p : ℤ)) (d p)).sum
      (fun k => (k : ℝ) ^ 2 * (χ_weight p k : ℝ)) / 2 ^ 16 from by
    rw [Finset.sum_div]; congr 1; ext k; ring]
  rw [χ_second_moment_eq_real_sum]


/-! ### Product Distribution -/

/-- Weight of integer `n` in the product distribution X·Y, where X, Y ~ χ independently.
    `P(X·Y = n) = χ_prod_weight p n / 2^32`.
    Computed as `Σ_{k,j ∈ [-d,d], k·j = n} χ_weight(k) · χ_weight(j)`. -/
def χ_prod_weight (n : ℤ) : ℕ :=
  (Finset.Icc (-(d p : ℤ)) (d p)).sum fun k =>
    (Finset.Icc (-(d p : ℤ)) (d p)).sum fun j =>
      if k * j = n then χ_weight p k * χ_weight p j else 0

/-- Symmetry: the product distribution is symmetric. -/
@[simp]
theorem χ_prod_weight_symm (n : ℤ) : χ_prod_weight p (-n) = χ_prod_weight p n := by
  simp only [χ_prod_weight]
  congr 1; ext k
  exact Finset.sum_equiv ⟨(- ·), (- ·), neg_neg, neg_neg⟩
    (by intro j; simp only [Equiv.coe_fn_mk, Finset.mem_Icc]; constructor <;> omega)
    (by intro j _; simp only [Equiv.coe_fn_mk, mul_neg, neg_eq_iff_eq_neg, χ_weight_symm])

/-- The product weight is zero outside `{-d², ..., d²}`. -/
theorem χ_prod_weight_zero_outside (n : ℤ) (h : n.natAbs > (d p) ^ 2) :
    χ_prod_weight p n = 0 := by
  simp only [χ_prod_weight]
  apply Finset.sum_eq_zero; intro k hk
  apply Finset.sum_eq_zero; intro j hj
  simp only [Finset.mem_Icc] at hk hj
  rw [if_neg]; intro heq
  have : (k * j).natAbs ≤ (d p) ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Total weight of the product distribution equals `(2^16)² = 2^32`. -/
theorem χ_prod_weight_sum :
    (Finset.Icc (-(↑(d p) ^ 2 : ℤ)) (↑(d p) ^ 2)).sum (χ_prod_weight p) = 2 ^ 32 := by
  cases p <;> native_decide

section ConcreteProductValues

-- SL640 (d = 12, d² = 144)
example : χ_prod_weight .SL640 0 = 1131129792 := by native_decide
example : χ_prod_weight .SL640 1 = 152076800 := by native_decide
example : χ_prod_weight .SL640 (-1) = 152076800 := by native_decide
example : χ_prod_weight .SL640 144 = 2 := by native_decide

-- SL976 (d = 10, d² = 100)
example : χ_prod_weight .SL976 0 = 1351036732 := by native_decide
example : χ_prod_weight .SL976 1 = 211233458 := by native_decide
example : χ_prod_weight .SL976 100 = 2 := by native_decide

-- SL1344 (d = 6, d² = 36)
example : χ_prod_weight .SL1344 0 = 2062404796 := by native_decide
example : χ_prod_weight .SL1344 1 = 410124800 := by native_decide
example : χ_prod_weight .SL1344 36 = 8 := by native_decide

end ConcreteProductValues

/-- The weighted second moment of the product distribution, computed as a double sum:
    `Σ_{k,j ∈ [-d,d]} (k·j)² · χ_weight(k) · χ_weight(j)`.
    This equals `χ_second_moment p ^ 2` since `E[(XY)²] = E[X²] · E[Y²]`
    for independent random variables. -/
def χ_prod_second_moment : ℕ :=
  (Finset.Icc (-(d p : ℤ)) (d p)).sum fun k =>
    (Finset.Icc (-(d p : ℤ)) (d p)).sum fun j =>
      ((k * j) ^ 2).toNat * χ_weight p k * χ_weight p j

-- The second moment of X·Y equals (second moment of X)² = (second moment of Y)²,
-- confirming E[(XY)²] = E[X²]·E[Y²] for independent X, Y.
example : χ_prod_second_moment .SL640 = χ_second_moment .SL640 ^ 2 := by
  native_decide
example : χ_prod_second_moment .SL976 = χ_second_moment .SL976 ^ 2 := by
  native_decide
example : χ_prod_second_moment .SL1344 = χ_second_moment .SL1344 ^ 2 := by
  native_decide

/-- The product distribution X·Y as a formal probability mass function on ℤ.
    For each integer `n`, the probability is `χ_prod_weight p n / 2^32`. -/
noncomputable def χ_prod_pmf : PMF ℤ :=
  PMF.ofFinset
    (fun n => (χ_prod_weight p n : ENNReal) / 2 ^ 32)
    (Finset.Icc (-(↑(d p) ^ 2 : ℤ)) (↑(d p) ^ 2))
    (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      suffices h : (Finset.Icc (-(↑(d p) ^ 2 : ℤ)) (↑(d p) ^ 2)).sum
          (fun n => (χ_prod_weight p n : ENNReal)) = 2 ^ 32 by
        rw [h]; exact ENNReal.mul_inv_cancel (by positivity) (by norm_num)
      exact_mod_cast χ_prod_weight_sum p)
    (by
      intro n hn
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      have : n.natAbs > (d p) ^ 2 := by
        have := Nat.cast_pow (α := ℤ) (d p) 2
        omega
      simp [χ_prod_weight_zero_outside p n this])

/-- The weighted first moment of the product distribution is zero, by symmetry.
    Via the involution `n ↦ -n` and `χ_prod_weight_symm`. -/
def χ_prod_first_moment : ℤ :=
  (Finset.Icc (-(↑(d p) ^ 2 : ℤ)) (↑(d p) ^ 2)).sum
    (fun n => n * χ_prod_weight p n)

theorem χ_prod_first_moment_eq_zero : χ_prod_first_moment p = 0 := by
  unfold χ_prod_first_moment
  apply Finset.sum_involution (fun n _ => -n)
  · intro n _
    simp only [χ_prod_weight_symm, neg_mul, add_neg_cancel]
  · intro n _ hn heq
    have : n = 0 := by linarith
    simp [this] at hn
  · intro n _
    exact neg_neg n
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨by linarith, by linarith⟩

/-- The support of χ_prod_pmf is finite. -/
theorem χ_prod_pmf_support_finite : (χ_prod_pmf p).support.Finite := by
  apply Set.Finite.subset (Finset.Icc (-(↑(d p) ^ 2 : ℤ)) (↑(d p) ^ 2)).finite_toSet
  intro n hn
  rw [PMF.mem_support_iff] at hn
  by_contra h
  simp only [Finset.mem_coe, Finset.mem_Icc] at h
  push Not at h
  have : n.natAbs > (d p) ^ 2 := by
    have := Nat.cast_pow (α := ℤ) (d p) 2
    omega
  simp [χ_prod_pmf, PMF.ofFinset_apply, χ_prod_weight_zero_outside p n this] at hn

/-- The identity function ℤ → ℝ is integrable w.r.t. χ_prod_pmf.toMeasure. -/
theorem χ_prod_integrable_id :
    MeasureTheory.Integrable (fun n : ℤ => (n : ℝ)) (χ_prod_pmf p).toMeasure := by
  rw [← PMF.restrict_toMeasure_support (χ_prod_pmf p)]
  exact MeasureTheory.IntegrableOn.of_finite (χ_prod_pmf_support_finite p)

/-- **E[X·Y] = 0**: The expected value of the product distribution is zero,
    proved using Mathlib's Bochner integral. -/
theorem χ_prod_mean_eq_zero :
    ∫ n : ℤ, (n : ℝ) ∂(χ_prod_pmf p).toMeasure = 0 := by
  rw [PMF.integral_eq_tsum _ _ (χ_prod_integrable_id p)]
  have hfin := χ_prod_pmf_support_finite p
  rw [tsum_eq_sum (s := hfin.toFinset) (by
    intro n hn
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hn
    simp [hn])]
  apply Finset.sum_involution (fun n _ => -n)
  · intro n _
    have : χ_prod_pmf p (-n) = χ_prod_pmf p n := by
      simp [χ_prod_pmf, PMF.ofFinset_apply, χ_prod_weight_symm]
    simp [this, smul_eq_mul]
  · intro n _ hn heq
    have : n = 0 := by linarith
    simp [this] at hn
  · intro n _
    exact neg_neg n
  · intro n hn
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff] at hn ⊢
    rwa [show χ_prod_pmf p (-n) = χ_prod_pmf p n from by
      simp [χ_prod_pmf, PMF.ofFinset_apply, χ_prod_weight_symm]]

end ErrorDistribution

/-! ### Discrete Convolution of Weight Functions -/

section Convolution

/-! We define discrete convolution of "weight functions" `w : ℤ → ℕ` that have
    finite support contained in `{-s, ..., s}` for some bound `s : ℕ`.

    If `w₁` has support bound `s₁` and total weight `T₁`, and `w₂` has support
    bound `s₂` and total weight `T₂`, then `conv_weight w₁ s₁ w₂` has:
    - support contained in `{-(s₁+s₂), ..., s₁+s₂}` (given that `w₂` vanishes
      outside `[-s₂, s₂]`)
    - total weight `T₁ * T₂`

    We also define iterated convolution `iter_conv_weight w s m` for the sum of
    `m` i.i.d. copies, with support bound `m * s` and total weight `T^m`. -/

/-- Discrete convolution of two weight functions.
    `(conv_weight w₁ s₁ w₂) n = Σ_{k ∈ [-s₁, s₁]} w₁(k) · w₂(n - k)`.

    The parameter `s₁` is a support bound for `w₁`: the sum ranges over `[-s₁, s₁]`,
    so values of `w₁` outside this range do not contribute.

    If `P(X = k) = w₁(k) / T₁` and `P(Y = k) = w₂(k) / T₂` independently,
    then `P(X + Y = n) = conv_weight w₁ s₁ w₂ n / (T₁ · T₂)`. -/
def conv_weight (w₁ : ℤ → ℕ) (s₁ : ℕ) (w₂ : ℤ → ℕ) (n : ℤ) : ℕ :=
  (Finset.Icc (-(s₁ : ℤ)) s₁).sum fun k => w₁ k * w₂ (n - k)

/-- Iterated convolution: the weight function for the sum of `m` i.i.d. copies.
    - `iter_conv_weight w s 0 = δ₀` (point mass at 0, weight 1)
    - `iter_conv_weight w s (m+1) = conv_weight (iter_conv_weight w s m) (m*s) w`

    The support bound of the m-fold convolution is `m * s`. -/
def iter_conv_weight (w : ℤ → ℕ) (s : ℕ) : ℕ → ℤ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => conv_weight (iter_conv_weight w s m) (m * s) w n

/-! #### Support Bound -/

/-- Convolution is zero outside `{-(s₁ + s₂), ..., s₁ + s₂}`. -/
theorem conv_weight_zero_outside
    (w₁ : ℤ → ℕ) (s₁ : ℕ) (w₂ : ℤ → ℕ) (s₂ : ℕ)
    (hw₂ : ∀ k : ℤ, k.natAbs > s₂ → w₂ k = 0)
    (n : ℤ) (hn : n.natAbs > s₁ + s₂) :
    conv_weight w₁ s₁ w₂ n = 0 := by
  simp only [conv_weight]
  apply Finset.sum_eq_zero; intro k hk
  simp only [Finset.mem_Icc] at hk
  suffices h : w₂ (n - k) = 0 by simp [h]
  apply hw₂; omega

/-- Iterated convolution is zero outside `{-(m*s), ..., m*s}`. -/
theorem iter_conv_weight_zero_outside
    (w : ℤ → ℕ) (s : ℕ) (hw : ∀ k : ℤ, k.natAbs > s → w k = 0)
    (m : ℕ) (n : ℤ) (hn : n.natAbs > m * s) :
    iter_conv_weight w s m n = 0 := by
  induction m with
  | zero => simp [iter_conv_weight] at hn ⊢; omega
  | succ m ih =>
    simp only [iter_conv_weight]
    apply conv_weight_zero_outside _ _ _ s hw
    have : (m + 1) * s = m * s + s := by ring
    omega

/-! #### Total Weight (Normalization) -/

/-- Shifting the summation index by a constant preserves the sum,
    provided the weight function vanishes outside `[-s₂, s₂]`. -/
private theorem sum_shift_eq
    (w : ℤ → ℕ) (s₁ s₂ : ℕ)
    (hw : ∀ k : ℤ, k.natAbs > s₂ → w k = 0) (k : ℤ) (hk : k ∈ Finset.Icc (-(s₁ : ℤ)) s₁) :
    (Finset.Icc (-(↑(s₁ + s₂) : ℤ)) (↑(s₁ + s₂))).sum (fun n => w (n - k)) =
      (Finset.Icc (-(s₂ : ℤ)) s₂).sum w := by
  simp only [Finset.mem_Icc] at hk
  -- Step 1: Restrict to [k-s₂, k+s₂] ⊆ [-(s₁+s₂), s₁+s₂] — terms outside vanish
  have hsub : Finset.Icc (k - s₂) (k + s₂) ⊆
      Finset.Icc (-(↑(s₁ + s₂) : ℤ)) (↑(s₁ + s₂)) := by
    intro n hn; simp only [Finset.mem_Icc] at hn ⊢; push_cast; omega
  rw [← Finset.sum_subset hsub (by
    intro n _ hns
    simp only [Finset.mem_Icc, not_and_or, not_le] at hns
    apply hw; omega)]
  -- Step 2: Bijection n ↦ n-k from [k-s₂, k+s₂] to [-s₂, s₂]
  apply Finset.sum_nbij' (· - k) (· + k)
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro n _; omega
  · intro j _; omega
  · intro _ _; rfl

/-- The total weight of a convolution is the product of the individual total weights.

    If `Σ w₁(k) = T₁` and `Σ w₂(k) = T₂` (over their respective supports),
    then `Σ conv_weight(n) = T₁ · T₂` (over the combined support). -/
theorem conv_weight_sum
    (w₁ : ℤ → ℕ) (s₁ : ℕ) (w₂ : ℤ → ℕ) (s₂ : ℕ)
    (hw₂ : ∀ k : ℤ, k.natAbs > s₂ → w₂ k = 0)
    (T₁ T₂ : ℕ)
    (hT₁ : (Finset.Icc (-(s₁ : ℤ)) s₁).sum w₁ = T₁)
    (hT₂ : (Finset.Icc (-(s₂ : ℤ)) s₂).sum w₂ = T₂) :
    (Finset.Icc (-(↑(s₁ + s₂) : ℤ)) (↑(s₁ + s₂))).sum (conv_weight w₁ s₁ w₂) = T₁ * T₂ := by
  -- Expand conv_weight, swap sum order, factor out w₁(k)
  simp only [conv_weight]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  -- Replace each inner sum Σ_n w₂(n-k) with T₂
  rw [show (Finset.Icc (-(s₁ : ℤ)) s₁).sum (fun k => w₁ k *
        (Finset.Icc (-(↑(s₁ + s₂) : ℤ)) ↑(s₁ + s₂)).sum fun n => w₂ (n - k)) =
      (Finset.Icc (-(s₁ : ℤ)) s₁).sum (fun k => w₁ k * T₂) from
    Finset.sum_congr rfl (fun k hk => by rw [sum_shift_eq w₂ s₁ s₂ hw₂ k hk, hT₂])]
  rw [← Finset.sum_mul, hT₁]

/-- Total weight of the iterated convolution: `T^m`. -/
theorem iter_conv_weight_sum
    (w : ℤ → ℕ) (s : ℕ) (hw : ∀ k : ℤ, k.natAbs > s → w k = 0)
    (T : ℕ) (hT : (Finset.Icc (-(s : ℤ)) s).sum w = T) (m : ℕ) :
    (Finset.Icc (-(↑(m * s) : ℤ)) (↑(m * s))).sum (iter_conv_weight w s m) = T ^ m := by
  induction m with
  | zero =>
    simp only [iter_conv_weight, Nat.zero_mul, Nat.cast_zero, neg_zero, pow_zero]
    simp [Finset.sum_ite_eq']
  | succ m ih =>
    rw [show (m + 1) * s = m * s + s from by ring, pow_succ]
    simp only [iter_conv_weight]
    exact conv_weight_sum _ _ _ _ hw _ _ ih hT

/-! #### Symmetry -/

/-- If both weight functions are symmetric, their convolution is symmetric. -/
theorem conv_weight_symm
    (w₁ : ℤ → ℕ) (s₁ : ℕ) (w₂ : ℤ → ℕ)
    (h₁ : ∀ k : ℤ, w₁ (-k) = w₁ k) (h₂ : ∀ k : ℤ, w₂ (-k) = w₂ k) (n : ℤ) :
    conv_weight w₁ s₁ w₂ (-n) = conv_weight w₁ s₁ w₂ n := by
  simp only [conv_weight]
  -- Bijection k ↦ -k on [-s₁, s₁]
  apply Finset.sum_nbij' (- ·) (- ·)
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k _; omega
  · intro k _; omega
  · intro k _
    -- w₁(-k) * w₂(-n - k) = w₁(k) * w₂(n - (-k))
    congr 1
    · exact (h₁ k).symm
    · rw [show -n - k = -(n + k) from by ring, show n - -k = n + k from by ring, h₂]

/-- If `w` is symmetric, the iterated convolution is symmetric. -/
theorem iter_conv_weight_symm
    (w : ℤ → ℕ) (s : ℕ) (hsymm : ∀ k : ℤ, w (-k) = w k) (m : ℕ) (n : ℤ) :
    iter_conv_weight w s m (-n) = iter_conv_weight w s m n := by
  induction m generalizing n with
  | zero => simp [iter_conv_weight]
  | succ m ih =>
    simp only [iter_conv_weight]
    exact conv_weight_symm _ _ _ ih hsymm n

end Convolution

/-! ### Decryption Error Weight -/

section DecryptionErrorWeight

variable (p : SecurityLevel)

/-- The decryption error weight for one ciphertext coefficient.
    Each decryption error coefficient is
      `e_ij = Σ_{l=1}^n S'_il·E_lj - Σ_{l=1}^n E'_il·S_lj + E''_ij`
    which is a sum of `2n` i.i.d. copies of `X·Y` (where `X, Y ~ χ`) plus one
    independent copy of `χ` (the sign flips don't change the distribution by symmetry).

    `P(e_ij = k) = χ_error_weight p k / ((2^32)^(2n) · 2^16)`. -/
def χ_error_weight (k : ℤ) : ℕ :=
  conv_weight
    (iter_conv_weight (χ_prod_weight p) ((d p) ^ 2) (2 * n p))
    (2 * n p * (d p) ^ 2)
    (χ_weight p)
    k

/-- Support bound for the decryption error weight: `2n·d² + d`. -/
private abbrev χ_error_support : ℕ := 2 * n p * (d p) ^ 2 + d p

/-- The error weight is zero outside `{-(2n·d² + d), ..., 2n·d² + d}`. -/
theorem χ_error_weight_zero_outside (k : ℤ)
    (hk : k.natAbs > χ_error_support p) :
    χ_error_weight p k = 0 :=
  conv_weight_zero_outside _ _ _ (d p) (χ_weight_zero_outside p) k hk

/-- Total weight of the error distribution: `(2^32)^(2n) · 2^16`. -/
theorem χ_error_weight_sum :
    (Finset.Icc (-(χ_error_support p : ℤ)) (χ_error_support p)).sum
      (χ_error_weight p) = (2 ^ 32) ^ (2 * n p) * 2 ^ 16 := by
  unfold χ_error_weight
  exact conv_weight_sum _ _ _ (d p) (χ_weight_zero_outside p)
    ((2 ^ 32) ^ (2 * n p)) (2 ^ 16)
    (iter_conv_weight_sum _ _ (χ_prod_weight_zero_outside p) (2 ^ 32)
      (by exact_mod_cast χ_prod_weight_sum p) (2 * n p))
    (χ_weight_sum p)

/-- The error weight is symmetric. -/
@[simp]
theorem χ_error_weight_symm (k : ℤ) :
    χ_error_weight p (-k) = χ_error_weight p k :=
  conv_weight_symm _ _ _
    (iter_conv_weight_symm _ _ (χ_prod_weight_symm p) (2 * n p))
    (χ_weight_symm p) k

end DecryptionErrorWeight

/-! ### List-Based Fast Convolution -/

section FastConvolution

/-! We define convolution on lists (coefficient sequences) and an n-fold
    convolution via repeated squaring. This enables efficient computation
    via `native_decide` for small-to-moderate parameter sizes.

    A weight function `w : ℤ → ℕ` with support `[-s, s]` is represented as
    a `List ℕ` of length `2s + 1`, where index `i` corresponds to value `i - s`.

    The key advantage over the function-based `iter_conv_weight` is that
    list convolution **tabulates** all values at each step, avoiding the
    exponential recomputation that function-based evaluation suffers from. -/

/-- Convolution of two coefficient lists (polynomial multiplication).
    If `l₁` has length `a` and `l₂` has length `b`, the result has
    length `a + b - 1` (or `0` if either input is empty).
    `result[i] = Σ_{j} l₁[j] * l₂[i - j]` where the sum ranges over
    valid indices. -/
def listConv (l₁ l₂ : List ℕ) : List ℕ :=
  if l₁.isEmpty ∨ l₂.isEmpty then []
  else
    (List.range (l₁.length + l₂.length - 1)).map fun i =>
      (List.range l₁.length).foldl (fun acc j =>
        if j ≤ i ∧ i - j < l₂.length then
          acc + l₁.getD j 0 * l₂.getD (i - j) 0
        else acc) 0

/-- N-fold convolution via binary method (repeated squaring).
    Computes `l^{⊛ m}` in `O(log m)` convolution steps instead of `m`. -/
def nfoldListConv (m : ℕ) (l : List ℕ) : List ℕ :=
  if m = 0 then [1]
  else if m = 1 then l
  else
    let half := nfoldListConv (m / 2) l
    let sq := listConv half half
    if m % 2 = 0 then sq
    else listConv sq l
termination_by m
decreasing_by omega

/-! #### Concrete Weight Lists -/

variable (p : SecurityLevel)

/-- The χ_weight distribution as a coefficient list of length `2d + 1`.
    Index `i` corresponds to integer value `i - d`. -/
def χ_weight_list : List ℕ :=
  (List.range (2 * d p + 1)).map fun i => χ_weight p (↑i - ↑(d p))

/-- The χ_prod_weight distribution as a coefficient list of length `2d² + 1`.
    Index `i` corresponds to integer value `i - d²`. -/
def χ_prod_weight_list : List ℕ :=
  (List.range (2 * (d p) ^ 2 + 1)).map fun i => χ_prod_weight p (↑i - ↑((d p) ^ 2))

/-- The full error weight distribution, computed via fast convolution.
    This is `nfoldListConv (2n) (χ_prod_weight_list p)` convolved with
    `χ_weight_list p`. -/
def χ_error_weight_list : List ℕ :=
  listConv (nfoldListConv (2 * n p) (χ_prod_weight_list p)) (χ_weight_list p)

/-! #### List length properties -/

theorem χ_weight_list_length : (χ_weight_list p).length = 2 * d p + 1 := by
  simp [χ_weight_list]

theorem χ_prod_weight_list_length : (χ_prod_weight_list p).length = 2 * (d p) ^ 2 + 1 := by
  simp [χ_prod_weight_list]

/-! #### Concrete examples -/

section ConcreteExamples

-- Basic list properties
example : (χ_weight_list .SL1344).length = 13 := by native_decide
example : (χ_prod_weight_list .SL1344).length = 73 := by native_decide

-- Weight list values match function values
example : (χ_weight_list .SL1344).getD 6 0 = χ_weight .SL1344 0 := by native_decide
example : (χ_weight_list .SL1344).getD 7 0 = χ_weight .SL1344 1 := by native_decide

-- List convolution: basic test
example : listConv [1, 2, 1] [1, 1] = [1, 3, 3, 1] := by native_decide

-- 2-fold convolution of χ_prod_weight for SL1344
-- Support 2*36 = 72, list length 2*72+1 = 145
example : (nfoldListConv 2 (χ_prod_weight_list .SL1344)).length = 145 := by native_decide

-- The center value of the 2-fold convolution (index 72)
-- should be Σ_k (χ_prod_weight 1344 k)²
example : (nfoldListConv 2 (χ_prod_weight_list .SL1344)).getD 72 0 =
    (Finset.Icc (-(36 : ℤ)) 36).sum (fun k => (χ_prod_weight .SL1344 k) ^ 2) := by
  native_decide

-- Total weight of 2-fold convolution: (2^32)^2 = 2^64
example : (nfoldListConv 2 (χ_prod_weight_list .SL1344)).foldl (· + ·) 0 = 2 ^ 64 := by
  native_decide

-- 4-fold convolution
example : (nfoldListConv 4 (χ_prod_weight_list .SL1344)).length = 289 := by native_decide
example : (nfoldListConv 4 (χ_prod_weight_list .SL1344)).foldl (· + ·) 0 = 2 ^ 128 := by
  native_decide

-- 8-fold convolution: list length 577, total weight 2^256
example : (nfoldListConv 8 (χ_prod_weight_list .SL1344)).length = 577 := by native_decide
example : (nfoldListConv 8 (χ_prod_weight_list .SL1344)).foldl (· + ·) 0 = 2 ^ 256 := by
  native_decide

-- 16-fold convolution: list length 1153, total weight 2^512
example : (nfoldListConv 16 (χ_prod_weight_list .SL1344)).length = 1153 := by native_decide
example : (nfoldListConv 16 (χ_prod_weight_list .SL1344)).foldl (· + ·) 0 = 2 ^ 512 := by
  native_decide

-- 32-fold convolution: list length 2305, total weight 2^1024
-- (commented out: takes ~57s)
-- example : (nfoldListConv 32 (χ_prod_weight_list .SL1344)).length = 2305 := by native_decide
-- example : (nfoldListConv 32 (χ_prod_weight_list .SL1344)).foldl (· + ·) 0 = 2 ^ 1024 := by
--   native_decide

-- Timing estimates for SL1344 (d=6, d²=36, list width 73):
--   m=4:   289 entries,    ~11s
--   m=8:   577 entries,    ~11s (cached)
--   m=16: 1153 entries,    ~57s
--   m=32: 2305 entries,    ~57s (cached)
--   m=64: 4609 entries,   ~455s (= 7.5 min)
-- Full m=2688: ~194K entries, infeasible (~200+ hours)
-- For the full parameter sets, analytical bounds are needed.

end ConcreteExamples

end FastConvolution

/-! ### Fixed-Point Cyclic Convolution -/

section FixedPointConvolution

/-! We define cyclic convolution on arrays of size `q` (representing distributions
    over `ℤ/qℤ`), together with a fixed-point variant that right-shifts after each
    convolution to keep entry sizes bounded. Arrays give O(1) random access,
    making each convolution step O(q²) rather than O(q³) with lists.

    The idea: a probability distribution over `{0, ..., q-1}` is represented as
    an array of `q` natural numbers, where entry `i` approximates `P(X = i) * 2^K`
    for a precision parameter `K`. After convolving two such arrays (which produces
    entries of magnitude `~q * 2^{2K}`), we divide each entry by `2^K` (right-shift)
    to bring entries back to magnitude `~q * 2^K`.

    The floor division introduces a rounding error of at most `1` per entry per step,
    and at most `q` in total mass per step. Over `⌈log₂ m⌉` steps, the total mass
    error is at most `q * ⌈log₂ m⌉ / 2^K`, which is negligible for large `K`. -/

/-- Collect indices of nonzero entries. -/
private def nonzeroIndices (a : Array ℕ) : Array ℕ := Id.run do
  let mut result := #[]
  for i in [:a.size] do
    if a.getD i 0 > 0 then
      result := result.push i
  return result

/-- Cyclic (mod `q`) convolution of two arrays.
    If `a₁` and `a₂` both have size `q`, the result has size `q` with
    `result[i] = Σⱼ a₁[j] * a₂[(i - j) mod q]`.
    Only nonzero entries of `a₁` are visited, giving O(q × s₁) where
    s₁ = #nonzero in `a₁`. When both arrays are sparse, we put the
    sparser one first. -/
def arrayConvMod (q : ℕ) (a₁ a₂ : Array ℕ) : Array ℕ :=
  let nz := nonzeroIndices a₁
  Array.ofFn fun (i : Fin q) => Id.run do
    let mut acc := 0
    for idx in [:nz.size] do
      let j := nz.getD idx 0
      let v := a₁.getD j 0
      acc := acc + v * a₂.getD ((q + i.val - j) % q) 0
    return acc

/-- Fixed-point cyclic convolution: convolve, then right-shift each entry by `K` bits.
    This keeps entries at approximately the same magnitude after each step.
    The sparser array is automatically placed as `a₁` to minimize inner-loop iterations. -/
def fpArrayConvMod (q K : ℕ) (a₁ a₂ : Array ℕ) : Array ℕ :=
  (arrayConvMod q a₁ a₂).map (· / 2 ^ K)

/-- N-fold fixed-point cyclic convolution via binary method.
    Computes `a^{⊛ m}` in `O(log m)` fixed-point convolution steps.

    - Base case `m = 0`: point mass at `0`, scaled by `2^K`.
    - Base case `m = 1`: the input array `a`.
    - Recursive: square (with right-shift), optionally multiply by `a`. -/
def nfoldFpArrayConvMod (q K : ℕ) (m : ℕ) (a : Array ℕ) : Array ℕ :=
  if m = 0 then #[2 ^ K] ++ Array.replicate (q - 1) 0
  else if m = 1 then a
  else
    let half := nfoldFpArrayConvMod q K (m / 2) a
    let sq := fpArrayConvMod q K half half
    if m % 2 = 0 then sq
    else fpArrayConvMod q K sq a
termination_by m
decreasing_by omega

section BasicTests

-- Cyclic convolution: [1, 2, 3] ⊛ [1, 1, 0] mod 3
example : (arrayConvMod 3 #[1, 2, 3] #[1, 1, 0]).toList = [4, 3, 5] := by native_decide

-- Point mass at 0 convolved with anything gives that thing (mod 4)
example : (arrayConvMod 4 #[1, 0, 0, 0] #[2, 3, 5, 7]).toList = [2, 3, 5, 7] := by native_decide

-- Fixed-point: convolve two uniform-ish distributions, shift by K=4
-- [8, 8] ⊛ [8, 8] = [128, 128], then >> 4 = [8, 8]
example : (fpArrayConvMod 2 4 #[8, 8] #[8, 8]).toList = [8, 8] := by native_decide

-- nfold: 2-fold of [8, 8] with K=4, q=2
example : (nfoldFpArrayConvMod 2 4 2 #[8, 8]).toList = [8, 8] := by native_decide

-- nfold: 0-fold gives point mass (q=4, K=8 → [256, 0, 0, 0])
example : (nfoldFpArrayConvMod 4 8 0 #[10, 20, 30, 40]).toList = [256, 0, 0, 0] := by native_decide

end BasicTests

/-! #### Sparse Fixed-Point Convolution

The dense `arrayConvMod` computes `result[i]` for all `q` indices, even when
most entries are zero. For FrodoKEM parameters (`q = 65536`), this is O(q²)
per step — too slow even with zero-skipping on the inner loop.

Following the Python reference implementation, we use a **sparse representation**:
distributions are stored as `Array (ℕ × ℕ)` — arrays of `(index, value)` pairs,
sorted by index. Convolution iterates only over nonzero pairs from both operands,
making each step O(s₁ × s₂) where `s₁, s₂` are the support sizes.

After each convolution + right-shift, zero entries are dropped to keep
the representation sparse. -/

/-- Sparse representation of a distribution mod `q`:
    an array of `(index, value)` pairs where `value > 0`. -/
abbrev SparseArray := Array (ℕ × ℕ)

/-- Convert a dense array to sparse representation. -/
def toSparse (a : Array ℕ) : SparseArray := Id.run do
  let mut result : SparseArray := #[]
  for i in [:a.size] do
    let v := a.getD i 0
    if v > 0 then
      result := result.push (i, v)
  return result

/-- Convert sparse representation back to a dense array of size `q`. -/
def toDense (q : ℕ) (s : SparseArray) : Array ℕ := Id.run do
  let mut a := Array.replicate q 0
  for idx in [:s.size] do
    let (i, v) := s.getD idx (0, 0)
    if i < q then
      a := a.set! i (a.getD i 0 + v)
  return a

/-- Sparse cyclic convolution mod `q`.
    For each pair `(j₁, v₁)` in `s₁` and `(j₂, v₂)` in `s₂`, adds `v₁ * v₂` to
    index `(j₁ + j₂) % q`. Complexity: O(s₁ × s₂ + q) where s₁, s₂ are support sizes.
    Returns a dense array (since the output may not be sparse). -/
def sparseConvMod (q : ℕ) (s₁ s₂ : SparseArray) : Array ℕ := Id.run do
  let mut result := Array.replicate q 0
  for i₁ in [:s₁.size] do
    let (j₁, v₁) := s₁.getD i₁ (0, 0)
    for i₂ in [:s₂.size] do
      let (j₂, v₂) := s₂.getD i₂ (0, 0)
      let k := (j₁ + j₂) % q
      result := result.set! k (result.getD k 0 + v₁ * v₂)
  return result

/-- Fixed-point sparse convolution: convolve, right-shift, and drop zeros.
    Returns a sparse representation. -/
def fpSparseConvMod (q K : ℕ) (s₁ s₂ : SparseArray) : SparseArray :=
  let dense := sparseConvMod q s₁ s₂
  toSparse (dense.map (· / 2 ^ K))

/-- N-fold fixed-point sparse convolution via binary method.
    Much faster than `nfoldFpArrayConvMod` for sparse distributions. -/
def nfoldFpSparseConvMod (q K : ℕ) (m : ℕ) (s : SparseArray) : SparseArray :=
  if m = 0 then #[(0, 2 ^ K)]
  else if m = 1 then s
  else
    let half := nfoldFpSparseConvMod q K (m / 2) s
    let sq := fpSparseConvMod q K half half
    if m % 2 = 0 then sq
    else fpSparseConvMod q K sq s
termination_by m
decreasing_by omega

/-- Tail weight from a sparse representation.
    Same semantics as `tailWeight` but operates on sparse arrays. -/
def sparseTailWeight (q B : ℕ) (s : SparseArray) : ℕ := Id.run do
  let threshold := q / 2 ^ (B + 1)
  let mut acc := 0
  for idx in [:s.size] do
    let (i, v) := s.getD idx (0, 0)
    if min i (q - i) ≥ threshold then
      acc := acc + v
  return acc

section SparseTests

-- Sparse round-trip
example : (toDense 3 (toSparse #[1, 0, 3])).toList = [1, 0, 3] := by native_decide

-- Sparse convolution matches dense convolution
example : (sparseConvMod 3 #[(0, 1), (1, 2), (2, 3)] #[(0, 1), (1, 1)]).toList
        = [4, 3, 5] := by native_decide

-- fpSparseConvMod basic test: [8, 8] ⊛ [8, 8] mod 2, K=4 → [8, 8]
example : (toDense 2 (fpSparseConvMod 2 4 #[(0, 8), (1, 8)] #[(0, 8), (1, 8)])).toList
        = [8, 8] := by native_decide

-- nfold sparse: 2-fold of [(0,8),(1,8)] with K=4, q=2 → [(0,8),(1,8)]
example : (toDense 2 (nfoldFpSparseConvMod 2 4 2 #[(0, 8), (1, 8)])).toList
        = [8, 8] := by native_decide

-- nfold sparse: 0-fold gives point mass
example : (toDense 4 (nfoldFpSparseConvMod 4 8 0 #[(0, 10), (1, 20)])).toList
        = [256, 0, 0, 0] := by native_decide

end SparseTests

/-! #### Rounding-error properties

We prove that the floor-division in `fpArrayConvMod` loses at most `q * (2^K − 1)`
total mass per step, formalizing the claim in the introduction.

Note: We state the rounding-error properties in terms of `List` operations applied
to the `.toList` of the arrays. This lets us reuse standard `List.sum`/`List.map`
lemmas from Mathlib without building a parallel `Array` theory. -/

/-- Sum decomposition by Euclidean division:
    `l.sum = (l.map (· / d)).sum * d + (l.map (· % d)).sum`. -/
private theorem list_sum_div_mod (l : List ℕ) (d : ℕ) :
    l.sum = (l.map (· / d)).sum * d + (l.map (· % d)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := (Nat.div_add_mod a d).symm
    set q := a / d; set r := a % d
    set S := (List.map (· / d) l).sum; set R := (List.map (· % d) l).sum
    rw [ih, h]; ring

/-- Each remainder is `< d`, so the sum of remainders is `≤ length × (d − 1)`. -/
private theorem list_map_mod_sum_le (l : List ℕ) (d : ℕ) (hd : 0 < d) :
    (l.map (· % d)).sum ≤ l.length * (d - 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmod : a % d ≤ d - 1 := by have := Nat.mod_lt a hd; omega
    set e := d - 1
    calc a % d + (l.map (· % d)).sum
        ≤ e + l.length * e := add_le_add hmod ih
      _ = (l.length + 1) * e := by ring

/-- Size of cyclic convolution is `q`. -/
theorem arrayConvMod_size (q : ℕ) (a₁ a₂ : Array ℕ) :
    (arrayConvMod q a₁ a₂).size = q := by
  simp [arrayConvMod]

/-- Size of fixed-point convolution is `q`. -/
theorem fpArrayConvMod_size (q K : ℕ) (a₁ a₂ : Array ℕ) :
    (fpArrayConvMod q K a₁ a₂).size = q := by
  simp [fpArrayConvMod, arrayConvMod_size]

end FixedPointConvolution

/-! ### FrodoKEM Failure Probability Computation -/

section FrodoFailureProbability

/-! We build the mod-q representations of the FrodoKEM distributions and
    define the failure probability numerator using the fixed-point convolution
    infrastructure from the previous section.

    The decryption error for one ciphertext coefficient is
      `e = Σᵢ₌₁²ⁿ (Xᵢ · Yᵢ) + Z`
    where `Xᵢ, Yᵢ, Z ~ χ` independently. Its distribution mod `q` is the
    `(2n)`-fold cyclic convolution of the product distribution `χ_prod`,
    followed by one more convolution with `χ`.

    Decryption fails at a coefficient when `min(e, q - e) ≥ q / 2^(B+1)`. -/

variable (p : SecurityLevel)

/-- Build a cyclic (mod `q`) array from "half-weights" of a symmetric distribution.
    `halfWeights` is an array `[w₀, w₁, …, w_d]` representing `w(0) = w₀`, `w(j) = w(-j) = wⱼ`.
    The result has size `q` with entry `i` equal to
    `halfWeights.getD i 0 + (if i > 0 then halfWeights.getD (q - i) 0 else 0)`.
    This correctly handles overlap when `d ≥ q/2`. -/
def symmetricModArray (q : ℕ) (halfWeights : Array ℕ) : Array ℕ :=
  Array.ofFn fun (i : Fin q) =>
    halfWeights.getD i.val 0 + if i.val > 0 then halfWeights.getD (q - i.val) 0 else 0

theorem symmetricModArray_size (q : ℕ) (hw : Array ℕ) :
    (symmetricModArray q hw).size = q := by
  simp [symmetricModArray]

/-- The product distribution `χ_prod` as a mod-`q` array, scaled by `2^(K-32)`.
    Total mass = `2^32 · 2^(K-32) = 2^K` (exact, no rounding).
    Requires `K ≥ 32` so the scaling `2^(K-32)` is meaningful. -/
def χ_prod_modq_scaled (K : ℕ) (_hK : K ≥ 32) : Array ℕ :=
  let halfWeights := (List.range ((d p) ^ 2 + 1)).map (fun i =>
    χ_prod_weight p (↑i : ℤ) * 2 ^ (K - 32)) |>.toArray
  symmetricModArray (q p) halfWeights

/-- The noise distribution `χ` as a mod-`q` array, scaled by `2^(K-16)`.
    Total mass = `2^16 · 2^(K-16) = 2^K` (exact, no rounding).
    Requires `K ≥ 16` so the scaling `2^(K-16)` is meaningful. -/
def χ_modq_scaled (K : ℕ) (_hK : K ≥ 16) : Array ℕ :=
  let halfWeights := (List.range (d p + 1)).map (fun i =>
    χ_weight p (↑i : ℤ) * 2 ^ (K - 16)) |>.toArray
  symmetricModArray (q p) halfWeights

/-- Sum of entries at failure indices.
    Index `i` (representing value `min(i, q - i)`) causes decryption failure when
    `min(i, q - i) ≥ q / 2^(B+1)`, i.e., the error is too large to decode.
    Returns the total weight in the failure tail. -/
def tailWeight (q B : ℕ) (a : Array ℕ) : ℕ := Id.run do
  let threshold := q / 2 ^ (B + 1)
  let mut acc := 0
  for i in [:q] do
    if min i (q - i) ≥ threshold then
      acc := acc + a.getD i 0
  return acc

/-- The FrodoKEM failure probability numerator for one ciphertext coefficient.
    Computes the fixed-point approximation to the tail weight of the decryption
    error distribution mod `q`.

    The failure probability per coefficient is approximately
    `frodoFailureNumerator / 2^K`, and the total failure probability (union bound
    over `nbar²` coefficients) is `nbar² · frodoFailureNumerator / 2^K`. -/
def frodoFailureNumerator (K : ℕ) (hK : K ≥ 32) : ℕ :=
  let prod_arr := χ_prod_modq_scaled p K hK
  let v := nfoldFpArrayConvMod (q p) K (2 * n p) prod_arr
  let noise_arr := χ_modq_scaled p K (by omega)
  let w := fpArrayConvMod (q p) K v noise_arr
  tailWeight (q p) (B p) w

/-- Sparse version of `frodoFailureNumerator`.
    Uses sparse convolution for efficiency; produces identical results
    since both use the same floor-division arithmetic at each step. -/
def frodoFailureNumeratorSparse (K : ℕ) (hK : K ≥ 32) : ℕ :=
  let prod_arr := χ_prod_modq_scaled p K hK
  let prod_sparse := toSparse prod_arr
  let noise_arr := χ_modq_scaled p K (by omega)
  let noise_sparse := toSparse noise_arr
  let v := nfoldFpSparseConvMod (q p) K (2 * n p) prod_sparse
  let w := fpSparseConvMod (q p) K v noise_sparse
  sparseTailWeight (q p) (B p) w

/-! #### Sanity tests -/

section SanityTests

-- symmetricModArray basic test (no overlap)
example : (symmetricModArray 8 #[10, 5, 3]).toList = [10, 5, 3, 0, 0, 0, 3, 5] := by native_decide

-- Size equals q
example : (symmetricModArray 8 #[10, 5, 3]).size = 8 := by native_decide

-- Total weight is preserved: w₀ + 2(w₁ + w₂) = 10 + 2*8 = 26
example : (symmetricModArray 8 #[10, 5, 3]).toList.sum = 26 := by native_decide

-- Overlap case: hw = [10, 5, 3, 1] with q = 4
-- index 0: hw[0] = 10, index 1: hw[1] + hw[4-1] = 5+1 = 6
-- index 2: hw[2] + hw[4-2] = 3+3 = 6, index 3: hw[3] + hw[4-3] = 1+5 = 6
example : (symmetricModArray 4 #[10, 5, 3, 1]).toList = [10, 6, 6, 6] := by native_decide

-- Small-scale test: symmetricModArray on a 16-element array
example : (symmetricModArray 16 #[10, 5, 3]).size = 16 := by native_decide
example : (symmetricModArray 16 #[10, 5, 3]).toList.sum = 26 := by native_decide

-- tailWeight basic test: threshold = 8/4 = 2, failure at indices 2,3,4,5,6
-- entries: [100, 50, 10, 5, 3, 5, 10, 50] → tail = 10+5+3+5+10 = 33
example : tailWeight 8 1 #[100, 50, 10, 5, 3, 5, 10, 50] = 33 := by native_decide

-- tailWeight: no failure at all (all weight at index 0)
example : tailWeight 8 1 #[100, 0, 0, 0, 0, 0, 0, 0] = 0 := by native_decide

end SanityTests

end FrodoFailureProbability

/-! ### Exact Failure Probability and Connection to Computation

We define the **exact** per-coefficient decryption failure probability and connect
it to the fixed-point computation `frodoFailureNumeratorSparse`.

**The chain of reasoning:**

1. **Mod-q reduction.** The decryption error lives in `ℤ/qℤ`, so the relevant
   distribution is `χ_error_weight` reduced modulo `q`. We define cyclic convolution
   on `Fin q → ℕ` and show it produces the mod-q reduction of non-cyclic convolution.

2. **Exact failure tail.** Decryption at one coefficient fails exactly when the
   centered error mod `q` exceeds the threshold `q / 2^(B+1)` (by Lemma 1).
   The exact per-coefficient failure probability is
   `exactFailureTailWeight p / errorTotalWeight p`.

3. **Fixed-point approximation.** The computation `frodoFailureNumeratorSparse`
   approximates `exactFailureProbPerCoeff p * 2^K`. Floor division at each step
   can only decrease entries, so the computed numerator is a **lower bound** on
   the exact scaled tail weight. The total rounding error is negligible for `K = 300`.

4. **Union bound.** The total failure probability over all `nbar² = 64` ciphertext
   coefficients is at most `nbar² × exactFailureProbPerCoeff p`.
-/

section ExactFailureProb

variable (p : SecurityLevel)

/-! #### Positivity and basic facts about `q p` -/

/-- `q p > 0` for all FrodoKEM parameter sets. -/
theorem q_pos : 0 < q p := by cases p <;> decide

instance : NeZero (q p) := ⟨by have := q_pos p; omega⟩

/-! #### Cyclic convolution on `Fin q` -/

/-- Cyclic convolution of two functions on `Fin q`.
    `(cyclicConv q f g) i = Σⱼ f(j) · g((i − j) mod q)`. -/
def cyclicConv (q : ℕ) [NeZero q] (f g : Fin q → ℕ) (i : Fin q) : ℕ :=
  Finset.univ.sum fun j =>
    f j * g ⟨(q + i.val - j.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩

/-- Iterated cyclic convolution (m-fold self-convolution).
    - `m = 0`: point mass at `0`
    - `m + 1`: one more convolution with `f` -/
def iterCyclicConv (q : ℕ) [NeZero q] : ℕ → (Fin q → ℕ) → (Fin q → ℕ)
  | 0, _ => fun i => if i.val = 0 then 1 else 0
  | m + 1, f => cyclicConv q (iterCyclicConv q m f) f

/-! #### Mod-q distribution weights -/

/-- Reduce an integer weight function to `Fin q` by summing over residue classes.
    `modqReduce q f S i = Σ_{k ∈ [-S, S], k mod q = i} f(k)`. -/
def modqReduce (q : ℕ) [NeZero q] (f : ℤ → ℕ) (S : ℕ) (i : Fin q) : ℕ :=
  (Finset.Icc (-(S : ℤ)) S).sum fun k =>
    if (k % (q : ℤ)).toNat = i.val then f k else 0

/-- Total mass of `modqReduce` equals the total mass of `f` over `[-S, S]`:
    `Σ_{i : Fin q} modqReduce(q, f, S)(i) = Σ_{k ∈ [-S, S]} f(k)`. -/
theorem modqReduce_total {q : ℕ} [NeZero q] (f : ℤ → ℕ) (S : ℕ) :
    Finset.univ.sum (modqReduce q f S) =
      (Finset.Icc (-(S : ℤ)) S).sum f := by
  simp only [modqReduce]
  rw [Finset.sum_comm]
  have hq : 0 < q := NeZero.pos q
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmod : (k % (q : ℤ)).toNat < q := by
    have := Int.emod_nonneg k (show (q : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < q by omega)
    omega
  rw [Finset.sum_eq_single ⟨(k % (q : ℤ)).toNat, hmod⟩]
  · simp
  · intro b _ hb; rw [if_neg]; intro heq; apply hb; ext; exact heq.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The `χ_weight` distribution reduced modulo `q p`. -/
def χ_weight_modq : Fin (q p) → ℕ :=
  modqReduce (q p) (χ_weight p) (d p)

/-- The `χ_prod_weight` distribution reduced modulo `q p`. -/
def χ_prod_weight_modq : Fin (q p) → ℕ :=
  modqReduce (q p) (χ_prod_weight p) ((d p) ^ 2)

/-- Total mass of `χ_weight_modq` equals `2^16`. -/
theorem χ_weight_modq_total :
    Finset.univ.sum (χ_weight_modq p) = 2 ^ 16 := by
  rw [χ_weight_modq, modqReduce_total]; exact χ_weight_sum p

/-- Total mass of `χ_prod_weight_modq` equals `2^32`. -/
theorem χ_prod_weight_modq_total :
    Finset.univ.sum (χ_prod_weight_modq p) = 2 ^ 32 := by
  rw [χ_prod_weight_modq, modqReduce_total]; exact χ_prod_weight_sum p

/-- The exact mod-q decryption error weight, computed via cyclic convolution:
    `(2n)`-fold product convolution, then one convolution with `χ`. -/
def χ_error_weight_modq_cyc : Fin (q p) → ℕ :=
  cyclicConv (q p)
    (iterCyclicConv (q p) (2 * n p) (χ_prod_weight_modq p))
    (χ_weight_modq p)

/-- Direct mod-q reduction of `χ_error_weight`. -/
def χ_error_weight_modq : Fin (q p) → ℕ :=
  modqReduce (q p) (χ_error_weight p) (χ_error_support p)

/-! #### Key theorem: cyclic convolution = mod-q reduction -/

/-- `((a + b) % q).toNat = ((a % q).toNat + (b % q).toNat) % q` for integers `a`, `b`
    and positive natural `q`. -/
private theorem toNat_add_emod (a b : ℤ) (q : ℕ) (hq : 0 < q) :
    ((a + b) % (q : ℤ)).toNat = ((a % q).toNat + (b % q).toNat) % q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have ha := Int.emod_nonneg a hq'
  have hb := Int.emod_nonneg b hq'
  have ha_lt := Int.emod_lt_of_pos a (show (0 : ℤ) < q by omega)
  have hb_lt := Int.emod_lt_of_pos b (show (0 : ℤ) < q by omega)
  have hab := Int.emod_nonneg (a + b) hq'
  have hab_lt := Int.emod_lt_of_pos (a + b) (show (0 : ℤ) < q by omega)
  rw [Int.add_emod]
  grind

/-- `r₂ = (q + i - r₁) % q ↔ (r₁ + r₂) % q = i` for naturals in `[0, q)`. -/
private theorem cyclic_index_iff (r₁ r₂ i q : ℕ)
    (hq : 0 < q) (hr₁ : r₁ < q) (hr₂ : r₂ < q) (hi : i < q) :
    r₂ = (q + i - r₁) % q ↔ (r₁ + r₂) % q = i := by
  have mod_small : ∀ a : ℕ, a < 2 * q →
      a % q = if a < q then a else a - q := by
    intro a ha; split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [mod_small _ (by omega), mod_small _ (by omega)]
  split <;> split <;> constructor <;> omega

/-- General lemma: cyclic convolution of mod-q-reduced weight functions equals
    the mod-q reduction of their non-cyclic convolution.

    If `w₁` has support in `[-s₁, s₁]` and `w₂` has support in `[-s₂, s₂]`,
    then for all `i : Fin q`:
    `cyclicConv q (modqReduce q w₁ s₁) (modqReduce q w₂ s₂) i
     = modqReduce q (conv_weight w₁ s₁ w₂) (s₁ + s₂) i`

    **Proof idea.** Both sides equal
    `Σ_{k₁ ∈ [-s₁,s₁]} Σ_{k₂ ∈ [-s₂,s₂], (k₁+k₂) % q = i} w₁(k₁) · w₂(k₂)`.

    - LHS: the outer sum over `Fin q` indices `j` groups `k₁` by residue class,
      and the inner mod-q condition on `k₂` matches `(q + i - j) % q`.
    - RHS: substituting `n = k₁ + k₂` in the convolution gives back the same pairs,
      with the `n % q = i` condition becoming `(k₁ + k₂) % q = i`. -/
theorem cyclicConv_modqReduce_eq
    (q : ℕ) [NeZero q] (w₁ : ℤ → ℕ) (s₁ : ℕ) (w₂ : ℤ → ℕ) (s₂ : ℕ)
    (hw₂ : ∀ k : ℤ, k.natAbs > s₂ → w₂ k = 0)
    (i : Fin q) :
    cyclicConv q (modqReduce q w₁ s₁) (modqReduce q w₂ s₂) i =
      modqReduce q (conv_weight w₁ s₁ w₂) (s₁ + s₂) i := by
  have hq := NeZero.pos q
  have hq' : (q : ℤ) ≠ 0 := by omega
  -- ═══════════════════════════════════════════════════════════════════
  -- Reduce both sides to the canonical double sum:
  -- Σ_{k₁ ∈ I₁} Σ_{k₂ ∈ I₂} (if (k₁+k₂)%q=i then w₁(k₁)·w₂(k₂) else 0)
  -- ═══════════════════════════════════════════════════════════════════
  set I₁ := Finset.Icc (-(s₁ : ℤ)) s₁
  set I₂ := Finset.Icc (-(s₂ : ℤ)) s₂
  set canonical := I₁.sum fun k₁ => I₂.sum fun k₂ =>
    if ((k₁ + k₂) % (q : ℤ)).toNat = i.val then w₁ k₁ * w₂ k₂ else 0
  suffices hLHS : cyclicConv q (modqReduce q w₁ s₁) (modqReduce q w₂ s₂) i = canonical by
    suffices hRHS : modqReduce q (conv_weight w₁ s₁ w₂) (s₁ + s₂) i = canonical by
      exact hLHS.trans hRHS.symm
    -- ═══════════════════════════════════════════════════════════════
    -- RHS = canonical
    -- ═══════════════════════════════════════════════════════════════
    -- Step 1: Unfold definitions
    simp only [modqReduce, conv_weight, canonical]
    -- Push ite inside the inner sum: if p then Σ f else 0 = Σ (if p then f else 0)
    have push_ite : ∀ n : ℤ,
        (if (n % ↑q).toNat = i.val
          then (Finset.Icc (-(s₁ : ℤ)) s₁).sum (fun k₁ => w₁ k₁ * w₂ (n - k₁))
          else 0) =
        (Finset.Icc (-(s₁ : ℤ)) s₁).sum
          (fun k₁ => if (n % ↑q).toNat = i.val then w₁ k₁ * w₂ (n - k₁) else 0) := by
      intro n; split <;> simp
    simp_rw [push_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    obtain ⟨hk₁_lo, hk₁_hi⟩ := Finset.mem_Icc.mp hk₁
    -- Reindex n ↦ k₁ + k₂ via Finset.sum_image
    rw [show (Finset.Icc (-(↑(s₁ + s₂) : ℤ)) ↑(s₁ + s₂)).sum
          (fun n => if (n % ↑q).toNat = i.val then w₁ k₁ * w₂ (n - k₁) else 0) =
        ((Finset.Icc (-(↑(s₁ + s₂) : ℤ)) ↑(s₁ + s₂)).image (· - k₁)).sum
          (fun k₂ => if ((k₁ + k₂) % ↑q).toNat = i.val then w₁ k₁ * w₂ k₂ else 0) from by
      rw [Finset.sum_image (fun a _ b _ hab => by linarith)]
      refine Finset.sum_congr rfl fun n _ => ?_
      show (if (n % ↑q).toNat = i.val then w₁ k₁ * w₂ (n - k₁) else 0) =
        if ((k₁ + (n - k₁)) % ↑q).toNat = i.val then w₁ k₁ * w₂ (n - k₁) else 0
      ring_nf]
    -- Restrict range via hw₂
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · -- I₂ ⊆ image range
      intro k₂ hk₂
      have hk₂' := Finset.mem_Icc.mp hk₂
      simp only [Finset.mem_image]
      exact ⟨k₁ + k₂, Finset.mem_Icc.mpr (by clear_value canonical; push_cast; omega), by ring⟩
    · -- Terms in image \ I₂ are zero (by hw₂)
      intro k₂ hk₂
      have hk₂_mem := (Finset.mem_sdiff.mp hk₂).1
      have hk₂_not := (Finset.mem_sdiff.mp hk₂).2
      have hk₂_not' : ¬(-(s₂ : ℤ) ≤ k₂ ∧ k₂ ≤ s₂) :=
        mt Finset.mem_Icc.mpr hk₂_not
      push Not at hk₂_not'
      have hw₂k₂ : w₂ k₂ = 0 := hw₂ k₂ (by omega)
      simp [hw₂k₂]
    · -- Matching terms are equal
      intro k₂ _; rfl
  -- ═══════════════════════════════════════════════════════════════════
  -- LHS = canonical
  -- ═══════════════════════════════════════════════════════════════════
  -- Expand cyclicConv and modqReduce
  simp only [cyclicConv, modqReduce, canonical]
  -- Distribute products of sums into triple sums
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- Swap: Σ_j Σ_{k₁} Σ_{k₂} → Σ_{k₁} Σ_{k₂} Σ_j
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ)]
  -- Now: Σ_{k₁ ∈ I₁} Σ_{k₂ ∈ I₂} Σ_{j:Fin q} [(if k₁%q=j → w₁ else 0) * (if k₂%q=... → w₂ else 0)]
  -- Collapse the inner Σ_j to get the canonical form
  congr 1; ext k₁; congr 1; ext k₂
  -- Simplify the product of ite's
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  -- Goal: Σ_j (if r₁=j then (if r₂=(q+i-j)%q then w₁*w₂ else 0) else 0) = if ... then w₁*w₂ else 0
  set r₁ := (k₁ % (q : ℤ)).toNat
  set r₂ := (k₂ % (q : ℤ)).toNat
  have hr₁ : r₁ < q := by
    have : (r₁ : ℤ) = k₁ % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq')
    have := Int.emod_lt_of_pos k₁ (show (0 : ℤ) < q by omega)
    omega
  have hr₂ : r₂ < q := by
    have : (r₂ : ℤ) = k₂ % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq')
    have := Int.emod_lt_of_pos k₂ (show (0 : ℤ) < q by omega)
    omega
  -- The sum over j has a unique matching term at j = ⟨r₁,_⟩
  rw [Finset.sum_eq_single ⟨r₁, hr₁⟩]
  · -- Main term: j = r₁
    simp only [ite_true]
    -- Bridge: r₂ = (q+i-r₁)%q ↔ (r₁+r₂)%q = i ↔ ((k₁+k₂)%q).toNat = i
    simp only [show r₂ = (q + i.val - r₁) % q ↔ ((k₁ + k₂) % (q : ℤ)).toNat = i.val from by
      rw [cyclic_index_iff r₁ r₂ i.val q hq hr₁ hr₂ i.isLt,
        toNat_add_emod k₁ k₂ q hq]]
  · intro j _ hj; simp [show r₁ ≠ j.val from fun h => hj (Fin.ext h.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Iterated cyclic convolution of mod-q-reduced weights equals
    the mod-q reduction of iterated non-cyclic convolution.

    `iterCyclicConv q m (modqReduce q w s) i
     = modqReduce q (iter_conv_weight w s m) (m * s) i` -/
theorem iterCyclicConv_modqReduce_eq
    (q : ℕ) [NeZero q] (w : ℤ → ℕ) (s : ℕ)
    (hw : ∀ k : ℤ, k.natAbs > s → w k = 0)
    (m : ℕ) (i : Fin q) :
    iterCyclicConv q m (modqReduce q w s) i =
      modqReduce q (iter_conv_weight w s m) (m * s) i := by
  suffices ∀ i : Fin q, iterCyclicConv q m (modqReduce q w s) i =
      modqReduce q (iter_conv_weight w s m) (m * s) i from this i
  induction m with
  | zero =>
    intro i
    simp only [iterCyclicConv, iter_conv_weight, Nat.zero_mul, modqReduce]
    simp
  | succ m ih =>
    intro i
    simp only [iterCyclicConv, iter_conv_weight]
    rw [show iterCyclicConv q m (modqReduce q w s) =
        modqReduce q (iter_conv_weight w s m) (m * s) from funext ih]
    rw [cyclicConv_modqReduce_eq q (iter_conv_weight w s m) (m * s) w s hw i]
    congr 1
    ring

/-- The cyclic computation of the error distribution equals the direct
    mod-q reduction of the non-cyclic error distribution.
    Follows from `cyclicConv_modqReduce_eq` and `iterCyclicConv_modqReduce_eq`. -/
theorem χ_error_weight_modq_cyc_eq :
    χ_error_weight_modq_cyc p = χ_error_weight_modq p := by
  ext i
  simp only [χ_error_weight_modq_cyc, χ_error_weight_modq,
    χ_prod_weight_modq, χ_weight_modq, χ_error_support]
  -- Step 1: Rewrite iterCyclicConv via iterCyclicConv_modqReduce_eq
  rw [show iterCyclicConv (q p) (2 * n p) (modqReduce (q p) (χ_prod_weight p) ((d p) ^ 2)) =
      modqReduce (q p) (iter_conv_weight (χ_prod_weight p) ((d p) ^ 2) (2 * n p))
        (2 * n p * (d p) ^ 2) from
    funext fun j => iterCyclicConv_modqReduce_eq (q p) (χ_prod_weight p) ((d p) ^ 2)
      (χ_prod_weight_zero_outside p) (2 * n p) j]
  -- Step 2: Apply cyclicConv_modqReduce_eq
  rw [cyclicConv_modqReduce_eq (q p)
    (iter_conv_weight (χ_prod_weight p) ((d p) ^ 2) (2 * n p))
    (2 * n p * (d p) ^ 2) (χ_weight p) (d p) (χ_weight_zero_outside p) i]
  rfl

/-! #### Exact failure tail weight -/

/-- Total weight of the exact mod-q error distribution:
    `(2^32)^(2n) · 2^16`. -/
def errorTotalWeight : ℕ := (2 ^ 32) ^ (2 * n p) * 2 ^ 16

/-- The exact per-coefficient failure tail weight: sum of mod-q error weights
    at indices where decryption would fail. -/
def exactFailureTailWeight : ℕ :=
  Finset.univ.sum fun (i : Fin (q p)) =>
    if min i.val (q p - i.val) ≥ q p / 2 ^ (B p + 1) then
      χ_error_weight_modq p i
    else 0

/-- The exact per-coefficient failure probability (as a real number). -/
noncomputable def exactFailureProbPerCoeff : ℝ :=
  (exactFailureTailWeight p : ℝ) / (errorTotalWeight p : ℝ)

/-- Total error weight is positive. -/
theorem errorTotalWeight_pos : 0 < errorTotalWeight p := by
  unfold errorTotalWeight; positivity

/-- **Failure region match**: decoding failure at a FrodoKEM coefficient implies the
    mod-`q` error index satisfies the guard in `exactFailureTailWeight`. This is
    `dc_failure_implies_large_error` for the `SecurityLevel` `p`, stated about the
    spec's own `Spec.FrodoKEM.ec`/`Spec.FrodoKEM.dc`. -/
theorem failure_in_tail_region
    (k : ℕ) (hk : k < 2 ^ B p)
    (ε : ZMod (q p))
    (hfail : Spec.FrodoKEM.dc p (Spec.FrodoKEM.ec p k + ε) ≠ k) :
    q p / 2 ^ (B p + 1) ≤ min ε.val (q p - ε.val) :=
  dc_failure_implies_large_error p k hk ε hfail

/-- The exact failure probability is nonneg. -/
theorem exactFailureProbPerCoeff_nonneg : 0 ≤ exactFailureProbPerCoeff p := by
  unfold exactFailureProbPerCoeff; positivity

/-- The exact failure probability is at most 1.
    (The tail weight is at most the total weight, since it sums over
    a subset of residue classes.) -/
theorem exactFailureProbPerCoeff_le_one : exactFailureProbPerCoeff p ≤ 1 := by
  unfold exactFailureProbPerCoeff
  rw [div_le_one (by exact_mod_cast errorTotalWeight_pos p)]
  -- Suffices to show tail weight ≤ error total weight as naturals, then cast
  suffices h : exactFailureTailWeight p ≤ errorTotalWeight p by exact_mod_cast h
  -- Step 1: tail ≤ sum of all mod-q weights
  have h_tail_le : exactFailureTailWeight p ≤ Finset.univ.sum (χ_error_weight_modq p) := by
    unfold exactFailureTailWeight
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  -- Step 2: total mod-q weight = errorTotalWeight
  have h_modq_total : Finset.univ.sum (χ_error_weight_modq p) = errorTotalWeight p := by
    simp only [χ_error_weight_modq, modqReduce, errorTotalWeight]
    rw [Finset.sum_comm]
    -- Inner sum: Σ_{x:Fin q} (if (k%q).toNat = x.val then f(k) else 0) = f(k)
    -- because there's exactly one x with x.val = (k%q).toNat
    have hQ := q_pos p
    refine (χ_error_weight_sum p).symm ▸ Finset.sum_congr rfl fun k _ => ?_
    have hmod : (k % (q p : ℤ)).toNat < q p := by
      have := Int.emod_nonneg k (show (q p : ℤ) ≠ 0 by omega)
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < q p by omega)
      omega
    -- The inner sum has exactly one nonzero term
    rw [show q p = 2 ^ D p from rfl] at hmod
    rw [Finset.sum_eq_single ⟨(k % (2 ^ D p : ℤ)).toNat, hmod⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro heq
      apply hb; ext; change (k % ↑(2 ^ D p)).toNat = b.val at heq; exact heq.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  omega

/-! #### Fixed-point cyclic convolution (mathematical layer)

We define `Fin q → ℕ` versions of the fixed-point pipeline that mirror the
Array-based computation but operate on mathematical functions. The key results
are:

1. **Monotonicity**: `cyclicConv` is monotone in each argument (pointwise ≤).
2. **Floor lower bound**: `fpCyclicConv` (convolve then floor-divide) is ≤
   `cyclicConv` (exact convolution) after rescaling.
3. **Scaling**: `cyclicConv` interacts cleanly with scalar multiplication.
4. **Main inequality**: the n-fold fp pipeline underestimates the exact
   n-fold convolution, after accounting for the `2^K` scaling at each step.
-/

/-- Monotonicity of `cyclicConv` in the first argument.
    If `f₁ i ≤ f₂ i` for all `i`, then `cyclicConv q f₁ g i ≤ cyclicConv q f₂ g i`. -/
theorem cyclicConv_mono_left {q : ℕ} [NeZero q] {f₁ f₂ g : Fin q → ℕ}
    (hle : ∀ i, f₁ i ≤ f₂ i) (i : Fin q) :
    cyclicConv q f₁ g i ≤ cyclicConv q f₂ g i := by
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_right _ (hle j)

/-- Monotonicity of `cyclicConv` in the second argument. -/
theorem cyclicConv_mono_right {q : ℕ} [NeZero q] {f g₁ g₂ : Fin q → ℕ}
    (hle : ∀ i, g₁ i ≤ g₂ i) (i : Fin q) :
    cyclicConv q f g₁ i ≤ cyclicConv q f g₂ i := by
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_left _ (hle _)

/-- Fixed-point cyclic convolution on `Fin q → ℕ`:
    convolve, then floor-divide each entry by `2^K`. -/
def fpCyclicConv (q K : ℕ) [NeZero q] (f g : Fin q → ℕ) : Fin q → ℕ :=
  fun i => cyclicConv q f g i / 2 ^ K

/-- N-fold fixed-point cyclic convolution via binary method.
    Mirrors `nfoldFpArrayConvMod` but on `Fin q → ℕ` functions. -/
def nfoldFpCyclicConv (q K : ℕ) [NeZero q] : ℕ → (Fin q → ℕ) → (Fin q → ℕ)
  | 0, _ => fun i => if i.val = 0 then 2 ^ K else 0
  | 1, f => f
  | m + 2, f =>
    let half := nfoldFpCyclicConv q K ((m + 2) / 2) f
    let sq := fpCyclicConv q K half half
    if (m + 2) % 2 = 0 then sq
    else fpCyclicConv q K sq f
termination_by m => m
decreasing_by omega

/-- N-fold exact cyclic convolution via binary method.
    Same structure as `nfoldFpCyclicConv` but without floor-division.
    This matches the binary method's grouping of convolutions. -/
def nfoldCyclicConv (q : ℕ) [NeZero q] : ℕ → (Fin q → ℕ) → (Fin q → ℕ)
  | 0, _ => fun i => if i.val = 0 then 1 else 0
  | 1, f => f
  | m + 2, f =>
    let half := nfoldCyclicConv q ((m + 2) / 2) f
    let sq := cyclicConv q half half
    if (m + 2) % 2 = 0 then sq
    else cyclicConv q sq f
termination_by m => m
decreasing_by omega

/-- Floor division is a lower bound: `a / d ≤ a` for natural numbers (when `d ≥ 1`). -/
private theorem div_le_self' (a d : ℕ) : a / d ≤ a := Nat.div_le_self a d

/-- Scalar multiplication distributes over `cyclicConv`:
    `cyclicConv q (c • f) g i = c * cyclicConv q f g i`. -/
theorem cyclicConv_const_mul_left {q : ℕ} [NeZero q] (c : ℕ) (f g : Fin q → ℕ) (i : Fin q) :
    cyclicConv q (fun j => c * f j) g i = c * cyclicConv q f g i := by
  simp only [cyclicConv]
  conv_rhs => rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Scalar multiplication distributes over `cyclicConv` in the second argument:
    `cyclicConv q f (c • g) i = c * cyclicConv q f g i`. -/
theorem cyclicConv_const_mul_right {q : ℕ} [NeZero q] (c : ℕ) (f g : Fin q → ℕ) (i : Fin q) :
    cyclicConv q f (fun j => c * g j) i = c * cyclicConv q f g i := by
  simp only [cyclicConv]
  conv_rhs => rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Both-side scaling: `cyclicConv q (c₁ • f) (c₂ • g) i = c₁ * c₂ * cyclicConv q f g i`. -/
theorem cyclicConv_const_mul_both {q : ℕ} [NeZero q] (c₁ c₂ : ℕ) (f g : Fin q → ℕ) (i : Fin q) :
    cyclicConv q (fun j => c₁ * f j) (fun j => c₂ * g j) i =
      c₁ * c₂ * cyclicConv q f g i := by
  rw [cyclicConv_const_mul_left, cyclicConv_const_mul_right]; ring

/-- Monotonicity of `iterCyclicConv` in the function argument. -/
theorem iterCyclicConv_mono {q : ℕ} [NeZero q] {f₁ f₂ : Fin q → ℕ}
    (hle : ∀ i, f₁ i ≤ f₂ i) (m : ℕ) (i : Fin q) :
    iterCyclicConv q m f₁ i ≤ iterCyclicConv q m f₂ i := by
  suffices ∀ j : Fin q, iterCyclicConv q m f₁ j ≤ iterCyclicConv q m f₂ j from this i
  induction m with
  | zero => intro j; simp [iterCyclicConv]
  | succ m ih =>
    intro j
    simp only [iterCyclicConv]
    exact le_trans (cyclicConv_mono_left ih j) (cyclicConv_mono_right hle j)

/-- Scaling lemma for `iterCyclicConv`:
    `iterCyclicConv q m (c • f) i = c^m * iterCyclicConv q m f i`. -/
theorem iterCyclicConv_const_mul {q : ℕ} [NeZero q] (c : ℕ) (f : Fin q → ℕ) (m : ℕ)
    (i : Fin q) :
    iterCyclicConv q m (fun j => c * f j) i = c ^ m * iterCyclicConv q m f i := by
  suffices ∀ j : Fin q,
      iterCyclicConv q m (fun j => c * f j) j = c ^ m * iterCyclicConv q m f j from this i
  induction m with
  | zero =>
    intro j; simp [iterCyclicConv, pow_zero]
  | succ m ih =>
    intro j
    simp only [iterCyclicConv, pow_succ]
    have hleft : iterCyclicConv q m (fun j => c * f j) =
        fun j => c ^ m * iterCyclicConv q m f j := funext ih
    rw [hleft, cyclicConv_const_mul_both]

/-- Key inequality: floor division of `cyclicConv` underestimates.
    If `f₁ ≤ f₂ * 2^K` pointwise and `g₁ ≤ g₂ * 2^K` pointwise, then
    `fpCyclicConv q K f₁ g₁ ≤ cyclicConv q f₂ g₂ * 2^K`.

    Proof: `fpCyclicConv q K f₁ g₁ i = cyclicConv q f₁ g₁ i / 2^K`.
    Since `cyclicConv` is monotone and bilinear,
    `cyclicConv q f₁ g₁ i ≤ cyclicConv q (f₂ * 2^K) (g₂ * 2^K) i = (2^K)^2 * cyclicConv q f₂ g₂ i`.
    So `cyclicConv q f₁ g₁ i / 2^K ≤ (2^K)^2 * cyclicConv q f₂ g₂ i / 2^K = 2^K * cyclicConv q f₂ g₂ i`. -/
theorem fpCyclicConv_le {q K : ℕ} [NeZero q] {f₁ f₂ g₁ g₂ : Fin q → ℕ}
    (hf : ∀ i, f₁ i ≤ f₂ i * 2 ^ K) (hg : ∀ i, g₁ i ≤ g₂ i * 2 ^ K) (i : Fin q) :
    fpCyclicConv q K f₁ g₁ i ≤ cyclicConv q f₂ g₂ i * 2 ^ K := by
  simp only [fpCyclicConv]
  set K₀ := 2 ^ K
  -- step 1: pointwise bound on convolution
  have h1 : cyclicConv q f₁ g₁ i ≤
      cyclicConv q (fun j => f₂ j * K₀) (fun j => g₂ j * K₀) i :=
    le_trans (cyclicConv_mono_left hf i) (cyclicConv_mono_right hg i)
  -- step 2: factor out K₀² from the upper bound
  have h2 : cyclicConv q (fun j => f₂ j * K₀) (fun j => g₂ j * K₀) i =
      K₀ * K₀ * cyclicConv q f₂ g₂ i := by
    have e1 : (fun j => f₂ j * K₀) = fun j => K₀ * f₂ j := funext fun j => mul_comm _ _
    have e2 : (fun j => g₂ j * K₀) = fun j => K₀ * g₂ j := funext fun j => mul_comm _ _
    rw [e1, e2, cyclicConv_const_mul_both]
  -- step 3: divide both sides by K₀
  calc cyclicConv q f₁ g₁ i / K₀
      ≤ (K₀ * K₀ * cyclicConv q f₂ g₂ i) / K₀ := Nat.div_le_div_right (h2 ▸ h1)
    _ = K₀ * cyclicConv q f₂ g₂ i := by
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    _ = cyclicConv q f₂ g₂ i * K₀ := mul_comm _ _

/-- The fp binary method underestimates the exact binary method, up to `2^K` scaling.

    `nfoldFpCyclicConv q K m f i ≤ nfoldCyclicConv q m f i * 2^K`

    Proof by well-founded induction on `m`, matching the binary method structure:
    - `m = 0`: both are point masses, related by factor `2^K`.
    - `m = 1`: both are `f`, and `f i ≤ f i * 2^K`.
    - `m = 2h` (even): `fpConv(half_fp, half_fp) ≤ conv(half_exact, half_exact) * 2^K`
      by `fpCyclicConv_le` with IH for `h`.
    - `m = 2h+1` (odd): `fpConv(sq_fp, f) ≤ conv(sq_exact, f) * 2^K` similarly. -/
private theorem nfoldFpCyclicConv_le_nfold {q K : ℕ} [NeZero q] (f : Fin q → ℕ) (m : ℕ) :
    ∀ (i : Fin q),
    nfoldFpCyclicConv q K m f i ≤ nfoldCyclicConv q m f i * 2 ^ K := by
  match m with
  | 0 =>
    intro i
    simp only [nfoldFpCyclicConv, nfoldCyclicConv]
    split <;> simp
  | 1 =>
    intro i
    simp only [nfoldFpCyclicConv, nfoldCyclicConv]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | m + 2 =>
    intro i
    set h := (m + 2) / 2
    have ih : ∀ j, nfoldFpCyclicConv q K h f j ≤ nfoldCyclicConv q h f j * 2 ^ K :=
      nfoldFpCyclicConv_le_nfold f h
    simp only [nfoldFpCyclicConv, nfoldCyclicConv]
    by_cases heven : (m + 2) % 2 = 0
    · -- Even case: fpConv(half_fp, half_fp) ≤ conv(half_exact, half_exact) * 2^K
      simp only [heven, ite_true]
      exact fpCyclicConv_le ih ih i
    · -- Odd case: fpConv(fpConv(half_fp, half_fp), f) ≤ conv(conv(half_exact, half_exact), f) * 2^K
      simp only [heven, ite_false]
      have h_sq : ∀ j, fpCyclicConv q K (nfoldFpCyclicConv q K h f) (nfoldFpCyclicConv q K h f) j ≤
          cyclicConv q (nfoldCyclicConv q h f) (nfoldCyclicConv q h f) j * 2 ^ K :=
        fun j => fpCyclicConv_le ih ih j
      exact fpCyclicConv_le h_sq (fun j => Nat.le_mul_of_pos_right _ (by positivity)) i

/-! ##### Cyclic convolution algebra

To connect `nfoldCyclicConv` (binary method) with `iterCyclicConv` (left-associated),
we need associativity and the splitting identity for iterated convolution. -/

/-- Convolution with the point mass at `0` is the identity (right). -/
theorem cyclicConv_right_delta {q : ℕ} [NeZero q] (f : Fin q → ℕ) (i : Fin q) :
    cyclicConv q f (fun j => if j.val = 0 then 1 else 0) i = f i := by
  simp only [cyclicConv]
  rw [Finset.sum_eq_single i]
  · -- Main term: j = i gives f(i) * 1
    show f i * (if (q + i.val - i.val) % q = 0 then 1 else 0) = f i
    have hq := NeZero.pos q
    have : q + i.val - i.val = q := by omega
    rw [this, Nat.mod_self]
    simp
  · -- Other terms vanish: (q + i - j) % q ≠ 0 when j ≠ i
    intro j _ hj
    have hj_val : j.val ≠ i.val := fun h => hj (Fin.ext h)
    have : (q + i.val - j.val) % q ≠ 0 := by
      intro h
      have hq := NeZero.pos q
      have hi := i.isLt
      have hj_lt := j.isLt
      by_cases hjle : j.val ≤ i.val
      · -- q + i.val - j.val ∈ [q, 2q), so mod q = i.val - j.val
        have hsub : q + i.val - j.val = q + (i.val - j.val) := by omega
        rw [hsub, Nat.add_mod_left] at h
        have := Nat.mod_eq_of_lt (show i.val - j.val < q by omega)
        rw [this] at h; omega
      · -- j.val > i.val: q + i.val - j.val ∈ (0, q), so mod q = itself ≠ 0
        push Not at hjle
        have hlt : q + i.val - j.val < q := by omega
        have hpos : 0 < q + i.val - j.val := by omega
        rw [Nat.mod_eq_of_lt hlt] at h; omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Convolution with the point mass at `0` is the identity (left). -/
theorem cyclicConv_left_delta {q : ℕ} [NeZero q] (f : Fin q → ℕ) (i : Fin q) :
    cyclicConv q (fun j => if j.val = 0 then 1 else 0) f i = f i := by
  simp only [cyclicConv]
  rw [Finset.sum_eq_single ⟨0, NeZero.pos q⟩]
  · -- Main term: j = 0 gives 1 * f((q + i - 0) % q) = f(i)
    simp only [ite_true, one_mul]
    have hq := NeZero.pos q
    have : (q + i.val - 0) % q = i.val := by
      rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    congr 1; exact Fin.ext this
  · -- Other terms vanish: if j.val ≠ 0 then ite = 0
    intro j _ hj
    have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `(q + (a + b) % q - a) % q = b` for cyclic-convolution reindexing. -/
private lemma cyclicConv_idx_inv₁ {q : ℕ} (_hq : 0 < q) (a b : Fin q) :
    (q + (a.val + b.val) % q - a.val) % q = b.val := by
  rcases Nat.lt_or_ge (a.val + b.val) q with h | h
  · rw [Nat.mod_eq_of_lt h, show q + (a.val + b.val) - a.val = q + b.val from by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]
  · rw [show a.val + b.val = q + (a.val + b.val - q) from by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (show a.val + b.val - q < q from by omega),
        show q + (a.val + b.val - q) - a.val = b.val from by omega,
        Nat.mod_eq_of_lt b.isLt]

/-- Helper: `(a + (q + j - a) % q) % q = j` for cyclic-convolution reindexing. -/
private lemma cyclicConv_idx_inv₂ {q : ℕ} (_hq : 0 < q) (a j : Fin q) :
    (a.val + (q + j.val - a.val) % q) % q = j.val := by
  rcases Nat.lt_or_ge j.val a.val with h | h
  · -- j < a: q + j - a < q, so mod is identity
    rw [Nat.mod_eq_of_lt (show q + j.val - a.val < q from by omega),
        show a.val + (q + j.val - a.val) = q + j.val from by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  · -- j ≥ a: q + j - a = q + (j - a), use add_mod_left
    rw [show q + j.val - a.val = q + (j.val - a.val) from by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val - a.val < q from by omega),
        show a.val + (j.val - a.val) = j.val from by omega, Nat.mod_eq_of_lt j.isLt]

/-- Helper: `(q + i - j) % q = (q + (q+i-a)%q - (q+j-a)%q) % q` (associativity index). -/
private lemma cyclicConv_idx_assoc {q : ℕ} (_hq : 0 < q) (i j a : Fin q) :
    (q + i.val - j.val) % q =
      (q + (q + i.val - a.val) % q - (q + j.val - a.val) % q) % q := by
  -- Local helpers: compute (q + x - a) % q
  have mod_ge : ∀ {x : Fin q}, x.val ≥ a.val →
      (q + x.val - a.val) % q = x.val - a.val := by
    intro x h
    rw [show q + x.val - a.val = q + (x.val - a.val) from by omega,
        Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
  have mod_lt : ∀ {x : Fin q}, x.val < a.val →
      (q + x.val - a.val) % q = q + x.val - a.val := by
    intro x h; exact Nat.mod_eq_of_lt (by omega)
  rcases Nat.lt_or_ge i.val a.val with hai | hai <;>
    rcases Nat.lt_or_ge j.val a.val with haj | haj
  · -- i < a, j < a: both mods are identity
    rw [mod_lt hai, mod_lt haj,
        show q + (q + i.val - a.val) - (q + j.val - a.val) = q + i.val - j.val from by omega]
  · -- i < a, j ≥ a: collapse to q + (q + i - j)
    rw [mod_lt hai, mod_ge haj,
        show q + (q + i.val - a.val) - (j.val - a.val) = q + (q + i.val - j.val) from by omega,
        Nat.add_mod_left]
  · -- i ≥ a, j < a: collapse to i - j
    rw [mod_ge hai, mod_lt haj]
    have hij : i.val - j.val < q := by omega
    rw [show q + (i.val - a.val) - (q + j.val - a.val) = i.val - j.val from by omega,
        Nat.mod_eq_of_lt hij,
        show q + i.val - j.val = q + (i.val - j.val) from by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hij]
  · -- i ≥ a, j ≥ a: both mods reduce, simplifies to same expression
    rw [mod_ge hai, mod_ge haj,
        show q + (i.val - a.val) - (j.val - a.val) = q + i.val - j.val from by omega]

/-- Cyclic convolution is associative.

    `cyclicConv q (cyclicConv q f g) h = cyclicConv q f (cyclicConv q g h)`

    Both sides equal `Σ_{j,k} f(k) * g((j-k)%q) * h((i-j)%q)`, with the two
    sides corresponding to different orders of summation + reindexing. -/
theorem cyclicConv_assoc {q : ℕ} [NeZero q] (f g h : Fin q → ℕ) (i : Fin q) :
    cyclicConv q (cyclicConv q f g) h i = cyclicConv q f (cyclicConv q g h) i := by
  have hq := NeZero.pos q
  simp only [cyclicConv]
  -- Distribute: (Σ ···) * h(…) on LHS; f(a) * (Σ ···) on RHS
  -- Then reassociate all products to right
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  -- Swap sum order on LHS: Σ_j Σ_a → Σ_a Σ_j
  conv_lhs => rw [Finset.sum_comm]
  -- For each fixed outer index a, biject the inner sum j ↦ (q+j-a)%q
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_nbij'
    (fun j => ⟨(q + j.val - a.val) % q, Nat.mod_lt _ hq⟩)
    (fun b => ⟨(a.val + b.val) % q, Nat.mod_lt _ hq⟩)
    (fun j _ => Finset.mem_univ _) (fun b _ => Finset.mem_univ _)
    (fun b _ => Fin.ext (cyclicConv_idx_inv₂ hq a b))
    (fun j _ => Fin.ext (cyclicConv_idx_inv₁ hq a j))
    fun j _ => by
      -- Only the h-argument differs; g-arguments match by proof irrelevance
      congr 2
      exact congrArg h (Fin.ext (cyclicConv_idx_assoc hq i j a))

/-- Splitting identity for iterated cyclic convolution:
    `iterCyclicConv q (a + b) f = cyclicConv q (iterCyclicConv q a f) (iterCyclicConv q b f)`. -/
theorem iterCyclicConv_add {q : ℕ} [NeZero q] (f : Fin q → ℕ) (a b : ℕ) (i : Fin q) :
    iterCyclicConv q (a + b) f i =
      cyclicConv q (iterCyclicConv q a f) (iterCyclicConv q b f) i := by
  suffices ∀ j : Fin q, iterCyclicConv q (a + b) f j =
      cyclicConv q (iterCyclicConv q a f) (iterCyclicConv q b f) j from this i
  induction b with
  | zero =>
    intro j
    simp only [Nat.add_zero, iterCyclicConv]
    exact (cyclicConv_right_delta _ _).symm
  | succ b ih =>
    intro j
    -- After simp [iterCyclicConv], goal becomes:
    -- cyclicConv q (iterCyclicConv q (Nat.add a b) f) f j =
    --   cyclicConv q (iterCyclicConv q a f) (cyclicConv q (iterCyclicConv q b f) f) j
    simp only [iterCyclicConv]
    have hleft : iterCyclicConv q (a + b) f =
        cyclicConv q (iterCyclicConv q a f) (iterCyclicConv q b f) := funext ih
    -- Need to handle Nat.add a b vs a + b
    change cyclicConv q (iterCyclicConv q (a + b) f) f j =
        cyclicConv q (iterCyclicConv q a f) (cyclicConv q (iterCyclicConv q b f) f) j
    rw [hleft]
    exact cyclicConv_assoc _ _ _ _

/-- The binary method for cyclic convolution gives the same result as left-associated
    iterated convolution. Proved using `iterCyclicConv_add` and `cyclicConv_assoc`. -/
theorem nfoldCyclicConv_eq_iterCyclicConv {q : ℕ} [NeZero q] (f : Fin q → ℕ) (m : ℕ) (i : Fin q) :
    nfoldCyclicConv q m f i = iterCyclicConv q m f i := by
  match m with
  | 0 => simp [nfoldCyclicConv, iterCyclicConv]
  | 1 =>
    simp only [nfoldCyclicConv, iterCyclicConv]
    exact (cyclicConv_left_delta _ _).symm
  | m + 2 =>
    set h := (m + 2) / 2
    have ih : ∀ j, nfoldCyclicConv q h f j = iterCyclicConv q h f j :=
      fun j => nfoldCyclicConv_eq_iterCyclicConv f h j
    simp only [nfoldCyclicConv]
    by_cases heven : (m + 2) % 2 = 0
    · -- m + 2 = 2h, so h + h = m + 2
      simp only [heven, ite_true]
      conv_lhs =>
        rw [show nfoldCyclicConv q h f = iterCyclicConv q h f from funext ih]
      -- cyclicConv (iter h) (iter h) i = iterCyclicConv (h + h) f i
      rw [← iterCyclicConv_add]
      congr 1; omega
    · -- m + 2 = 2h + 1
      simp only [heven, ite_false]
      conv_lhs =>
        rw [show nfoldCyclicConv q h f = iterCyclicConv q h f from funext ih]
      -- Goal: cyclicConv (cyclicConv (iter h) (iter h)) f i = iterCyclicConv (m+2) f i
      -- Use associativity: cyclicConv (cyclicConv A B) C = cyclicConv A (cyclicConv B C)
      rw [cyclicConv_assoc]
      -- Goal: cyclicConv (iter h) (cyclicConv (iter h) f) i = iterCyclicConv (m+2) f i
      -- cyclicConv (iter h) f is iterCyclicConv (h+1) f by definition
      change cyclicConv q (iterCyclicConv q h f) (iterCyclicConv q (h + 1) f) i =
          iterCyclicConv q (m + 2) f i
      rw [← iterCyclicConv_add (a := h) (b := h + 1)]
      congr 1; omega

/-- Main inductive bound: the n-fold fp cyclic convolution is a lower bound
    on the exact n-fold cyclic convolution, up to a `2^K` scaling factor.

    Precisely: `nfoldFpCyclicConv q K m f i ≤ iterCyclicConv q m f i * 2^K`. -/
theorem nfoldFpCyclicConv_le {q K : ℕ} [NeZero q] (f : Fin q → ℕ) :
    ∀ (m : ℕ) (i : Fin q),
    nfoldFpCyclicConv q K m f i ≤ iterCyclicConv q m f i * 2 ^ K := by
  intro m i
  calc nfoldFpCyclicConv q K m f i
      ≤ nfoldCyclicConv q m f i * 2 ^ K := nfoldFpCyclicConv_le_nfold f m i
    _ = iterCyclicConv q m f i * 2 ^ K := by
        rw [nfoldCyclicConv_eq_iterCyclicConv]

/-! #### Sparse–Math Bridge

We bridge the gap between the sparse `Array`-based computation
(`frodoFailureNumeratorSparse`) and the mathematical `Fin q → ℕ` functions
(`nfoldFpCyclicConv`, `cyclicConv`, etc.). -/

section SparseBridge

/-- Interpret a dense array as a function `Fin q → ℕ`. -/
def arrayEval (q : ℕ) (a : Array ℕ) : Fin q → ℕ :=
  fun i => a.getD i.val 0

/-- Interpret a sparse array as a function `Fin q → ℕ` via `toDense`. -/
def sparseEval (q : ℕ) (s : SparseArray) : Fin q → ℕ :=
  arrayEval q (toDense q s)

/-- Tail weight of a `Fin q → ℕ` function at the decryption failure threshold.
    This is the mathematical version of `sparseTailWeight`/`tailWeight`. -/
def funTailWeight (q B : ℕ) (f : Fin q → ℕ) : ℕ :=
  Finset.univ.sum fun (i : Fin q) =>
    if min i.val (q - i.val) ≥ q / 2 ^ (B + 1) then f i else 0

/-- Mathematical version of `frodoFailureNumeratorSparse`.
    Uses `nfoldFpCyclicConv` and `fpCyclicConv` (the `Fin q → ℕ` operations)
    instead of sparse Array operations. Takes the input as `Fin q → ℕ` functions. -/
def frodoFailureNumeratorMath (q K B : ℕ) [NeZero q]
    (prod_f noise_f : Fin q → ℕ) (m : ℕ) : ℕ :=
  let v := nfoldFpCyclicConv q K m prod_f
  let w := fpCyclicConv q K v noise_f
  funTailWeight q B w

/-- The mathematical version specialized to FrodoKEM parameters.
    Uses `arrayEval` to interpret the scaled mod-q arrays as `Fin q → ℕ` functions. -/
def frodoFailureNumeratorMathP (K : ℕ) (hK : K ≥ 32) : ℕ :=
  let prod_f := arrayEval (q p) (χ_prod_modq_scaled p K hK)
  let noise_f := arrayEval (q p) (χ_modq_scaled p K (by omega))
  frodoFailureNumeratorMath (q p) K (B p) prod_f noise_f (2 * n p)

/-! #### Sparse–Math Bridge Lemmas

We prove `frodoFailureNumeratorSparse = frodoFailureNumeratorMathP` by showing
each sparse operation preserves semantics under the `sparseEval` interpretation.

**Strategy.** We use the simp lemmas `Std.Legacy.Range.forIn_eq_forIn_range'` and
`List.forIn_pure_yield_eq_foldl` to convert `for`-loop code into `List.foldl`,
following the same methodology as the rest of the codebase (see Properties/). -/

/-- Helper: foldl of additive accumulation. -/
private lemma foldl_add_acc {α : Type} (l : List α) (g : α → ℕ) (acc : ℕ) :
    List.foldl (fun a j => a + g j) acc l = acc + (l.map g).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.map, List.sum_cons]; rw [ih]; omega

/-! ##### `toDense ∘ toSparse` round-trip -/

/-- `set!` at a different index preserves `getD`. -/
private lemma array_getD_set!_ne (a : Array ℕ) (i j : ℕ) (v : ℕ) (hne : i ≠ j) :
    (a.set! i v).getD j 0 = a.getD j 0 := by
  simp only [Array.getD, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  split
  · simp only [Array.getInternal, Array.toList_setIfInBounds, List.get_eq_getElem,
      List.getElem_set, hne, ↓reduceIte]
  · rfl

/-- `set!` at the same index writes the value. -/
private lemma array_getD_set!_eq (a : Array ℕ) (i : ℕ) (v : ℕ) (hi : i < a.size) :
    (a.set! i v).getD i 0 = v := by
  simp only [Array.getD, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hi, ↓reduceDIte,
    Array.getInternal, Array.toList_setIfInBounds, List.get_eq_getElem, List.getElem_set, ↓reduceIte]

/-- `set!` preserves array size. -/
private lemma array_size_set! (a : Array ℕ) (i : ℕ) (v : ℕ) :
    (a.set! i v).size = a.size := by
  simp [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- Shifting the initial accumulator of the contribution sum. -/
private lemma foldl_sum_acc_shift (s : Array (ℕ × ℕ)) (j : ℕ) (l : List ℕ) (a b : ℕ) :
    l.foldl (fun acc idx =>
      if (s.getD idx (0, 0)).1 = j then acc + (s.getD idx (0, 0)).2 else acc) (a + b) =
    a + l.foldl (fun acc idx =>
      if (s.getD idx (0, 0)).1 = j then acc + (s.getD idx (0, 0)).2 else acc) b := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]; split
    · rw [show a + b + (s.getD x (0, 0)).2 = a + (b + (s.getD x (0, 0)).2) from by omega]
      exact ih a (b + (s.getD x (0, 0)).2)
    · exact ih a b

/-- Core invariant for `toDense`: the foldl that performs `set!` operations
    on an array, evaluated at index `j`, equals the initial value plus the
    sum of all contributions to index `j`.

    This generalizes over the list of indices and the initial array, enabling
    induction on the list. -/
private lemma foldl_set_add_getD (s : Array (ℕ × ℕ)) (q j : ℕ) (hj : j < q) (l : List ℕ) :
    ∀ (init : Array ℕ), init.size = q →
    (l.foldl (fun arr idx =>
      if (s.getD idx (0, 0)).1 < q then
        arr.set! (s.getD idx (0, 0)).1 (arr.getD (s.getD idx (0, 0)).1 0 + (s.getD idx (0, 0)).2)
      else arr) init).getD j 0 =
    init.getD j 0 + l.foldl (fun acc idx =>
      if (s.getD idx (0, 0)).1 = j then acc + (s.getD idx (0, 0)).2 else acc) 0 := by
  induction l with
  | nil => intro init _; simp
  | cons x xs ih =>
    intro init hinit
    simp only [List.foldl]
    by_cases hpq : (s.getD x (0, 0)).1 < q
    · simp only [hpq, ↓reduceIte]
      by_cases hpj : (s.getD x (0, 0)).1 = j
      · simp only [hpj, ↓reduceIte]
        rw [ih (init.set! j (init.getD j 0 + (s.getD x (0, 0)).2))
          (by rw [array_size_set!, hinit])]
        rw [array_getD_set!_eq init j _ (by omega)]
        rw [show (0 : ℕ) + (s.getD x (0, 0)).2 = (s.getD x (0, 0)).2 from by omega]
        rw [show (s.getD x (0, 0)).2 = (s.getD x (0, 0)).2 + 0 from by omega]
        rw [foldl_sum_acc_shift]; omega
      · simp only [hpj, ↓reduceIte]
        rw [ih _ (by rw [array_size_set!, hinit])]
        rw [array_getD_set!_ne init (s.getD x (0, 0)).1 j _ hpj]
    · simp only [hpq, ↓reduceIte]
      by_cases hpj : (s.getD x (0, 0)).1 = j
      · omega
      · simp only [hpj, ↓reduceIte]; exact ih init hinit

/-- The sparse entries of an array up to index `n`, as a list of `(index, value)` pairs.
    Used as a pure specification for `toSparse`. -/
private def sparseEntries (a : Array ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    let prev := sparseEntries a n
    if a.getD n 0 > 0 then prev ++ [(n, a.getD n 0)] else prev

/-- Contribution of a list of pairs at index `j`: sum of `.2` for entries with `.1 = j`. -/
private def contribAt (pairs : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (pairs.filter (fun p => decide (p.1 = j))).map Prod.snd |>.sum

private lemma contribAt_append (l₁ l₂ : List (ℕ × ℕ)) (j : ℕ) :
    contribAt (l₁ ++ l₂) j = contribAt l₁ j + contribAt l₂ j := by
  simp [contribAt, List.filter_append, List.map_append, List.sum_append]

private lemma contribAt_singleton (p : ℕ × ℕ) (j : ℕ) :
    contribAt [p] j = if p.1 = j then p.2 else 0 := by
  simp [contribAt, List.filter]; split <;> simp_all

/-- After building `sparseEntries a n`, the contribution at index `j` is
    `a.getD j 0` if `j < n`, and `0` otherwise. -/
private lemma sparseEntries_contribAt (a : Array ℕ) (j : ℕ) (n : ℕ) (_hj : j < a.size) :
    contribAt (sparseEntries a n) j = if j < n then a.getD j 0 else 0 := by
  induction n with
  | zero => simp [sparseEntries, contribAt]
  | succ n ih =>
    unfold sparseEntries
    by_cases ha : a.getD n 0 > 0 <;> simp only [ha, ↓reduceIte]
    · rw [contribAt_append, ih, contribAt_singleton]
      by_cases hjn : j < n
      · rw [if_pos hjn, if_neg (show n ≠ j from by omega), if_pos (by omega)]; omega
      · rw [if_neg hjn]
        by_cases hjn2 : n = j
        · rw [if_pos hjn2, if_pos (by omega)]; simp [← hjn2]
        · rw [if_neg hjn2, if_neg (by omega)]
    · rw [ih]
      have ha0 : a.getD n 0 = 0 := by omega
      by_cases hjn : j < n
      · rw [if_pos hjn, if_pos (by omega)]
      · rw [if_neg hjn]
        by_cases hjn2 : j < n + 1
        · rw [if_pos hjn2]
          have hje : j = n := by omega
          rw [hje, ha0]
        · rw [if_neg hjn2]

/-- For the full array, the contribution equals the original value. -/
private lemma sparseEntries_full (a : Array ℕ) (j : ℕ) (hj : j < a.size) :
    contribAt (sparseEntries a a.size) j = a.getD j 0 := by
  rw [sparseEntries_contribAt a j a.size hj, if_pos hj]

/-- `(List.range s.size).map (s.getD · (0,0)) = s.toList`. -/
private lemma range_map_getD_eq_toList (s : Array (ℕ × ℕ)) :
    (List.range s.size).map (fun idx => s.getD idx (0, 0)) = s.toList := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, Array.length_toList]
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range]
    rw [Array.getD]
    have hi₃ : i < s.size := by rwa [Array.length_toList] at hi₂
    simp only [hi₃, ↓reduceDIte, Array.getInternal, List.get_eq_getElem]

/-- Index-based foldl over a sparse array = element-based foldl over its toList. -/
private lemma index_foldl_eq_list_foldl (s : Array (ℕ × ℕ)) (j : ℕ) :
    (List.range s.size).foldl (fun acc idx =>
      if (s.getD idx (0, 0)).1 = j then acc + (s.getD idx (0, 0)).2 else acc) 0 =
    s.toList.foldl (fun acc (p : ℕ × ℕ) => if p.1 = j then acc + p.2 else acc) 0 := by
  rw [← List.foldl_map (f := fun idx => s.getD idx (0, 0))
    (g := fun acc (p : ℕ × ℕ) => if p.1 = j then acc + p.2 else acc)]
  rw [range_map_getD_eq_toList]

/-- Foldl with conditional accumulation = filter + map + sum. -/
private lemma foldl_eq_filter_map_sum (pairs : List (ℕ × ℕ)) (j : ℕ) :
    pairs.foldl (fun acc (p : ℕ × ℕ) => if p.1 = j then acc + p.2 else acc) 0 =
    ((pairs.filter (fun p => decide (p.1 = j))).map Prod.snd).sum := by
  suffices h : ∀ (acc : ℕ),
    pairs.foldl (fun a (p : ℕ × ℕ) => if p.1 = j then a + p.2 else a) acc =
    acc + ((pairs.filter (fun p => decide (p.1 = j))).map Prod.snd).sum by
    have := h 0; simp at this; exact this
  induction pairs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl, List.filter]
    by_cases hxj : x.1 = j
    · simp only [hxj, decide_true, ↓reduceIte, List.map, List.sum_cons]
      rw [ih (acc + x.2)]; omega
    · simp only [hxj, decide_false, ↓reduceIte]
      exact ih acc

/-- `sparseEntries` equals a `List.foldl` over `List.range`. -/
private lemma sparseEntries_eq_foldl (a : Array ℕ) (n : ℕ) :
    sparseEntries a n = (List.range n).foldl (fun l idx =>
      if a.getD idx 0 > 0 then l ++ [(idx, a.getD idx 0)] else l) [] := by
  induction n with
  | zero => simp [sparseEntries]
  | succ n ih =>
    rw [sparseEntries, List.range_succ, List.foldl_append]
    simp only [List.foldl, ih]

/-- Array foldl with `push` produces the same `toList` as List foldl with `++`. -/
private lemma foldl_push_toList (a : Array ℕ) (l : List ℕ) :
    ∀ (init : Array (ℕ × ℕ)),
    (l.foldl (fun arr idx =>
      if a.getD idx 0 > 0 then arr.push (idx, a.getD idx 0) else arr) init).toList =
    l.foldl (fun lst idx =>
      if a.getD idx 0 > 0 then lst ++ [(idx, a.getD idx 0)] else lst) init.toList := by
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl]
    by_cases hfx : a.getD x 0 > 0 <;> simp only [hfx, ↓reduceIte]
    · rw [ih (init.push (x, a.getD x 0))]; simp [Array.toList_push]
    · exact ih init

/-- `toDense` applied to the result of `toSparse` gives back the original entries.

    The proof connects the imperative for-loops to `List.foldl` using
    `Std.Legacy.Range.forIn_eq_forIn_range'` and `List.forIn_pure_yield_eq_foldl`,
    then applies `foldl_set_add_getD` for the `toDense` loop invariant and
    `sparseEntries_full` for the `toSparse` contribution sum. -/
theorem toDense_toSparse_getD (a : Array ℕ) (q : ℕ) (hq : a.size = q) (i : ℕ) (hi : i < q) :
    (toDense q (toSparse a)).getD i 0 = a.getD i 0 := by
  -- Name the intermediate sparse array; pure x : Id α = x definitionally
  set s := toSparse a with hs_def
  -- Step 1: Apply foldl_set_add_getD to the toDense for-loop
  -- First convert toDense for-loop to foldl:
  show (toDense q s).getD i 0 = a.getD i 0
  simp only [toDense, bind_pure_comp, map_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  simp_rw [show ∀ (c : Prop) [Decidable c] (x y : Array ℕ),
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep (Array ℕ))) =
    pure (ForInStep.yield (if c then x else y)) from by intros; split <;> rfl]
  simp only [List.forIn_pure_yield_eq_foldl]
  -- Now have: (foldl toDenseBody (replicate q 0) (range' 0 s.size')).getD i 0 = a.getD i 0
  -- where the foldl body matches foldl_set_add_getD's form.
  -- Apply the invariant:
  show (List.foldl _ (Array.replicate q 0) _).getD i 0 = a.getD i 0
  rw [foldl_set_add_getD s q i hi (List.range' 0 _) (Array.replicate q 0) (by simp [Array.size_replicate])]
  -- Now: (Array.replicate q 0).getD i 0 + (contribution foldl) = a.getD i 0
  simp only [Array.getD, Array.size_replicate, hi, ↓reduceDIte,
    Array.getInternal, Array.toList_replicate, List.get_eq_getElem, List.getElem_replicate,
    Nat.zero_add]
  -- Goal: contribution foldl over List.range' ... = a.getD i 0
  -- Simplify range': (s.size - 0 + 1 - 1) / 1 = s.size
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  -- The foldl uses `s.getD idx (0,0)` in expanded form (dite on idx < s.size).
  -- Rewrite back to s.getD:
  simp_rw [show ∀ idx, (if h : idx < Array.size s then s.toList[idx] else (0, 0)) =
    s.getD idx (0, 0) from fun idx => by
    simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
  -- Convert List.range' 0 s.size to List.range s.size
  rw [← List.range_eq_range' (n := s.size)]
  rw [index_foldl_eq_list_foldl s i]
  -- Goal: s.toList.foldl (fun acc p => if p.1 = i then acc + p.2 else acc) 0 = a.getD i 0
  rw [foldl_eq_filter_map_sum s.toList i]
  -- Now need: ((toSparse a).toList.filter ...).map .. |>.sum = a.getD i 0
  -- Step 3: Connect (toSparse a).toList to sparseEntries a a.size
  -- Convert the toSparse for-loop to a list foldl:
  have htoList : s.toList = sparseEntries a a.size := by
    rw [hs_def]
    -- Convert toSparse for-loop to foldl
    simp only [toSparse, bind_pure_comp, map_pure,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
    simp_rw [show ∀ (c : Prop) [Decidable c] (x y : SparseArray),
      (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep SparseArray)) =
      pure (ForInStep.yield (if c then x else y)) from by intros; split <;> rfl]
    simp only [List.forIn_pure_yield_eq_foldl]
    -- Now: the array foldl with push → list foldl with ++
    show (List.foldl (fun arr idx =>
      if a.getD idx 0 > 0 then arr.push (idx, a.getD idx 0) else arr)
      #[] (List.range' 0 a.size)).toList = sparseEntries a a.size
    rw [← List.range_eq_range']
    rw [foldl_push_toList a (List.range a.size) #[]]
    rw [← sparseEntries_eq_foldl]
  rw [htoList]
  -- Goal: filter+map+sum over sparseEntries = a.getD i 0
  -- The LHS is exactly contribAt (sparseEntries a a.size) i
  change contribAt (sparseEntries a a.size) i = _
  rw [sparseEntries_full a i (by omega)]
  -- Goal: a.getD i 0 = if h : i < a.size then a.toList[i] else 0
  simp [Array.getD, show i < a.size from by omega]

/-- `sparseEval ∘ toSparse = arrayEval` on arrays of the right size. -/
theorem sparseEval_toSparse (a : Array ℕ) (q : ℕ) (hq : a.size = q) :
    sparseEval q (toSparse a) = arrayEval q a := by
  ext ⟨i, hi⟩
  simp only [sparseEval, arrayEval]
  exact toDense_toSparse_getD a q hq i hi

/-- All entries in `sparseEntries` have indices less than `n`. -/
private lemma sparseEntries_indices_lt (a : Array ℕ) (n : ℕ) :
    ∀ p ∈ sparseEntries a n, p.1 < n := by
  induction n with
  | zero => simp [sparseEntries]
  | succ n ih =>
    intro p hp
    simp only [sparseEntries] at hp
    by_cases ha : a.getD n 0 > 0
    · simp only [ha, ↓reduceIte] at hp
      rcases List.mem_append.mp hp with h | h
      · exact Nat.lt_succ_of_lt (ih p h)
      · simp only [List.mem_singleton] at h; subst h; omega
    · simp only [ha, ↓reduceIte] at hp
      exact Nat.lt_succ_of_lt (ih p hp)

/-- `toSparse` produces entries with indices less than the input array's size. -/
theorem toSparse_indices_lt (a : Array ℕ) :
    ∀ k, k < (toSparse a).size → ((toSparse a).getD k (0, 0)).1 < a.size := by
  -- toSparse a .toList = sparseEntries a a.size (proved in toDense_toSparse_getD)
  have htoList : (toSparse a).toList = sparseEntries a a.size := by
    simp only [toSparse, bind_pure_comp, map_pure,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
    simp_rw [show ∀ (c : Prop) [Decidable c] (x y : SparseArray),
      (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep SparseArray)) =
      pure (ForInStep.yield (if c then x else y)) from by intros; split <;> rfl]
    simp only [List.forIn_pure_yield_eq_foldl]
    show (List.foldl (fun arr idx =>
      if a.getD idx 0 > 0 then arr.push (idx, a.getD idx 0) else arr)
      #[] (List.range' 0 a.size)).toList = sparseEntries a a.size
    rw [← List.range_eq_range']
    rw [foldl_push_toList a (List.range a.size) #[]]
    rw [← sparseEntries_eq_foldl]
  intro k hk
  -- getD k accesses toList[k] when k < size
  have hk' : k < (toSparse a).toList.length := by rwa [Array.length_toList]
  rw [Array.getD, dif_pos hk]
  simp only [Array.getInternal, List.get_eq_getElem]
  -- (toSparse a).toList[k] ∈ sparseEntries a a.size
  have hmem : (toSparse a).toList[k] ∈ sparseEntries a a.size := by
    rw [← htoList]; exact List.getElem_mem hk'
  exact sparseEntries_indices_lt a a.size _ hmem

/-! ##### `sparseConvMod` computes `cyclicConv` -/

/-- Inner foldl of `setIfInBounds` preserves array size. -/
private lemma inner_foldl_set_size {α : Type} (inner : List α)
    (f g : Array ℕ → α → ℕ) (arr : Array ℕ) :
    (inner.foldl (fun b a₁ => b.setIfInBounds (f b a₁) (g b a₁)) arr).size = arr.size := by
  induction inner generalizing arr with
  | nil => simp
  | cons y ys ih => simp only [List.foldl]; rw [ih]; exact Array.size_setIfInBounds

/-- Nested double foldl of `setIfInBounds` preserves array size. -/
private lemma nested_foldl_set_size {α β : Type} (outer : List α) (inner : List β)
    (f g : Array ℕ → α → β → ℕ) (arr : Array ℕ) :
    (outer.foldl (fun b a => inner.foldl (fun b a₁ => b.setIfInBounds (f b a a₁) (g b a a₁)) b) arr).size =
    arr.size := by
  induction outer generalizing arr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]; rw [ih]
    exact inner_foldl_set_size inner (f · x ·) (g · x ·) arr

/-- Flattening a nested foldl into a single foldl over the product list. -/
private lemma foldl_map_pair {α β γ : Type} (inner : List β) (x : α)
    (f : γ → α → β → γ) (init : γ) :
    inner.foldl (fun b a₁ => f b x a₁) init =
    (inner.map (fun a₁ => (x, a₁))).foldl (fun b (p : α × β) => f b p.1 p.2) init := by
  induction inner generalizing init with
  | nil => simp
  | cons y ys ih => simp only [List.map, List.foldl]; exact ih (f init x y)

private lemma foldl_nested_eq_foldl_flat {α β γ : Type} (outer : List α) (inner : List β)
    (f : γ → α → β → γ) (init : γ) :
    outer.foldl (fun b a => inner.foldl (fun b a₁ => f b a a₁) b) init =
    (outer.flatMap (fun a => inner.map (fun a₁ => (a, a₁)))).foldl
      (fun b (p : α × β) => f b p.1 p.2) init := by
  induction outer generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl, List.flatMap_cons, List.foldl_append]
    rw [ih]; congr 1
    exact foldl_map_pair inner x f init

/-- Accumulator shift for conditional foldl: `foldl(init + delta) = foldl(init) + delta`. -/
private lemma foldl_cond_acc_shift_gen (l : List ℕ) (pred : ℕ → Prop) [DecidablePred pred]
    (delta : ℕ → ℕ) (a b : ℕ) :
    l.foldl (fun acc idx => if pred idx then acc + delta idx else acc) (a + b) =
    a + l.foldl (fun acc idx => if pred idx then acc + delta idx else acc) b := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]; split
    · rw [show a + b + delta x = a + (b + delta x) from by omega]; exact ih a (b + delta x)
    · exact ih a b

/-- Functional variant of `foldl_set_add_getD`: characterizes the result of
    a foldl of `set!` operations at position `j` in terms of a conditional sum.
    Uses explicit position and delta functions instead of array indexing. -/
private lemma foldl_set_add_getD_fn (q j : ℕ) (hj : j < q) (l : List ℕ)
    (pos : ℕ → ℕ) (delta : ℕ → ℕ) :
    ∀ (init : Array ℕ), init.size = q →
    (l.foldl (fun arr idx => arr.set! (pos idx) (arr.getD (pos idx) 0 + delta idx)) init).getD j 0 =
    init.getD j 0 + l.foldl (fun acc idx =>
      if pos idx = j then acc + delta idx else acc) 0 := by
  induction l with
  | nil => intro init _; simp
  | cons x xs ih =>
    intro init hinit; simp only [List.foldl]
    by_cases hpj : pos x = j
    · simp only [hpj, ↓reduceIte]
      rw [ih (init.set! j (init.getD j 0 + delta x)) (by rw [array_size_set!, hinit])]
      rw [array_getD_set!_eq init j _ (hinit ▸ hj)]
      rw [show (0 : ℕ) + delta x = delta x + 0 from by omega]
      rw [foldl_cond_acc_shift_gen]; omega
    · simp only [hpj, ↓reduceIte]
      rw [ih (init.set! (pos x) _) (by rw [array_size_set!, hinit])]
      rw [array_getD_set!_ne init (pos x) j _ hpj]

/-- `sparseConvMod` produces an array of size `q`. -/
theorem sparseConvMod_size (q : ℕ) (s₁ s₂ : SparseArray) :
    (sparseConvMod q s₁ s₂).size = q := by
  simp only [sparseConvMod, bind_pure_comp, map_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, Array.set!_eq_setIfInBounds]
  show (List.foldl _ (Array.replicate q 0) _).size = q
  rw [nested_foldl_set_size, Array.size_replicate]

/-- `(j₁ + j₂) % q = i ↔ j₂ = (q + i - j₁) % q` for naturals less than `q`. -/
private lemma mod_add_eq_iff (j₁ j₂ i q : ℕ) (hq : 0 < q) (hj₁ : j₁ < q) (hj₂ : j₂ < q)
    (hi : i < q) :
    (j₁ + j₂) % q = i ↔ j₂ = (q + i - j₁) % q := by
  rcases Nat.lt_or_ge (j₁ + j₂) q with h3 | h3 <;>
    rcases Nat.lt_or_ge (q + i - j₁) q with h4 | h4
  · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]; omega
  · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h4]; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)]; omega

/-- Converting a conditional foldl to a `Finset.range` sum. -/
private theorem foldl_cond_eq_finset_sum (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc k => if p k then acc + f k else acc) 0 =
    (Finset.range n).sum (fun k => if p k then f k else 0) := by
  suffices h : ∀ acc,
      (List.range n).foldl (fun a k => if p k then a + f k else a) acc =
      acc + (Finset.range n).sum (fun k => if p k then f k else 0) by
    have := h 0; simp at this; exact this
  induction n with
  | zero => intro acc; simp
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl]; rw [ih]
    split <;> omega

/-- `sparseEval q s j` as a `Finset.range` sum over entries. -/
private theorem sparseEval_as_finset_sum (q : ℕ) [NeZero q] (s : SparseArray)
    (_hs : ∀ k, k < s.size → (s.getD k (0, 0)).1 < q)
    (j : ℕ) (hj : j < q) :
    sparseEval q s ⟨j, hj⟩ =
      (Finset.range s.size).sum (fun k =>
        if (s.getD k (0, 0)).1 = j then (s.getD k (0, 0)).2 else 0) := by
  simp only [sparseEval, arrayEval]
  simp only [toDense, bind_pure_comp, map_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  simp_rw [show ∀ (c : Prop) [Decidable c] (x y : Array ℕ),
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep (Array ℕ))) =
    pure (ForInStep.yield (if c then x else y)) from by intros; split <;> rfl]
  simp only [List.forIn_pure_yield_eq_foldl]
  show (List.foldl _ (Array.replicate q 0) _).getD j 0 = _
  simp_rw [show ∀ idx, (if h : idx < Array.size s then Array.getInternal s idx h else (0, 0)) =
    s.getD idx (0, 0) from fun idx => by
    simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  rw [← List.range_eq_range' (n := s.size)]
  rw [foldl_set_add_getD s q j hj (List.range s.size) (Array.replicate q 0)
    (by simp [Array.size_replicate])]
  simp only [Array.getD, Array.size_replicate, hj, ↓reduceDIte,
    Array.getInternal, Array.toList_replicate, List.get_eq_getElem,
    List.getElem_replicate, Nat.zero_add]
  -- Fold dite back to getD
  simp_rw [show ∀ idx, (if h : idx < Array.size s then s.toList[idx] else (0, 0)) =
    s.getD idx (0, 0) from fun idx => by
    simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
  rw [foldl_cond_eq_finset_sum s.size _ _]

/-- Factoring a constant out of a conditional `Finset.sum`. -/
private theorem finset_sum_ite_mul_left {n : ℕ} (c : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℕ) :
    (Finset.range n).sum (fun k => if p k then c * f k else 0) =
    c * (Finset.range n).sum (fun k => if p k then f k else 0) := by
  simp_rw [show ∀ k, (if p k then c * f k else 0) = c * (if p k then f k else 0) from
    fun k => by split <;> simp]
  rw [← Finset.mul_sum]

/-- Regrouping: sum over entries grouped by key equals sum over keys of (entry-sum * value).
    Σ_a f(a) * g(key(a)) = Σ_{j : Fin q} (Σ_{a: key(a)=j} f(a)) * g(j),
    where `key(a)` maps each entry index `a < N` to some `Fin q`. -/
private theorem sum_regroup_by_key (q N : ℕ) [NeZero q]
    (key : ℕ → Fin q) (f g : ℕ → ℕ) :
    (Finset.range N).sum (fun a => f a * g (key a).val) =
    Finset.univ.sum (fun j : Fin q =>
      (Finset.range N).sum (fun a => if key a = j then f a else 0) * g j.val) := by
  conv_rhs => arg 2; ext j; rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (key a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The dense array produced by `sparseConvMod` evaluates to `cyclicConv` of the
    sparse evaluations. -/
theorem arrayEval_sparseConvMod (q : ℕ) [NeZero q] (s₁ s₂ : SparseArray)
    (hs₁ : ∀ k, k < s₁.size → (s₁.getD k (0, 0)).1 < q)
    (hs₂ : ∀ k, k < s₂.size → (s₂.getD k (0, 0)).1 < q) :
    arrayEval q (sparseConvMod q s₁ s₂) = cyclicConv q (sparseEval q s₁) (sparseEval q s₂) := by
  ext ⟨i, hi⟩
  simp only [arrayEval, cyclicConv]
  -- Convert sparseConvMod for-loops to foldl
  simp only [sparseConvMod, bind_pure_comp, map_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, Array.set!_eq_setIfInBounds]
  -- LHS: nested foldl wrapped in Id monad. Collapse the wrapper.
  show (List.foldl _ (Array.replicate q 0) _).getD i 0 = _
  -- Rewrite getInternal → getD
  simp_rw [show ∀ idx, (if h : idx < s₁.size then Array.getInternal s₁ idx h else (0, 0)) =
    s₁.getD idx (0, 0) from fun idx => by
    simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
  simp_rw [show ∀ idx, (if h : idx < s₂.size then Array.getInternal s₂ idx h else (0, 0)) =
    s₂.getD idx (0, 0) from fun idx => by
    simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
  -- Convert range' to range
  rw [← List.range_eq_range' (n := s₁.size), ← List.range_eq_range' (n := s₂.size)]
  conv_lhs => arg 1; arg 1; ext b a; arg 1; ext b' a₁
              rw [show b'.setIfInBounds _ _ = b'.set! _ _ from (Array.set!_eq_setIfInBounds).symm]
  -- Now in set! form. Apply foldl_set_add_getD_fn for the inner loop at each outer step.
  -- Combined outer induction:
  -- After processing outer entries, result.getD i 0 = 0 + double contribution sum.
  -- Then show the double contribution sum = cyclicConv.
  have hq := NeZero.pos q
  -- Step 1: LHS = double contribution sum (by outer induction + foldl_set_add_getD_fn)
  suffices h_lhs : ∀ (l₁ : List ℕ) (init : Array ℕ), init.size = q →
    (l₁.foldl (fun b a => (List.range s₂.size).foldl (fun b a₁ =>
      b.set! (((s₁.getD a (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q)
        (b.getD (((s₁.getD a (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q) 0 +
          (s₁.getD a (0,0)).2 * (s₂.getD a₁ (0,0)).2)) b) init).getD i 0 =
    init.getD i 0 + l₁.foldl (fun acc a =>
      acc + (List.range s₂.size).foldl (fun acc a₁ =>
        if ((s₁.getD a (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q = i
        then acc + (s₁.getD a (0,0)).2 * (s₂.getD a₁ (0,0)).2 else acc) 0) 0 by
    rw [h_lhs (List.range s₁.size) (Array.replicate q 0) (by simp [Array.size_replicate])]
    simp only [Array.getD, Array.size_replicate, hi, ↓reduceDIte,
      Array.getInternal, Array.toList_replicate, List.get_eq_getElem,
      List.getElem_replicate, Nat.zero_add]
    -- Now: double contribution sum = Σ_j sparseEval(j) * sparseEval(idx(j))
    -- This is: Σ_{a < s₁.size} Σ_{a₁ < s₂.size} if match then v₁*v₂ else 0
    --        = Σ_{j:Fin q} f(j) * g((q+i-j)%q)
    -- Connect via index_foldl_eq_list_foldl and sparseEval expansion.
    -- Sum reorganization: double foldl over indices = Finset.sum of products.
    -- Both sides compute Σ v₁*v₂ for entry pairs where (j₁+j₂)%q = i.
    -- LHS iterates over entry indices; RHS iterates over Fin q positions.
    --
    -- Convert LHS outer foldl to a sum using foldl_add_acc:
    rw [foldl_add_acc]
    -- LHS: ((List.range s₁.size).map (fun a => inner_foldl(a))).sum
    -- Convert each inner foldl to a sum using foldl_eq_filter_map_sum-style reasoning:
    -- inner_foldl(a) = Σ_{a₁ < s₂.size} if match then s₁[a].2 * s₂[a₁].2 else 0
    --
    -- RHS: Σ_{j:Fin q} sparseEval q s₁ j * sparseEval q s₂ ⟨(q+i-j)%q,_⟩
    -- sparseEval q s j = (toDense q s).getD j 0
    -- = Σ_{k < s.size, s[k].1=j} s[k].2  (by toDense invariant)
    --
    -- So RHS = Σ_j (Σ_{a, s₁[a].1=j} s₁[a].2) * (Σ_{a₁, s₂[a₁].1=(q+i-j)%q} s₂[a₁].2)
    -- = Σ_j Σ_{a, s₁[a].1=j} Σ_{a₁, s₂[a₁].1=(q+i-j)%q} s₁[a].2 * s₂[a₁].2
    -- = Σ_a Σ_{a₁} if (s₁[a].1+s₂[a₁].1)%q=i then s₁[a].2 * s₂[a₁].2 else 0
    -- (by regrouping: each pair (a,a₁) contributes under j=s₁[a].1 when condition holds)
    -- = LHS
    --
    -- This is the KEY algebraic identity. Prove it.
    simp only [Nat.zero_add]
    -- Rewrite dite forms back to getD
    simp_rw [show ∀ idx, (if h : idx < s₁.size then s₁.toList[idx] else (0, 0)) =
      s₁.getD idx (0, 0) from fun idx => by
      simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
    simp_rw [show ∀ idx, (if h : idx < s₂.size then s₂.toList[idx] else (0, 0)) =
      s₂.getD idx (0, 0) from fun idx => by
      simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
    -- ═══════════════════════════════════════════════════════════════
    -- Key algebraic identity:
    -- Σ_a (inner_foldl(a)) = Σ_{j:Fin q} sparseEval(s₁,j) * sparseEval(s₂,target(j))
    --
    -- Strategy: convert foldls → Finset sums, factor constants,
    -- recognize sparseEval, regroup by key.
    -- ═══════════════════════════════════════════════════════════════
    -- Step 1: Convert each inner foldl to a Finset.range sum
    have h_foldl_to_sum : ∀ a,
        (List.range s₂.size).foldl (fun acc a₁ =>
          if ((s₁.getD a (0, 0)).1 + (s₂.getD a₁ (0, 0)).1) % q = i
          then acc + (s₁.getD a (0, 0)).2 * (s₂.getD a₁ (0, 0)).2 else acc) 0 =
        (Finset.range s₂.size).sum (fun a₁ =>
          if ((s₁.getD a (0, 0)).1 + (s₂.getD a₁ (0, 0)).1) % q = i
          then (s₁.getD a (0, 0)).2 * (s₂.getD a₁ (0, 0)).2 else 0) :=
      fun a => foldl_cond_eq_finset_sum s₂.size _ _
    simp_rw [h_foldl_to_sum]
    -- Step 2: For each a with a < s₁.size, rewrite condition and factor out v₁
    -- The condition (s₁[a].1 + s₂[a₁].1) % q = i is equivalent to
    -- s₂[a₁].1 = (q + i - s₁[a].1) % q (by mod_add_eq_iff), when both are < q.
    -- Then factor out s₁[a].2 from the sum.
    have h_inner : ∀ a ∈ List.range s₁.size,
        (Finset.range s₂.size).sum (fun a₁ =>
          if ((s₁.getD a (0, 0)).1 + (s₂.getD a₁ (0, 0)).1) % q = i
          then (s₁.getD a (0, 0)).2 * (s₂.getD a₁ (0, 0)).2 else 0) =
        (s₁.getD a (0, 0)).2 *
          sparseEval q s₂ ⟨(q + i - (s₁.getD a (0, 0)).1) % q,
            Nat.mod_lt _ hq⟩ := by
      intro a ha
      simp only [List.mem_range] at ha
      have hj₁ : (s₁.getD a (0, 0)).1 < q := hs₁ a ha
      -- Rewrite condition using mod_add_eq_iff
      conv_lhs => arg 2; ext a₁
                  rw [show (if ((s₁.getD a (0, 0)).1 + (s₂.getD a₁ (0, 0)).1) % q = i
                    then (s₁.getD a (0, 0)).2 * (s₂.getD a₁ (0, 0)).2 else 0) =
                    (if (s₂.getD a₁ (0, 0)).1 = (q + i - (s₁.getD a (0, 0)).1) % q
                    then (s₁.getD a (0, 0)).2 * (s₂.getD a₁ (0, 0)).2 else 0) from by
                    congr 1; ext
                    exact mod_add_eq_iff _ _ _ _ hq hj₁
                      (by by_cases ha₁ : a₁ < s₂.size
                          · exact hs₂ a₁ ha₁
                          · simp [Array.getD, show ¬(a₁ < s₂.size) from ha₁]
                            exact NeZero.pos q) hi]
      -- Factor out the constant (s₁.getD a).2
      rw [finset_sum_ite_mul_left]
      -- Match with sparseEval
      rw [← sparseEval_as_finset_sum q s₂ hs₂ _ (Nat.mod_lt _ hq)]
    -- Step 3: Rewrite the outer map using h_inner
    rw [show (List.range s₁.size).map (fun a =>
          (Finset.range s₂.size).sum (fun a₁ =>
            if ((s₁.getD a (0, 0)).1 + (s₂.getD a₁ (0, 0)).1) % q = i
            then (s₁.getD a (0, 0)).2 * (s₂.getD a₁ (0, 0)).2 else 0)) =
        (List.range s₁.size).map (fun a =>
          (s₁.getD a (0, 0)).2 *
            sparseEval q s₂ ⟨(q + i - (s₁.getD a (0, 0)).1) % q, Nat.mod_lt _ hq⟩) from
      List.map_congr_left h_inner]
    -- Step 4: Convert List.map.sum to Finset.range.sum
    rw [show ∀ (f : ℕ → ℕ),
        ((List.range s₁.size).map f).sum = (Finset.range s₁.size).sum f from by
      intro f; induction s₁.size with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append,
          Finset.sum_range_succ, ih]; simp]
    -- Step 5: Define the key function and apply sum_regroup_by_key
    -- key(a) = ⟨(s₁.getD a).1, ...⟩ : Fin q
    -- f(a) = (s₁.getD a).2
    -- g(j) = sparseEval q s₂ ⟨(q+i-j)%q, _⟩
    -- We need: Σ_a f(a) * g(key(a)) = Σ_j sparseEval(s₁, j) * g(j)
    -- which is sum_regroup_by_key, composed with sparseEval_as_finset_sum
    -- But we need key(a).val to work out correctly.
    -- For a < s₁.size: key(a) = ⟨(s₁.getD a).1, hs₁ a ha⟩
    -- For a ≥ s₁.size: (s₁.getD a).1 = 0, (s₁.getD a).2 = 0, so term is 0
    -- So the sum effectively only ranges over a < s₁.size.
    -- Define key: for a in range, key(a) = ⟨(s₁.getD a).1, ...⟩
    set key := fun (a : ℕ) =>
      (⟨(s₁.getD a (0, 0)).1 % q, Nat.mod_lt _ hq⟩ : Fin q) with key_def
    -- For a < s₁.size, key(a).val = (s₁.getD a).1 (since it's already < q)
    have hkey_val : ∀ a, a < s₁.size →
        (key a).val = (s₁.getD a (0, 0)).1 := by
      intro a ha; exact Nat.mod_eq_of_lt (hs₁ a ha)
    -- The sparseEval q s₂ argument only depends on (s₁.getD a).1:
    -- (q + i - key(a).val) % q = (q + i - (s₁.getD a).1) % q for a < s₁.size
    -- For a ≥ s₁.size, f(a) = 0, so terms vanish and we don't care.
    -- Rewrite the sum body to use key(a).val and apply sum_regroup_by_key
    rw [show (Finset.range s₁.size).sum (fun a =>
          (s₁.getD a (0, 0)).2 *
            sparseEval q s₂ ⟨(q + i - (s₁.getD a (0, 0)).1) % q, Nat.mod_lt _ hq⟩) =
        (Finset.range s₁.size).sum (fun a =>
          (s₁.getD a (0, 0)).2 *
            (fun j => sparseEval q s₂ ⟨(q + i - j) % q, Nat.mod_lt _ hq⟩) (key a).val) from by
      apply Finset.sum_congr rfl; intro a ha
      simp only [Finset.mem_range] at ha
      rw [hkey_val a ha]]
    rw [sum_regroup_by_key q s₁.size key
      (fun a => (s₁.getD a (0, 0)).2)
      (fun j => sparseEval q s₂ ⟨(q + i - j) % q, Nat.mod_lt _ hq⟩)]
    -- Step 6: Match the grouped inner sum with sparseEval q s₁
    -- Need: (Finset.range s₁.size).sum (fun a => if key a = j then (s₁.getD a).2 else 0)
    --      = sparseEval q s₁ j
    -- This follows from sparseEval_as_finset_sum after noting key a = j ↔ (s₁.getD a).1 = j.val
    congr 1; ext j
    congr 1
    -- Rewrite `key a = j` to `(s₁.getD a).1 = j.val` for a in range
    rw [show (Finset.range s₁.size).sum (fun a => if key a = j then (s₁.getD a (0, 0)).2 else 0) =
        (Finset.range s₁.size).sum (fun a =>
          if (s₁.getD a (0, 0)).1 = j.val then (s₁.getD a (0, 0)).2 else 0) from by
      apply Finset.sum_congr rfl; intro a ha
      simp only [Finset.mem_range] at ha
      simp only [show key a = j ↔ (s₁.getD a (0, 0)).1 = j.val from
        ⟨fun h => hkey_val a ha ▸ congrArg Fin.val h,
         fun h => Fin.ext (by rw [hkey_val a ha]; exact h)⟩]]
    exact (sparseEval_as_finset_sum q s₁ hs₁ j.val j.isLt).symm
  -- Prove h_lhs by outer induction
  intro l₁
  induction l₁ with
  | nil => intro init hinit; simp
  | cons x xs ih =>
    intro init hinit; simp only [List.foldl]
    -- Inner foldl result and its size
    have hinner_size : ((List.range s₂.size).foldl (fun b a₁ =>
      b.set! (((s₁.getD x (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q)
        (b.getD (((s₁.getD x (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q) 0 +
          (s₁.getD x (0,0)).2 * (s₂.getD a₁ (0,0)).2)) init).size = q := by
      conv_lhs => arg 1; arg 1; ext b a₁; rw [Array.set!_eq_setIfInBounds]
      rw [inner_foldl_set_size]; exact hinit
    -- Apply IH to the result of the inner foldl
    rw [ih _ hinner_size]
    -- Inner foldl getD at i = init.getD i + contribution
    rw [foldl_set_add_getD_fn q i hi (List.range s₂.size)
      (fun a₁ => ((s₁.getD x (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q)
      (fun a₁ => (s₁.getD x (0,0)).2 * (s₂.getD a₁ (0,0)).2) init hinit]
    -- Align: LHS has "init.getD i 0 + x_contrib + foldl(0, xs)"
    -- RHS has "init.getD i 0 + foldl(0 + x_contrib, xs)"
    -- Use accumulator shift: foldl(0 + x_contrib, xs) = x_contrib + foldl(0, xs)
    set x_contrib := (List.range s₂.size).foldl (fun acc a₁ =>
      if ((s₁.getD x (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q = i
      then acc + (s₁.getD x (0,0)).2 * (s₂.getD a₁ (0,0)).2 else acc) 0
    set outerBody := fun (acc : ℕ) (idx : ℕ) =>
      acc + (List.range s₂.size).foldl (fun acc a₁ =>
        if ((s₁.getD idx (0,0)).1 + (s₂.getD a₁ (0,0)).1) % q = i
        then acc + (s₁.getD idx (0,0)).2 * (s₂.getD a₁ (0,0)).2 else acc) 0
    -- Shift: foldl outerBody (0 + x_contrib) xs = x_contrib + foldl outerBody 0 xs
    -- outerBody = fun acc idx => acc + g(idx), so this is foldl_add_acc-style
    have hshift : xs.foldl outerBody (0 + x_contrib) = x_contrib + xs.foldl outerBody 0 := by
      rw [Nat.zero_add]; simp only [outerBody]
      rw [foldl_add_acc xs _ x_contrib, foldl_add_acc xs _ 0, Nat.zero_add]
    -- Now: LHS = init.getD i 0 + x_contrib + foldl(0, xs)
    --      RHS = init.getD i 0 + foldl(0 + x_contrib, xs)
    rw [hshift]; omega

/-! ##### `fpSparseConvMod` computes `fpCyclicConv` -/

/-- `fpSparseConvMod` always produces entries with indices < `q`. -/
theorem fpSparseConvMod_indices_lt (q K : ℕ) [NeZero q] (s₁ s₂ : SparseArray) :
    ∀ k, k < (fpSparseConvMod q K s₁ s₂).size →
      ((fpSparseConvMod q K s₁ s₂).getD k (0, 0)).1 < q := by
  intro k hk
  -- fpSparseConvMod = toSparse (inner) where inner.size = q
  show ((toSparse ((sparseConvMod q s₁ s₂).map (· / 2 ^ K))).getD k (0, 0)).1 < q
  have hsize : ((sparseConvMod q s₁ s₂).map (· / 2 ^ K)).size = q := by
    simp [Array.size_map, sparseConvMod_size]
  have h := toSparse_indices_lt ((sparseConvMod q s₁ s₂).map (· / 2 ^ K)) k hk
  rwa [hsize] at h

/-- `fpSparseConvMod` computes `fpCyclicConv` (convolve then floor-divide) under
    the `sparseEval` interpretation. -/
theorem sparseEval_fpSparseConvMod (q K : ℕ) [NeZero q] (s₁ s₂ : SparseArray)
    (hs₁ : ∀ k, k < s₁.size → (s₁.getD k (0, 0)).1 < q)
    (hs₂ : ∀ k, k < s₂.size → (s₂.getD k (0, 0)).1 < q) :
    sparseEval q (fpSparseConvMod q K s₁ s₂) =
      fpCyclicConv q K (sparseEval q s₁) (sparseEval q s₂) := by
  set dense := sparseConvMod q s₁ s₂
  have hsize_map : (dense.map (· / 2 ^ K)).size = q := by
    simp only [Array.size_map]; exact sparseConvMod_size q s₁ s₂
  have hsize : dense.size = q := by rw [← Array.size_map (f := (· / 2 ^ K))]; exact hsize_map
  ext ⟨j, hj⟩
  simp only [fpSparseConvMod, fpCyclicConv]
  -- LHS: sparseEval q (toSparse (dense.map (· / 2^K))) ⟨j, hj⟩
  rw [show sparseEval q (toSparse (dense.map (· / 2 ^ K))) ⟨j, hj⟩ =
    arrayEval q (dense.map (· / 2 ^ K)) ⟨j, hj⟩ from
    congrFun (sparseEval_toSparse (dense.map (· / 2 ^ K)) q hsize_map) ⟨j, hj⟩]
  -- arrayEval of .map = getD of mapped array = original getD / 2^K
  simp only [arrayEval]
  rw [show (dense.map (· / 2 ^ K)).getD j 0 = dense.getD j 0 / 2 ^ K from by
    simp [Array.getD, Array.size_map, show j < dense.size from hsize ▸ hj,
      Array.getInternal, Array.toList_map, List.get_eq_getElem, List.getElem_map]]
  -- RHS: cyclicConv / 2^K
  -- Need: dense.getD j 0 = cyclicConv q (sparseEval q s₁) (sparseEval q s₂) ⟨j, hj⟩
  -- This is arrayEval_sparseConvMod
  congr 1
  exact congrFun (arrayEval_sparseConvMod q s₁ s₂ hs₁ hs₂) ⟨j, hj⟩

/-! ##### `nfoldFpSparseConvMod` computes `nfoldFpCyclicConv` -/

/-- `nfoldFpSparseConvMod` always produces entries with indices < `q`. -/
theorem nfoldFpSparseConvMod_indices_lt (q K : ℕ) [NeZero q]
    (m : ℕ) (s : SparseArray) (hs : ∀ k, k < s.size → (s.getD k (0, 0)).1 < q) :
    ∀ k, k < (nfoldFpSparseConvMod q K m s).size →
      ((nfoldFpSparseConvMod q K m s).getD k (0, 0)).1 < q := by
  match m with
  | 0 =>
    simp only [nfoldFpSparseConvMod, ↓reduceIte]
    intro k hk; simp only [Array.size, List.length] at hk
    have : k = 0 := by omega
    subst this
    simp only [Array.getD, Array.getInternal, List.get_eq_getElem,
      List.getElem_cons_zero]
    exact NeZero.pos q
  | 1 =>
    simp only [nfoldFpSparseConvMod, ↓reduceIte]
    exact hs
  | m + 2 =>
    rw [nfoldFpSparseConvMod]
    simp only [show m + 2 ≠ 0 from by omega, show m + 2 ≠ 1 from by omega, ↓reduceIte]
    by_cases heven : (m + 2) % 2 = 0
    · simp only [heven, ↓reduceIte]
      exact fpSparseConvMod_indices_lt _ _ _ _
    · simp only [heven, ↓reduceIte]
      exact fpSparseConvMod_indices_lt _ _ _ _

/-- The n-fold sparse fp convolution computes the n-fold mathematical fp convolution,
    under `sparseEval`. Proof by well-founded induction on `m`, matching the
    binary method structure in both definitions. -/
theorem sparseEval_nfoldFpSparseConvMod (q K : ℕ) [NeZero q]
    (m : ℕ) (s : SparseArray)
    (hs : ∀ k, k < s.size → (s.getD k (0, 0)).1 < q) :
    sparseEval q (nfoldFpSparseConvMod q K m s) =
      nfoldFpCyclicConv q K m (sparseEval q s) := by
  match m with
  | 0 =>
    -- Both are point mass at 0, scaled by 2^K
    simp only [nfoldFpSparseConvMod, nfoldFpCyclicConv, ↓reduceIte]
    -- Goal: sparseEval q #[(0, 2^K)] = fun i => if i.val = 0 then 2^K else 0
    ext ⟨j, hj⟩
    simp only [sparseEval, arrayEval, toDense]
    -- Convert for-loop to foldl, first normalizing the conditional body
    simp only [bind_pure_comp, map_pure,
      Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size]
    -- Normalize: if c then pure (yield x) else pure (yield y) → pure (yield (if c then x else y))
    simp_rw [show ∀ (c : Prop) [Decidable c] (x y : Array ℕ),
      (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep (Array ℕ))) =
      pure (ForInStep.yield (if c then x else y)) from by intros; split <;> rfl]
    simp only [List.forIn_pure_yield_eq_foldl]
    -- Evaluate foldl: size=1, range=[0], foldl over [0] applies body once
    simp only [Array.size, List.length, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
      List.range', List.foldl, show (0 : ℕ) < 1 from by omega, dite_true, Nat.zero_add,
      Array.set!_eq_setIfInBounds]
    -- Replace opaque getInternal calls with concrete values
    have hget1 : ∀ (h : 0 < #[(0, 2 ^ K)].size),
        #[(0, 2 ^ K)].getInternal 0 h = (0, 2 ^ K) := fun _ => rfl
    have hget2 : ∀ (h : 0 < (Array.replicate q 0).size),
        (Array.replicate q 0).getInternal 0 h = 0 := fun _ => by
      simp [Array.getInternal, Array.toList_replicate, List.getElem_replicate]
    simp only [hget1, show (0 : ℕ) < q from NeZero.pos q, ite_true]
    -- Collapse Id monad and simplify getD of replicate
    show ((Array.replicate q 0).setIfInBounds 0
      ((Array.replicate q 0).getD 0 0 + 2 ^ K)).getD j 0 =
      if j = 0 then 2 ^ K else 0
    -- Unfold getD, getInternal → List.get, setIfInBounds → List.set
    simp only [Array.getD, Array.size_setIfInBounds, Array.size_replicate,
      show j < q from hj, show (0 : ℕ) < q from NeZero.pos q, ↓reduceDIte,
      Array.getInternal, Array.toList_setIfInBounds, Array.toList_replicate,
      List.getElem_set, List.getElem_replicate,
      List.get_eq_getElem]
    -- Goal: (if 0 = j then 0 + 2^K else 0) = (if j = 0 then 2^K else 0)
    split <;> simp_all
  | 1 =>
    -- Both are the identity; nfoldFpSparseConvMod 1 s = s, nfoldFpCyclicConv 1 f = f
    simp only [nfoldFpSparseConvMod, nfoldFpCyclicConv, ↓reduceIte]
    simp
  | m + 2 =>
    have ih := sparseEval_nfoldFpSparseConvMod q K ((m + 2) / 2) s hs
    -- Indices of nfoldFp result are < q (since nfoldFp uses fpSparseConvMod which uses toSparse)
    have h_nfold_idx : ∀ k, k < (nfoldFpSparseConvMod q K ((m + 2) / 2) s).size →
        ((nfoldFpSparseConvMod q K ((m + 2) / 2) s).getD k (0, 0)).1 < q :=
      nfoldFpSparseConvMod_indices_lt q K ((m + 2) / 2) s hs
    rw [nfoldFpSparseConvMod]
    have hne0 : m + 2 ≠ 0 := by omega
    have hne1 : m + 2 ≠ 1 := by omega
    simp only [hne0, ↓reduceIte, hne1]
    rw [nfoldFpCyclicConv]
    by_cases heven : (m + 2) % 2 = 0
    · simp only [heven, ↓reduceIte]
      rw [sparseEval_fpSparseConvMod _ _ _ _ h_nfold_idx h_nfold_idx, ih]
    · simp only [heven, ↓reduceIte]
      rw [sparseEval_fpSparseConvMod _ _ _ _
        (fpSparseConvMod_indices_lt _ _ _ _) hs,
        sparseEval_fpSparseConvMod _ _ _ _ h_nfold_idx h_nfold_idx, ih]

/-! ##### `sparseTailWeight` computes `funTailWeight` -/

/-- Setting `arr[i] := arr[i] + delta` changes the conditional `Finset.sum` by
    `delta` at position `i` (if the threshold condition is met). -/
private lemma finset_sum_set_add (q B : ℕ) [NeZero q] (arr : Array ℕ) (i : ℕ) (delta : ℕ)
    (hi : i < q) (harr : arr.size = q) :
    Finset.univ.sum (fun (j : Fin q) =>
      if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then
        (arr.set! i (arr.getD i 0 + delta)).getD j.val 0 else 0) =
    Finset.univ.sum (fun (j : Fin q) =>
      if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then arr.getD j.val 0 else 0) +
    (if min i (q - i) ≥ q / 2 ^ (B + 1) then delta else 0) := by
  set f_new := fun (j : Fin q) =>
    if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then
      (arr.set! i (arr.getD i 0 + delta)).getD j.val 0 else 0
  set f_old := fun (j : Fin q) =>
    if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then arr.getD j.val 0 else 0
  have h_ne : ∀ j : Fin q, j.val ≠ i → f_new j = f_old j := by
    intro j hne; simp only [f_new, f_old]
    congr 1; exact array_getD_set!_ne arr i j.val _ (Ne.symm hne)
  have h_eq : f_new ⟨i, hi⟩ = f_old ⟨i, hi⟩ +
      (if min i (q - i) ≥ q / 2 ^ (B + 1) then delta else 0) := by
    simp only [f_new, f_old, array_getD_set!_eq arr i _ (by omega)]
    split <;> omega
  have hmem : ⟨i, hi⟩ ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ f_new hmem, ← Finset.add_sum_erase _ f_old hmem]
  have h_erase : Finset.sum (Finset.univ.erase ⟨i, hi⟩) f_new =
      Finset.sum (Finset.univ.erase ⟨i, hi⟩) f_old := by
    apply Finset.sum_congr rfl; intro j hj
    exact h_ne j (fun heq => absurd (Fin.ext heq : j = ⟨i, hi⟩) (Finset.ne_of_mem_erase hj))
  rw [h_erase, h_eq]; ring

/-- Accumulator shift for the conditional tail-weight foldl. -/
private lemma foldl_cond_tail_shift (s : Array (ℕ × ℕ)) (q B : ℕ) (l : List ℕ) (a delta : ℕ) :
    l.foldl (fun acc idx =>
      if min (s.getD idx (0, 0)).1 (q - (s.getD idx (0, 0)).1) ≥ q / 2 ^ (B + 1) then
        acc + (s.getD idx (0, 0)).2 else acc) (a + delta) =
    l.foldl (fun acc idx =>
      if min (s.getD idx (0, 0)).1 (q - (s.getD idx (0, 0)).1) ≥ q / 2 ^ (B + 1) then
        acc + (s.getD idx (0, 0)).2 else acc) a + delta := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    split
    · rw [show a + delta + (s.getD x (0, 0)).2 = (a + (s.getD x (0, 0)).2) + delta from by omega]
      exact ih (a + (s.getD x (0, 0)).2)
    · exact ih a

/-- Combined invariant: the `toDense` foldl and the sparse conditional foldl
    produce the same result when starting from the same base. -/
private lemma foldl_toDense_tailWeight (q B : ℕ) [NeZero q] (s : Array (ℕ × ℕ))
    (hs : ∀ k, k < s.size → (s.getD k (0, 0)).1 < q) (l : List ℕ)
    (hl : ∀ idx ∈ l, idx < s.size) :
    ∀ (arr : Array ℕ), arr.size = q →
    Finset.univ.sum (fun (j : Fin q) =>
      if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then
        (l.foldl (fun a idx =>
          if (s.getD idx (0, 0)).1 < q then
            a.set! (s.getD idx (0, 0)).1 (a.getD (s.getD idx (0, 0)).1 0 + (s.getD idx (0, 0)).2)
          else a) arr).getD j.val 0
      else 0) =
    Finset.univ.sum (fun (j : Fin q) =>
      if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then arr.getD j.val 0 else 0) +
    l.foldl (fun a idx =>
      if min (s.getD idx (0, 0)).1 (q - (s.getD idx (0, 0)).1) ≥ q / 2 ^ (B + 1) then
        a + (s.getD idx (0, 0)).2 else a) 0 := by
  induction l with
  | nil => intro arr harr; simp
  | cons x xs ih =>
    intro arr harr
    simp only [List.foldl]
    have hx : x < s.size := hl x (List.mem_cons.mpr (Or.inl rfl))
    have hxs : ∀ idx ∈ xs, idx < s.size :=
      fun idx h => hl idx (List.mem_cons.mpr (Or.inr h))
    set p := s.getD x (0, 0)
    have hp_lt : p.1 < q := hs x hx
    simp only [show p.1 < q from hp_lt, ↓reduceIte]
    -- Apply IH to the tail xs with updated array
    rw [ih hxs (arr.set! p.1 (arr.getD p.1 0 + p.2)) (by rw [array_size_set!, harr])]
    rw [finset_sum_set_add q B arr p.1 p.2 hp_lt harr]
    -- Now: algebra with the conditional addition
    by_cases hcond : min p.1 (q - p.1) ≥ q / 2 ^ (B + 1) <;>
      simp only [hcond, ↓reduceIte]
    · rw [foldl_cond_tail_shift s q B xs 0 p.2]; omega
    · omega

/-- `sparseTailWeight` computes the same value as `funTailWeight` applied to `sparseEval`. -/
theorem sparseTailWeight_eq_funTailWeight (q B : ℕ) [NeZero q] (s : SparseArray)
    (hs : ∀ k, k < s.size → (s.getD k (0, 0)).1 < q) :
    sparseTailWeight q B s = funTailWeight q B (sparseEval q s) := by
  -- LHS: Convert sparseTailWeight for-loop to foldl
  simp only [sparseTailWeight, bind_pure_comp, map_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  simp_rw [show ∀ (c : Prop) [Decidable c] (x y : ℕ),
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep ℕ)) =
    pure (ForInStep.yield (if c then x else y)) from by intros; split <;> rfl]
  simp only [List.forIn_pure_yield_eq_foldl,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  -- LHS is now a foldl over List.range' 0 s.size
  -- Convert to foldl over List.range s.size, then to foldl over s.toList
  show (List.range' 0 s.size).foldl _ 0 = _
  rw [← List.range_eq_range']
  -- Rewrite getInternal back to getD in the foldl body
  simp_rw [show ∀ idx, (if h : idx < Array.size s then Array.getInternal s idx h else (0, 0)) =
    s.getD idx (0, 0) from fun idx => by
    simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
  -- Convert index-based foldl to element-based foldl over s.toList
  rw [show (fun b a => if min (Array.getD s a (0, 0)).1 (q - (Array.getD s a (0, 0)).1) ≥
      q / 2 ^ (B + 1) then b + (Array.getD s a (0, 0)).2 else b) =
    (fun acc idx => (fun a (p : ℕ × ℕ) => if min p.1 (q - p.1) ≥ q / 2 ^ (B + 1) then
      a + p.2 else a) acc (s.getD idx (0, 0))) from rfl]
  -- Rewrite the rw [show ...] result back to use getD form, then use foldl_map
  -- to convert index-based to element-based foldl.
  -- The LHS body: fun acc idx => (fun a p => ...) acc (s.getD idx (0,0))
  -- Need to convert to: foldl (fun a p => ...) 0 s.toList
  -- Using: foldl g init (map f l) = foldl (fun x y => g x (f y)) init l
  -- So: foldl (fun x y => g x (s.getD y (0,0))) 0 (range s.size)
  --   = foldl g 0 (map (s.getD · (0,0)) (range s.size))
  --   = foldl g 0 s.toList  (by range_map_getD_eq_toList)
  -- Convert LHS (index-based foldl over range) to element-based foldl over s.toList
  -- Using: the two foldls iterate over the same elements via range_map_getD_eq_toList
  have h_lhs_eq : ∀ init,
      (List.range s.size).foldl (fun acc idx =>
        if min (s.getD idx (0, 0)).1 (q - (s.getD idx (0, 0)).1) ≥ q / 2 ^ (B + 1)
        then acc + (s.getD idx (0, 0)).2 else acc) init =
      s.toList.foldl (fun a (p : ℕ × ℕ) =>
        if min p.1 (q - p.1) ≥ q / 2 ^ (B + 1) then a + p.2 else a) init := by
    rw [← range_map_getD_eq_toList s]
    intro init
    rw [List.foldl_map]
  rw [h_lhs_eq]
  -- LHS: s.toList.foldl (fun acc p => if cond(p.1) then acc + p.2 else acc) 0
  -- RHS: funTailWeight q B (sparseEval q s)
  --     = Σ_{j:Fin q} if cond(j) then (toDense q s).getD j 0 else 0
  simp only [funTailWeight, sparseEval, arrayEval]
  -- RHS: Convert toDense for-loop to foldl
  simp only [toDense, bind_pure_comp, map_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  simp_rw [show ∀ (c : Prop) [Decidable c] (x y : Array ℕ),
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep (Array ℕ))) =
    pure (ForInStep.yield (if c then x else y)) from by intros; split <;> rfl]
  simp only [List.forIn_pure_yield_eq_foldl]
  -- RHS: Rewrite getInternal → getD throughout
  simp_rw [show ∀ idx, (if h : idx < Array.size s then Array.getInternal s idx h else (0, 0)) =
    s.getD idx (0, 0) from fun idx => by
    simp [Array.getD, Array.getInternal, List.get_eq_getElem, Array.length_toList]]
  rw [← List.range_eq_range' (n := s.size)]
  -- Collapse the Id monad wrapper: (do let r ← pure x; pure r).run = x
  change _ = Finset.univ.sum (fun j : Fin q =>
    if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then
      (List.foldl (fun b a =>
        if (s.getD a (0, 0)).1 < q then
          b.set! (s.getD a (0, 0)).1 (b.getD (s.getD a (0, 0)).1 0 + (s.getD a (0, 0)).2)
        else b)
        (Array.replicate q 0) (List.range s.size)).getD j.val 0
    else 0)
  -- Apply foldl_toDense_tailWeight
  rw [foldl_toDense_tailWeight q B s hs (List.range s.size)
    (fun idx h => by rwa [List.mem_range] at h)
    (Array.replicate q 0) (by simp [Array.size_replicate])]
  -- Finset.sum over replicate = 0 (all values are 0, so conditional is 0)
  have h_init_zero : Finset.univ.sum (fun (j : Fin q) =>
      if min j.val (q - j.val) ≥ q / 2 ^ (B + 1) then
        (Array.replicate q 0).getD j.val 0 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    have : (Array.replicate q (0 : ℕ)).getD j.val 0 = 0 := by
      simp [Array.getD, Array.size_replicate, j.isLt,
        Array.getInternal, Array.toList_replicate, List.get_eq_getElem, List.getElem_replicate]
    simp [this]
  rw [h_init_zero, Nat.zero_add, ← h_lhs_eq]

end SparseBridge

/-! #### Mathematical lower bound for `frodoFailureNumeratorMath`

The fp pipeline underestimates the exact convolution: floor division can only
decrease entries, so `funTailWeight` of the fp result is ≤ `funTailWeight` of the
exact result scaled by `2^K`. -/

/-- Monotonicity of `funTailWeight` in the function argument. -/
theorem funTailWeight_mono {q B : ℕ} {f₁ f₂ : Fin q → ℕ}
    (hle : ∀ i, f₁ i ≤ f₂ i) :
    funTailWeight q B f₁ ≤ funTailWeight q B f₂ := by
  apply Finset.sum_le_sum
  intro i _
  split <;> [exact hle i; exact le_refl 0]

/-- Floor division is pointwise ≤ the original. -/
theorem fpCyclicConv_pointwise_le {q K : ℕ} [NeZero q] (f g : Fin q → ℕ) (i : Fin q) :
    fpCyclicConv q K f g i ≤ cyclicConv q f g i := by
  exact Nat.div_le_self _ _

/-- The mathematical fp numerator (with floor division) is ≤ the exact tail weight
    scaled by `(2^K)^(m+1)` (from m fp-squarings and 1 final fp-convolution).
    More precisely: the fp pipeline produces a `Fin q → ℕ` that is pointwise ≤ the
    exact cyclic convolution pipeline scaled by `2^K`. -/
theorem frodoFailureNumeratorMath_le {q K B : ℕ} [NeZero q]
    (prod_f noise_f : Fin q → ℕ) (m : ℕ) :
    frodoFailureNumeratorMath q K B prod_f noise_f m ≤
      funTailWeight q B
        (fun i => cyclicConv q (iterCyclicConv q m prod_f) noise_f i * 2 ^ K) := by
  unfold frodoFailureNumeratorMath
  apply funTailWeight_mono
  intro i
  simp only [fpCyclicConv]
  -- Goal: cyclicConv q (nfoldFpCyclicConv q K m prod_f) noise_f i / 2^K
  --       ≤ cyclicConv q (iterCyclicConv q m prod_f) noise_f i * 2^K
  -- Step 1: nfoldFpCyclicConv ≤ iterCyclicConv * 2^K (pointwise)
  have h_nfold : ∀ j, nfoldFpCyclicConv q K m prod_f j ≤
      iterCyclicConv q m prod_f j * 2 ^ K := nfoldFpCyclicConv_le prod_f m
  -- Step 2: cyclicConv is monotone in first argument
  have h_conv : cyclicConv q (nfoldFpCyclicConv q K m prod_f) noise_f i ≤
      cyclicConv q (fun j => iterCyclicConv q m prod_f j * 2 ^ K) noise_f i :=
    cyclicConv_mono_left h_nfold i
  -- Step 3: factor out 2^K
  calc cyclicConv q (nfoldFpCyclicConv q K m prod_f) noise_f i / 2 ^ K
      ≤ cyclicConv q (nfoldFpCyclicConv q K m prod_f) noise_f i :=
        Nat.div_le_self _ _
    _ ≤ cyclicConv q (fun j => iterCyclicConv q m prod_f j * 2 ^ K) noise_f i :=
        h_conv
    _ = 2 ^ K * cyclicConv q (iterCyclicConv q m prod_f) noise_f i := by
        rw [show (fun j => iterCyclicConv q m prod_f j * 2 ^ K) =
            fun j => 2 ^ K * iterCyclicConv q m prod_f j from
          funext fun j => mul_comm _ _]
        exact cyclicConv_const_mul_left _ _ _ _
    _ = cyclicConv q (iterCyclicConv q m prod_f) noise_f i * 2 ^ K :=
        mul_comm _ _

/-! #### Connection to fixed-point computation

The top-level proofs decompose into:

1. **Sparse–Math bridge** (`frodoFailureNumeratorSparse_eq_mathP`):
   the sparse computation equals the mathematical `Fin q → ℕ` version.
2. **Scaling lemma** (`arrayEval_prod_eq`, `arrayEval_noise_eq`):
   the scaled FrodoKEM arrays equal `χ_prod_weight_modq * 2^(K-32)` etc.
3. **ℝ-valued fp bound** (`nfoldFpCyclicConv_le_real`):
   the fixed-point pipeline entries satisfy a tight ℝ-valued bound.
4. **Rounding-error bound** for the upper-bound direction.

The key mathematical insight is that for `f = c · g` with total mass `Σ f = 2^K`:
```
  nfoldFpCyclicConv(m, f)(i) * (2^K)^(m-1) ≤ c^m * iterCyclicConv(m, g)(i)
```
which, after substituting the FrodoKEM scaling factors, gives exactly the right
relationship to `exactFailureTailWeight * 2^K / errorTotalWeight`.
-/

/-! ##### Bridge: sparse computation = mathematical version -/

/-- The sparse fixed-point pipeline is identical to the mathematical `Fin q → ℕ`
    version. Both apply the same binary-method fp convolution to the same arrays,
    just using different (but equivalent) data representations. -/
theorem frodoFailureNumeratorSparse_eq_mathP (K : ℕ) (hK : K ≥ 32) :
    frodoFailureNumeratorSparse p K hK = frodoFailureNumeratorMathP p K hK := by
  -- Unfold both sides to expose the pipeline structure
  simp only [frodoFailureNumeratorSparse, frodoFailureNumeratorMathP,
    frodoFailureNumeratorMath]
  -- Chain the bridge lemmas:
  -- 1. toSparse preserves arrayEval (via sparseEval_toSparse)
  -- 2. nfoldFpSparseConvMod = nfoldFpCyclicConv (via sparseEval_nfoldFpSparseConvMod)
  -- 3. fpSparseConvMod = fpCyclicConv (via sparseEval_fpSparseConvMod)
  -- 4. sparseTailWeight = funTailWeight (via sparseTailWeight_eq_funTailWeight)
  set prod_arr := χ_prod_modq_scaled p K hK
  set noise_arr := χ_modq_scaled p K (by omega)
  set prod_sparse := toSparse prod_arr
  set noise_sparse := toSparse noise_arr
  -- Step 1: sparseEval of toSparse = arrayEval
  have hprod : sparseEval (q p) prod_sparse = arrayEval (q p) prod_arr :=
    sparseEval_toSparse prod_arr (q p) (symmetricModArray_size (q p) _)
  have hnoise : sparseEval (q p) noise_sparse = arrayEval (q p) noise_arr :=
    sparseEval_toSparse noise_arr (q p) (symmetricModArray_size (q p) _)
  -- Index bounds: toSparse always produces indices < array size
  have hprod_idx : ∀ k, k < prod_sparse.size → (prod_sparse.getD k (0, 0)).1 < q p := by
    intro k hk; exact (symmetricModArray_size (q p) _) ▸ toSparse_indices_lt prod_arr k hk
  have hnoise_idx : ∀ k, k < noise_sparse.size → (noise_sparse.getD k (0, 0)).1 < q p := by
    intro k hk; exact (symmetricModArray_size (q p) _) ▸ toSparse_indices_lt noise_arr k hk
  -- Step 2: nfold sparse = nfold math
  have hnfold : sparseEval (q p) (nfoldFpSparseConvMod (q p) K (2 * n p) prod_sparse) =
      nfoldFpCyclicConv (q p) K (2 * n p) (arrayEval (q p) prod_arr) := by
    rw [sparseEval_nfoldFpSparseConvMod _ _ _ _ hprod_idx, hprod]
  -- Step 3: final fp conv sparse = final fp conv math
  set v_sparse := nfoldFpSparseConvMod (q p) K (2 * n p) prod_sparse
  set w_sparse := fpSparseConvMod (q p) K v_sparse noise_sparse
  have hv_idx : ∀ k, k < v_sparse.size → (v_sparse.getD k (0, 0)).1 < q p :=
    nfoldFpSparseConvMod_indices_lt (q p) K (2 * n p) prod_sparse hprod_idx
  have hfp : sparseEval (q p) w_sparse =
      fpCyclicConv (q p) K
        (nfoldFpCyclicConv (q p) K (2 * n p) (arrayEval (q p) prod_arr))
        (arrayEval (q p) noise_arr) := by
    rw [sparseEval_fpSparseConvMod _ _ _ _ hv_idx hnoise_idx, hnfold, hnoise]
  -- Step 4: tail weight
  rw [sparseTailWeight_eq_funTailWeight (q p) (B p) w_sparse (by
    -- w_sparse = fpSparseConvMod = toSparse (sparseConvMod.map)
    -- toSparse produces entries with .1 < input array size
    -- input array size = q p (from sparseConvMod starting with replicate q p 0)
    intro k hk
    -- w_sparse = toSparse (inner_arr) where inner_arr.size = q p
    -- So toSparse_indices_lt gives .1 < inner_arr.size = q p
    show (w_sparse.getD k (0, 0)).1 < q p
    -- Unfold: w_sparse = fpSparseConvMod ... = toSparse (dense.map (·/2^K))
    -- where dense = sparseConvMod (q p) v_sparse noise_sparse
    -- dense.size = q p (starts with replicate q p, set! preserves size)
    -- dense.map.size = q p
    -- toSparse of array of size q p → entries with .1 < q p
    have : w_sparse = toSparse ((sparseConvMod (q p) v_sparse noise_sparse).map (· / 2 ^ K)) := rfl
    rw [this] at hk ⊢
    have hinner_size : ((sparseConvMod (q p) v_sparse noise_sparse).map (· / 2 ^ K)).size = q p := by
      simp only [Array.size_map]
      show (sparseConvMod (q p) v_sparse noise_sparse).size = q p
      exact sparseConvMod_size (q p) v_sparse noise_sparse
    have h_lt := toSparse_indices_lt _ k hk
    rwa [hinner_size] at h_lt
    ), hfp]

/-! ##### Scaling: FrodoKEM arrays as scaled mod-q weight functions -/

/-- Helper: `getD` of a half-weights array `[f(0)*c, f(1)*c, ..., f(S)*c]`. -/
private theorem halfWeights_getD (f : ℤ → ℕ) (S c j : ℕ) :
    ((List.range (S + 1)).map (fun (i : ℕ) => f (↑i : ℤ) * c)).toArray.getD j 0 =
      if j ≤ S then f (↑j : ℤ) * c else 0 := by
  simp only [Array.getD, List.toArray, Array.size]
  split
  · rename_i hlt
    simp only [List.length_map, List.length_range] at hlt
    simp [List.getElem_map, List.getElem_range]
    have : j ≤ S := by omega
    simp [this]
  · rename_i hge
    simp only [List.length_map, List.length_range, not_lt] at hge
    have : ¬(j ≤ S) := by omega
    simp [this]

/-- Helper: `(Array.ofFn F).getD i d = F ⟨i, hi⟩` when `i < sz`. -/
private theorem Array_getD_ofFn_eq {sz : ℕ} (F : Fin sz → ℕ) (i : ℕ) (d : ℕ) (hi : i < sz) :
    (Array.ofFn F).getD i d = F ⟨i, hi⟩ := by
  simp [Array.getD, Array.size_ofFn, hi, Array.getElem_ofFn]

/-- Decompose `modqReduce` for small support: when `2S < q` and `f` is symmetric,
    the mod-q reduction has at most two contributing terms. -/
private theorem modqReduce_small_support
    (q : ℕ) [NeZero q] (f : ℤ → ℕ) (S : ℕ)
    (hS : 2 * S < q) (hf_symm : ∀ k : ℤ, f (-k) = f k) (i : Fin q) :
    modqReduce q f S i =
      (if (i : ℕ) ≤ S then f (↑(i : ℕ) : ℤ) else 0) +
      (if 0 < (i : ℕ) ∧ q - (i : ℕ) ≤ S then f (↑(q - (i : ℕ)) : ℤ) else 0) := by
  simp only [modqReduce]
  have hq := NeZero.pos q
  rw [show Finset.Icc (-(S : ℤ)) (S : ℤ) =
    (Finset.Icc (0 : ℤ) S) ∪ (Finset.Icc (-(S : ℤ)) (-1)) from by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
  rw [Finset.sum_union (by
    simp only [Finset.disjoint_left, Finset.mem_Icc]; intro k ⟨h1, _⟩ ⟨_, h4⟩; omega)]
  congr 1
  -- Positive part: for k ∈ [0,S], k%q = k, so only k = i contributes
  · have : ∀ k ∈ Finset.Icc (0 : ℤ) S,
        (if (k % ↑q).toNat = ↑i then f k else 0) =
        (if k = ↑(i : ℕ) then f k else 0) := by
      intro k hk; simp only [Finset.mem_Icc] at hk
      congr 1; ext; constructor
      · intro h
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
        have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ k)
        omega
      · intro h; rw [h, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp only [show (0 : ℤ) ≤ ↑↑i from Int.natCast_nonneg _, true_and, Finset.mem_Icc]; norm_cast
  -- Negative part: for k ∈ [-S,-1], (k%q).toNat = q+k, so only k = i-q contributes
  · have : ∀ k ∈ Finset.Icc (-(S:ℤ)) (-1),
        (if (k % ↑q).toNat = ↑i then f k else 0) =
        (if k = ↑(i : ℕ) - ↑q then f k else 0) := by
      intro k hk; simp only [Finset.mem_Icc] at hk
      congr 1; ext; constructor
      · intro h
        have hnn : 0 ≤ k + ↑q := by omega
        have hlt : k + ↑q < ↑q := by omega
        have hmod : k % ↑q = k + ↑q := by
          conv_lhs => rw [show k = k + ↑q - ↑q from by ring]
          rw [Int.sub_emod_right, Int.emod_eq_of_lt hnn hlt]
        rw [hmod] at h
        have := Int.toNat_of_nonneg hnn
        omega
      · intro h; rw [h]
        show ((↑(i : ℕ) - ↑q) % (↑q : ℤ)).toNat = (i : ℕ)
        have hnn : 0 ≤ (↑(i : ℕ) : ℤ) - ↑q + ↑q := by omega
        have hlt : (↑(i : ℕ) : ℤ) - ↑q + ↑q < ↑q := by omega
        rw [show (↑(i : ℕ) : ℤ) - ↑q = (↑(i : ℕ) - ↑q + ↑q) - ↑q from by ring]
        rw [Int.sub_emod_right, Int.emod_eq_of_lt hnn hlt]
        omega
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]
    split
    · rename_i h
      rw [if_pos (by omega)]
      rw [show (↑↑i - ↑q : ℤ) = -(↑(q - (↑i : ℕ)) : ℤ) from by omega]
      exact hf_symm _
    · rename_i h; push Not at h
      rw [if_neg (by push Not; omega)]

/-- `arrayEval` of the scaled product distribution equals `χ_prod_weight_modq * 2^(K-32)`. -/
theorem arrayEval_prod_eq (K : ℕ) (hK : K ≥ 32) (i : Fin (q p)) :
    arrayEval (q p) (χ_prod_modq_scaled p K hK) i =
      χ_prod_weight_modq p i * 2 ^ (K - 32) := by
  unfold χ_prod_modq_scaled χ_prod_weight_modq arrayEval symmetricModArray
  simp only [Array_getD_ofFn_eq (hi := i.isLt)]
  simp only [bind_pure_comp, Functor.map, List.map_map, Function.comp_def, halfWeights_getD]
  rw [modqReduce_small_support (q p) (χ_prod_weight p) ((d p) ^ 2)
    (by cases p <;> decide) (χ_prod_weight_symm p) i, Nat.add_mul]
  congr 1
  · split <;> simp
  · split
    · rename_i h; simp [h]
    · rename_i h; push Not at h; simp [show ¬(0 < (i : ℕ)) from by omega]

/-- `arrayEval` of the scaled noise distribution equals `χ_weight_modq * 2^(K-16)`. -/
theorem arrayEval_noise_eq (K : ℕ) (hK : K ≥ 16) (i : Fin (q p)) :
    arrayEval (q p) (χ_modq_scaled p K hK) i =
      χ_weight_modq p i * 2 ^ (K - 16) := by
  unfold χ_modq_scaled χ_weight_modq arrayEval symmetricModArray
  simp only [Array_getD_ofFn_eq (hi := i.isLt)]
  simp only [bind_pure_comp, Functor.map, List.map_map, Function.comp_def, halfWeights_getD]
  rw [modqReduce_small_support (q p) (χ_weight p) (d p)
    (by cases p <;> decide) (χ_weight_symm p) i, Nat.add_mul]
  congr 1
  · split <;> simp
  · split
    · rename_i h; simp [h]
    · rename_i h; push Not at h; simp [show ¬(0 < (i : ℕ)) from by omega]

/-! ##### ℝ-valued fp bound

The key analytical lemma: the ℕ-valued binary-method fp pipeline on `c · f`
satisfies a tight ℝ-valued bound in terms of the exact (no-truncation) convolution.

The invariant is:
```
  nfoldFpCyclicConv(m, c·f)(i) * (2^K)^(m-1) ≤ c^m * iterCyclicConv(m, f)(i)
```
where `c·f` means `fun j => c * f j`. The proof is by strong induction on the
binary method structure, using:
- `⌊a/b⌋ ≤ a/b` (floor ≤ real, cast to ℝ) at each division step
- Convolution monotonicity (ℝ version) for composing bounds
- `cyclicConv(iterConv(h), iterConv(h)) = iterConv(2h)` (associativity)
-/

/-- If `u(j) * T ≤ U(j)` pointwise, then `cyclicConv(u,v)(i) * T ≤ cyclicConv(U,v)(i)`. -/
private theorem cyclicConv_left_bound {q : ℕ} [NeZero q] {u v U : Fin q → ℕ} {T : ℕ}
    (hle : ∀ j, u j * T ≤ U j) (i : Fin q) :
    cyclicConv q u v i * T ≤ cyclicConv q U v i := by
  simp only [cyclicConv]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc u j * v ⟨(q + i.val - j.val) % q, _⟩ * T
      = (u j * T) * v ⟨(q + i.val - j.val) % q, _⟩ := by ring
    _ ≤ U j * v ⟨(q + i.val - j.val) % q, _⟩ :=
        Nat.mul_le_mul_right _ (hle j)

/-- If `u(j) * T ≤ U(j)` pointwise, then `cyclicConv(u,u)(i) * T^2 ≤ cyclicConv(U,U)(i)`. -/
private theorem cyclicConv_sq_bound {q : ℕ} [NeZero q] {u U : Fin q → ℕ} {T : ℕ}
    (hle : ∀ j, u j * T ≤ U j) (i : Fin q) :
    cyclicConv q u u i * T ^ 2 ≤ cyclicConv q U U i := by
  simp only [cyclicConv]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  -- u(j) * u(j') * T^2 = (u(j)*T) * (u(j')*T)  ≤  U(j) * U(j')
  calc u j * u ⟨(q + i.val - j.val) % q, _⟩ * T ^ 2
      = (u j * T) * (u ⟨(q + i.val - j.val) % q, _⟩ * T) := by ring
    _ ≤ U j * U ⟨(q + i.val - j.val) % q, _⟩ :=
        Nat.mul_le_mul (hle j) (hle _)

/-- If `u(j) * T ≤ U(j)` and `v(j) * T ≤ V(j)` pointwise, then
    `cyclicConv(u,v)(i) * T^2 ≤ cyclicConv(U,V)(i)`. -/
private theorem cyclicConv_prod_bound {q : ℕ} [NeZero q] {u v U V : Fin q → ℕ} {T : ℕ}
    (hle_u : ∀ j, u j * T ≤ U j) (hle_v : ∀ j, v j * T ≤ V j) (i : Fin q) :
    cyclicConv q u v i * T ^ 2 ≤ cyclicConv q U V i := by
  simp only [cyclicConv]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc u j * v ⟨(q + i.val - j.val) % q, _⟩ * T ^ 2
      = (u j * T) * (v ⟨(q + i.val - j.val) % q, _⟩ * T) := by ring
    _ ≤ U j * V ⟨(q + i.val - j.val) % q, _⟩ :=
        Nat.mul_le_mul (hle_u j) (hle_v _)

/-- The ℕ-valued bound for the binary-method fp pipeline.
    For `m ≥ 1`, `c : ℕ`, and `f : Fin q → ℕ`:
    `nfoldFpCyclicConv(m, c·f)(i) * (2^K)^(m-1) ≤ c^m * iterCyclicConv(m, f)(i)`.

    This tight bound tracks the exact scaling through the binary method:
    each squaring step doubles the exponent on `c` while adding one `2^K` division,
    and both sides scale consistently. -/
theorem nfoldFpCyclicConv_le_real {q K : ℕ} [NeZero q] (c : ℕ) (f : Fin q → ℕ)
    (m : ℕ) (hm : m ≥ 1) (i : Fin q) :
    nfoldFpCyclicConv q K m (fun j => c * f j) i * (2 ^ K) ^ (m - 1) ≤
      c ^ m * iterCyclicConv q m f i := by
  set g := fun j => c * f j
  match m, hm with
  | 1, _ =>
    -- m=1: nfoldFp(1, g) = g, iterConv(1, f) = cyclicConv(delta, f) = f
    simp only [nfoldFpCyclicConv, Nat.sub_self, pow_zero, mul_one, pow_one]
    -- g(i) = c * f(i), and iterCyclicConv 1 f i = cyclicConv (delta) f i = f(i)
    show c * f i ≤ c * iterCyclicConv q 1 f i
    rw [show iterCyclicConv q 1 f i = cyclicConv q (fun j => if j.val = 0 then 1 else 0) f i
      from rfl]
    rw [cyclicConv_left_delta]
  | (m + 2), _ =>
    -- Binary method case
    set h := (m + 2) / 2 with h_def
    have hh : h ≥ 1 := by omega
    have ih : ∀ j, nfoldFpCyclicConv q K h g j * (2 ^ K) ^ (h - 1) ≤
        c ^ h * iterCyclicConv q h f j :=
      fun j => nfoldFpCyclicConv_le_real c f h hh j
    -- Unfold one step
    simp only [nfoldFpCyclicConv]
    by_cases heven : (m + 2) % 2 = 0
    · -- Even case: m + 2 = 2h
      simp only [heven, ite_true]
      have hm2 : m + 2 = 2 * h := by omega
      -- Goal: fpCyclicConv(nfoldFp(h,g), nfoldFp(h,g))(i) * (2^K)^(m+1) ≤ c^(m+2) * iterConv(m+2, f)(i)
      -- Step 1: (a / b) * b ≤ a, then multiply by (2^K)^(2h-2)
      -- Step 2: conv * (2^K)^(2h-2) ≤ c^(2h) * iterConv(2h) by cyclicConv_sq_bound
      -- Step 3: iterConv_add: conv(iterConv(h), iterConv(h)) = iterConv(2h)
      show cyclicConv q (nfoldFpCyclicConv q K h g) (nfoldFpCyclicConv q K h g) i / 2 ^ K *
        (2 ^ K) ^ (m + 2 - 1) ≤ c ^ (m + 2) * iterCyclicConv q (m + 2) f i
      calc cyclicConv q (nfoldFpCyclicConv q K h g)
              (nfoldFpCyclicConv q K h g) i / 2 ^ K * (2 ^ K) ^ (m + 2 - 1)
          ≤ cyclicConv q (nfoldFpCyclicConv q K h g)
              (nfoldFpCyclicConv q K h g) i * (2 ^ K) ^ (m + 2 - 2) := by
            -- (a/b) * b^n = (a/b)*b * b^(n-1) ≤ a * b^(n-1)
            have hsub : m + 2 - 1 = (m + 2 - 2) + 1 := by omega
            rw [hsub, pow_succ]
            calc _ = (cyclicConv q (nfoldFpCyclicConv q K h g)
                (nfoldFpCyclicConv q K h g) i / 2 ^ K * 2 ^ K) *
                (2 ^ K) ^ (m + 2 - 2) := by ring
              _ ≤ cyclicConv q (nfoldFpCyclicConv q K h g)
                (nfoldFpCyclicConv q K h g) i * (2 ^ K) ^ (m + 2 - 2) :=
                Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ c ^ (m + 2) * iterCyclicConv q (m + 2) f i := by
            -- m + 2 - 2 = 2*(h-1). Use cyclicConv_sq_bound with T = (2^K)^(h-1)
            have hexp : m + 2 - 2 = (h - 1) * 2 := by omega
            rw [hexp, pow_mul]
            -- Goal: conv(...)(i) * ((2^K)^(h-1))^2 ≤ c^(m+2) * iterConv(m+2, f)(i)
            have h_sq := cyclicConv_sq_bound (T := (2 ^ K) ^ (h - 1))
              (u := nfoldFpCyclicConv q K h g) (U := fun j => c ^ h * iterCyclicConv q h f j)
              ih i
            -- h_sq: conv(nfoldFp, nfoldFp)(i) * ((2^K)^(h-1))^2 ≤ conv(c^h * iterConv(h), c^h * iterConv(h))(i)
            calc _ ≤ cyclicConv q (fun j => c ^ h * iterCyclicConv q h f j)
                    (fun j => c ^ h * iterCyclicConv q h f j) i := h_sq
              _ = c ^ h * (c ^ h * cyclicConv q (iterCyclicConv q h f) (iterCyclicConv q h f) i) := by
                  rw [cyclicConv_const_mul_left, cyclicConv_const_mul_right]
              _ = c ^ (m + 2) * cyclicConv q (iterCyclicConv q h f) (iterCyclicConv q h f) i := by
                  rw [hm2]; ring
              _ = c ^ (m + 2) * iterCyclicConv q (m + 2) f i := by
                  congr 1; rw [hm2, show 2 * h = h + h from by ring]
                  exact (iterCyclicConv_add f h h i).symm
    · -- Odd case: m + 2 = 2h + 1
      simp only [heven, ite_false]
      have hm2 : m + 2 = 2 * h + 1 := by omega
      -- fp result: fpCyclicConv(sq, g) where sq = fpCyclicConv(nfoldFp(h), nfoldFp(h))
      -- We need a bound on sq from the even case analysis
      -- sq(j) = conv(nfoldFp(h), nfoldFp(h))(j) / 2^K
      -- Bound on sq: sq(j) * (2^K)^(2h-1) ≤ c^(2h) * iterConv(2h, f)(j)
      set sq_fn := fun j =>
        cyclicConv q (nfoldFpCyclicConv q K h g) (nfoldFpCyclicConv q K h g) j / 2 ^ K
      have h_sq_bound : ∀ j, sq_fn j * (2 ^ K) ^ (2 * h - 1) ≤
          c ^ (2 * h) * iterCyclicConv q (2 * h) f j := by
        intro j
        -- This is the even case of the main theorem for m' = 2h, i.e., m' + 2 - 2 = 2h-2
        -- Actually, use the same div-mul + sq_bound argument directly
        calc sq_fn j * (2 ^ K) ^ (2 * h - 1)
            = cyclicConv q (nfoldFpCyclicConv q K h g) (nfoldFpCyclicConv q K h g) j
              / 2 ^ K * (2 ^ K) ^ (2 * h - 1) := rfl
          _ ≤ cyclicConv q (nfoldFpCyclicConv q K h g)
              (nfoldFpCyclicConv q K h g) j * (2 ^ K) ^ (2 * h - 2) := by
              have hsub : 2 * h - 1 = (2 * h - 2) + 1 := by omega
              rw [hsub, pow_succ]
              calc _ = (cyclicConv q (nfoldFpCyclicConv q K h g)
                  (nfoldFpCyclicConv q K h g) j / 2 ^ K * 2 ^ K) *
                  (2 ^ K) ^ (2 * h - 2) := by ring
                _ ≤ cyclicConv q (nfoldFpCyclicConv q K h g)
                  (nfoldFpCyclicConv q K h g) j * (2 ^ K) ^ (2 * h - 2) :=
                  Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ ≤ c ^ (2 * h) * iterCyclicConv q (2 * h) f j := by
              have hexp2 : 2 * h - 2 = (h - 1) * 2 := by omega
              rw [hexp2, pow_mul]
              have h_sq := cyclicConv_sq_bound (T := (2 ^ K) ^ (h - 1))
                (u := nfoldFpCyclicConv q K h g)
                (U := fun j => c ^ h * iterCyclicConv q h f j) ih j
              calc _ ≤ cyclicConv q (fun j => c ^ h * iterCyclicConv q h f j)
                      (fun j => c ^ h * iterCyclicConv q h f j) j := h_sq
                _ = c ^ h * (c ^ h * cyclicConv q (iterCyclicConv q h f) (iterCyclicConv q h f) j) := by
                    rw [cyclicConv_const_mul_left, cyclicConv_const_mul_right]
                _ = c ^ (2 * h) * cyclicConv q (iterCyclicConv q h f) (iterCyclicConv q h f) j := by
                    ring
                _ = c ^ (2 * h) * iterCyclicConv q (2 * h) f j := by
                    congr 1; rw [show 2 * h = h + h from by ring]
                    exact (iterCyclicConv_add f h h j).symm
      -- Now prove the main bound for the odd case
      show cyclicConv q sq_fn g i / 2 ^ K * (2 ^ K) ^ (m + 2 - 1) ≤
        c ^ (m + 2) * iterCyclicConv q (m + 2) f i
      calc cyclicConv q sq_fn g i / 2 ^ K * (2 ^ K) ^ (m + 2 - 1)
          ≤ cyclicConv q sq_fn g i * (2 ^ K) ^ (m + 2 - 2) := by
            have hsub : m + 2 - 1 = (m + 2 - 2) + 1 := by omega
            rw [hsub, pow_succ]
            calc _ = (cyclicConv q sq_fn g i / 2 ^ K * 2 ^ K) *
                (2 ^ K) ^ (m + 2 - 2) := by ring
              _ ≤ cyclicConv q sq_fn g i * (2 ^ K) ^ (m + 2 - 2) :=
                Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ c ^ (m + 2) * iterCyclicConv q (m + 2) f i := by
            -- m + 2 - 2 = 2h - 1. Use cyclicConv_left_bound with sq bound
            have hexp3 : m + 2 - 2 = 2 * h - 1 := by omega
            rw [hexp3]
            have h_left := cyclicConv_left_bound (T := (2 ^ K) ^ (2 * h - 1))
              (u := sq_fn) (v := g) (U := fun j => c ^ (2 * h) * iterCyclicConv q (2 * h) f j)
              h_sq_bound i
            calc cyclicConv q sq_fn g i * (2 ^ K) ^ (2 * h - 1)
                ≤ cyclicConv q (fun j => c ^ (2 * h) * iterCyclicConv q (2 * h) f j) g i := h_left
              _ = cyclicConv q (fun j => c ^ (2 * h) * iterCyclicConv q (2 * h) f j)
                    (fun j => c * f j) i := rfl
              _ = c ^ (2 * h) * (c * cyclicConv q (iterCyclicConv q (2 * h) f) f i) := by
                  rw [cyclicConv_const_mul_left, cyclicConv_const_mul_right]
              _ = c ^ (2 * h + 1) * cyclicConv q (iterCyclicConv q (2 * h) f) f i := by ring
              _ = c ^ (m + 2) * cyclicConv q (iterCyclicConv q (2 * h) f) f i := by
                  rw [hm2]
              _ = c ^ (m + 2) * iterCyclicConv q (m + 2) f i := by
                  congr 1
                  rw [hm2]; simp only [iterCyclicConv]

/-! ##### Tail of the full pipeline -/

/-- `funTailWeight` commutes with scalar multiplication. -/
theorem funTailWeight_const_mul {q B c : ℕ} (f : Fin q → ℕ) :
    funTailWeight q B (fun i => c * f i) = c * funTailWeight q B f := by
  simp only [funTailWeight]
  conv_lhs =>
    arg 2; ext i
    rw [show (if min i.val (q - i.val) ≥ q / 2 ^ (B + 1) then c * f i else 0) =
        c * (if min i.val (q - i.val) ≥ q / 2 ^ (B + 1) then f i else 0) by
      split <;> simp]
  rw [← Finset.mul_sum]

/-- `exactFailureTailWeight` equals `funTailWeight` of `χ_error_weight_modq`. -/
theorem exactFailureTailWeight_eq_funTailWeight :
    exactFailureTailWeight p = funTailWeight (q p) (B p) (χ_error_weight_modq p) := by
  simp only [exactFailureTailWeight, funTailWeight]

/-- `exactFailureTailWeight` equals `funTailWeight` of the cyclic convolution form. -/
theorem exactFailureTailWeight_eq_cyc :
    exactFailureTailWeight p = funTailWeight (q p) (B p) (χ_error_weight_modq_cyc p) := by
  rw [exactFailureTailWeight_eq_funTailWeight, χ_error_weight_modq_cyc_eq]

/-- Helper: the full fp pipeline result (nfold + final conv + tail weight) satisfies
    a tight ℕ bound in terms of iterCyclicConv and the scaling constants. -/
private theorem pipeline_bound {q K B : ℕ} [NeZero q] (c₁ c₂ : ℕ) (f g : Fin q → ℕ) (m : ℕ)
    (hm : m ≥ 1) :
    frodoFailureNumeratorMath q K B (fun j => c₁ * f j) (fun j => c₂ * g j) m *
      (2 ^ K) ^ m ≤
    c₁ ^ m * c₂ *
      funTailWeight q B (cyclicConv q (iterCyclicConv q m f) g) := by
  unfold frodoFailureNumeratorMath
  simp
  -- Key: show that for each tail index i, the entry satisfies the bound
  have h_entry : ∀ i : Fin q,
      (cyclicConv q (nfoldFpCyclicConv q K m (fun j => c₁ * f j))
        (fun j => c₂ * g j) i / 2 ^ K) * (2 ^ K) ^ m ≤
      c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i := by
    intro i
    calc cyclicConv q (nfoldFpCyclicConv q K m (fun j => c₁ * f j))
          (fun j => c₂ * g j) i / 2 ^ K * (2 ^ K) ^ m
        ≤ cyclicConv q (nfoldFpCyclicConv q K m (fun j => c₁ * f j))
          (fun j => c₂ * g j) i * (2 ^ K) ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ n =>
            simp only [Nat.succ_sub_one]; rw [pow_succ]
            calc _ = (cyclicConv q (nfoldFpCyclicConv q K (n + 1) (fun j => c₁ * f j))
                (fun j => c₂ * g j) i / 2 ^ K * 2 ^ K) * (2 ^ K) ^ n := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ cyclicConv q (fun j => c₁ ^ m * iterCyclicConv q m f j)
          (fun j => c₂ * g j) i :=
          cyclicConv_left_bound (nfoldFpCyclicConv_le_real c₁ f m hm) i
      _ = c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i := by
          rw [cyclicConv_const_mul_left, cyclicConv_const_mul_right]; ring
  -- Lift to funTailWeight
  calc funTailWeight q B
        (fun i => cyclicConv q (nfoldFpCyclicConv q K m (fun j => c₁ * f j))
          (fun j => c₂ * g j) i / 2 ^ K) * (2 ^ K) ^ m
      ≤ funTailWeight q B
          (fun i => c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i) := by
        simp only [funTailWeight, Finset.sum_mul]
        apply Finset.sum_le_sum; intro i _
        split
        · exact h_entry i
        · simp
    _ = c₁ ^ m * c₂ * funTailWeight q B (cyclicConv q (iterCyclicConv q m f) g) := by
        rw [show (fun i => c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i) =
            fun i => (c₁ ^ m * c₂) * cyclicConv q (iterCyclicConv q m f) g i from rfl]
        exact funTailWeight_const_mul _

theorem frodoFailureNumeratorSparse_le_exact (K : ℕ) (hK : K ≥ 32) :
    (frodoFailureNumeratorSparse p K hK : ℝ) ≤
      (exactFailureTailWeight p : ℝ) * 2 ^ K / (errorTotalWeight p : ℝ) := by
  rw [frodoFailureNumeratorSparse_eq_mathP]
  unfold frodoFailureNumeratorMathP
  rw [funext (arrayEval_prod_eq p K hK), funext (arrayEval_noise_eq p K (by omega))]
  rw [show (fun i => χ_prod_weight_modq p i * 2 ^ (K - 32)) =
      fun i => 2 ^ (K - 32) * χ_prod_weight_modq p i from funext fun i => mul_comm _ _]
  rw [show (fun i => χ_weight_modq p i * 2 ^ (K - 16)) =
      fun i => 2 ^ (K - 16) * χ_weight_modq p i from funext fun i => mul_comm _ _]
  set m := 2 * n p
  have hm : m ≥ 1 := by cases p <;> decide
  have hbound := pipeline_bound (2 ^ (K - 32)) (2 ^ (K - 16))
    (χ_prod_weight_modq p) (χ_weight_modq p) m hm (q := q p) (K := K) (B := B p)
  rw [show funTailWeight (q p) (B p)
      (cyclicConv (q p) (iterCyclicConv (q p) m (χ_prod_weight_modq p)) (χ_weight_modq p)) =
      exactFailureTailWeight p from by rw [exactFailureTailWeight_eq_cyc]; rfl] at hbound
  have hKm_pos : (0 : ℝ) < ((2 : ℝ) ^ K) ^ m := by positivity
  have hbound_real : (frodoFailureNumeratorMath (q p) K (B p)
      (fun j => 2 ^ (K - 32) * χ_prod_weight_modq p j)
      (fun j => 2 ^ (K - 16) * χ_weight_modq p j) m : ℝ) ≤
      ↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) * ↑(exactFailureTailWeight p) /
        ((2 : ℝ) ^ K) ^ m := by
    rw [le_div_iff₀ hKm_pos]; exact_mod_cast hbound
  have hscale : (↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) : ℝ) / ((2 : ℝ) ^ K) ^ m =
      (2 : ℝ) ^ K / ↑(errorTotalWeight p) := by
    unfold errorTotalWeight
    have : ((((2 : ℕ) ^ 32) ^ (2 * n p) * 2 ^ 16 : ℕ) : ℝ) =
        ((2 : ℝ) ^ 32) ^ (2 * n p) * (2 : ℝ) ^ 16 := by push_cast; ring
    rw [this]
    rw [show ((2 : ℝ) ^ (K - 32)) ^ m = (2 : ℝ) ^ ((K - 32) * m) from by rw [← pow_mul]]
    rw [show ((2 : ℝ) ^ K) ^ m = (2 : ℝ) ^ (K * m) from by rw [← pow_mul]]
    rw [show ((2 : ℝ) ^ 32) ^ (2 * n p) = (2 : ℝ) ^ (32 * (2 * n p)) from by rw [← pow_mul]]
    rw [← pow_add, ← pow_add, div_eq_div_iff (by positivity) (by positivity),
      ← pow_add, ← pow_add]
    congr 1
    have hm_eq : m = 2 * n p := rfl
    rw [hm_eq]
    -- (K-32)*(2*n p) + (K-16) + (32*(2*n p)+16) = K + K*(2*n p)
    -- Need to handle Nat subtraction: K-32 and K-16
    have h32 : K - 32 + 32 = K := by omega
    have h16 : K - 16 + 16 = K := by omega
    clear hbound hbound_real hKm_pos hm this
    -- Goal: (K-32)*(2*n p) + (K-16) + (32*(2*n p) + 16) = K + K*(2*n p)
    -- Substitute K-32 = K - 32 using h32: (K - 32) = K - 32
    -- The issue is Nat subtraction. Manually linearize:
    -- (K-32)*(2*n p) = K*(2*n p) - 32*(2*n p) when K ≥ 32
    -- So LHS = K*(2*n p) - 32*(2*n p) + K - 16 + 32*(2*n p) + 16 = K*(2*n p) + K = RHS
    have := h32  -- K - 32 + 32 = K
    nlinarith [Nat.sub_add_cancel (show 32 ≤ K from by omega),
               Nat.sub_add_cancel (show 16 ≤ K from by omega)]
  calc (frodoFailureNumeratorMath _ _ _ _ _ _ : ℝ)
      ≤ ↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) * ↑(exactFailureTailWeight p) /
          ((2 : ℝ) ^ K) ^ m := hbound_real
    _ = ↑(exactFailureTailWeight p) * (↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) /
          ((2 : ℝ) ^ K) ^ m) := by ring
    _ = ↑(exactFailureTailWeight p) * ((2 : ℝ) ^ K / ↑(errorTotalWeight p)) := by rw [hscale]
    _ = ↑(exactFailureTailWeight p) * 2 ^ K / ↑(errorTotalWeight p) := by ring

/-- One-step reverse bound for fpCyclicConv:
    `cyclicConv(f,g)(i) ≤ fpCyclicConv(f,g)(i) * 2^K + (2^K - 1)`. -/
private theorem fpCyclicConv_reverse {q K : ℕ} [NeZero q]
    (f g : Fin q → ℕ) (i : Fin q) :
    cyclicConv q f g i ≤ fpCyclicConv q K f g i * 2 ^ K + (2 ^ K - 1) := by
  unfold fpCyclicConv
  set a := cyclicConv q f g i
  set d := 2 ^ K
  have hd : 0 < d := by positivity
  have h1 := Nat.div_add_mod a d  -- a = a/d * d + a%d
  have h2 := Nat.mod_lt a hd      -- a%d < d
  have h3 : d - 1 + 1 = d := by omega  -- d ≥ 1
  -- a = a/d * d + a%d ≤ a/d * d + (d - 1)
  linarith

/-- Total mass of cyclicConv: `Σ cyclicConv(f,g) = (Σ f) * (Σ g)`. -/
theorem cyclicConv_total_mass {q : ℕ} [NeZero q] (f g : Fin q → ℕ) :
    Finset.univ.sum (cyclicConv q f g) = Finset.univ.sum f * Finset.univ.sum g := by
  simp only [cyclicConv]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [← Finset.mul_sum]
  rw [show (fun j : Fin q => f j * Finset.univ.sum fun i : Fin q =>
        g ⟨(q + i.val - j.val) % q, _⟩) =
      (fun j => f j * Finset.univ.sum g) from by
    ext j; congr 1
    exact Finset.sum_nbij'
      (fun i => ⟨(q + i.val - j.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩)
      (fun k => ⟨(j.val + k.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun k _ => Fin.ext (cyclicConv_idx_inv₂ (NeZero.pos q) j k))
      (fun i _ => Fin.ext (cyclicConv_idx_inv₁ (NeZero.pos q) j i))
      (fun _ _ => rfl)]
  rw [← Finset.sum_mul]

/-- Total mass of iterCyclicConv: `Σ iterCyclicConv(m, f) = (Σ f)^m`. -/
theorem iterCyclicConv_total_mass {q : ℕ} [NeZero q] (f : Fin q → ℕ) (m : ℕ) :
    Finset.univ.sum (iterCyclicConv q m f) = Finset.univ.sum f ^ m := by
  induction m with
  | zero =>
    simp only [iterCyclicConv, pow_zero]
    -- Sum of delta-at-0: Σ (if i.val = 0 then 1 else 0) = 1
    -- Exactly one i : Fin q has i.val = 0, namely ⟨0, _⟩
    calc Finset.univ.sum (fun i : Fin q => if i.val = 0 then 1 else 0)
        = Finset.univ.sum (fun i : Fin q => if i = ⟨0, NeZero.pos q⟩ then 1 else 0) := by
          apply Finset.sum_congr rfl; intro i _
          congr 1; exact propext ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
      _ = 1 := by rw [Finset.sum_ite_eq']; split <;> simp_all
  | succ m ih =>
    simp only [iterCyclicConv, pow_succ]
    rw [cyclicConv_total_mass, ih]

/-- Additivity of cyclicConv in first argument:
    `cyclicConv(f₁ + f₂, g) = cyclicConv(f₁, g) + cyclicConv(f₂, g)`. -/
private theorem cyclicConv_add_left {q : ℕ} [NeZero q] (f₁ f₂ g : Fin q → ℕ) (i : Fin q) :
    cyclicConv q (fun j => f₁ j + f₂ j) g i =
      cyclicConv q f₁ g i + cyclicConv q f₂ g i := by
  simp only [cyclicConv, Finset.sum_add_distrib, add_mul]

/-- `funTailWeight` is sub-additive. -/
private theorem funTailWeight_add {q B : ℕ} (f₁ f₂ : Fin q → ℕ) :
    funTailWeight q B (fun i => f₁ i + f₂ i) = funTailWeight q B f₁ + funTailWeight q B f₂ := by
  simp only [funTailWeight]
  rw [← Finset.sum_add_distrib]
  congr 1; ext i; split <;> simp

/-- `funTailWeight` is at most the total sum over all indices. -/
private theorem funTailWeight_le_sum {q B : ℕ} (f : Fin q → ℕ) :
    funTailWeight q B f ≤ Finset.univ.sum f := by
  apply Finset.sum_le_sum; intro i _
  split <;> omega

/-- Floor-division total mass bound: the total mass of `cyclicConv(f,g)` can be
    decomposed into the floor-divided part times `2^K` plus a remainder bounded by `q*(2^K-1)`. -/
private theorem fpCyclicConv_mass_bound {q K : ℕ} [NeZero q] (f g : Fin q → ℕ) :
    Finset.univ.sum f * Finset.univ.sum g ≤
      2 ^ K * Finset.univ.sum (fpCyclicConv q K f g) + q * (2 ^ K - 1) := by
  -- Total mass: Σ cyclicConv(f,g) = (Σ f) * (Σ g)
  rw [← cyclicConv_total_mass]
  -- For each i: cyclicConv(f,g)(i) = fpCyclicConv(f,g)(i) * 2^K + cyclicConv(f,g)(i) % 2^K
  -- So Σ cyclicConv = 2^K * Σ fpCyclicConv + Σ (cyclicConv % 2^K)
  -- And Σ (cyclicConv % 2^K) ≤ q * (2^K - 1)
  have hdecomp : Finset.univ.sum (cyclicConv q f g) =
      2 ^ K * Finset.univ.sum (fpCyclicConv q K f g) +
      Finset.univ.sum (fun i => cyclicConv q f g i % 2 ^ K) := by
    simp only [fpCyclicConv]
    rw [show (fun i : Fin q => cyclicConv q f g i / 2 ^ K) = fun i => cyclicConv q f g i / 2 ^ K
      from rfl]
    have : ∀ i : Fin q,
        cyclicConv q f g i = 2 ^ K * (cyclicConv q f g i / 2 ^ K) + cyclicConv q f g i % 2 ^ K := by
      intro i
      have := Nat.div_add_mod (cyclicConv q f g i) (2 ^ K)
      omega
    conv_lhs => arg 2; ext i; rw [this i]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdecomp]
  have hremainder : Finset.univ.sum (fun i : Fin q => cyclicConv q f g i % 2 ^ K) ≤
      q * (2 ^ K - 1) := by
    calc Finset.univ.sum (fun i : Fin q => cyclicConv q f g i % 2 ^ K)
        ≤ Finset.univ.sum (fun _ : Fin q => 2 ^ K - 1) := by
          apply Finset.sum_le_sum; intro i _
          have := Nat.mod_lt (cyclicConv q f g i) (show 0 < 2 ^ K by positivity)
          omega
      _ = q * (2 ^ K - 1) := by simp [Finset.sum_const]
  omega

/-- Total mass of nfoldFpCyclicConv is bounded below:
    the floor-division rounding in the binary method loses at most
    `(m - 1) * q` entries of total mass.

    Precisely: if `Σ f = 2^K`, then `2^K ≤ Σ nfoldFpCyclicConv(m, f) + (m - 1) * q`. -/
private theorem nfoldFpCyclicConv_mass_lower {q K : ℕ} [NeZero q]
    (f : Fin q → ℕ) (m : ℕ) (hm : m ≥ 1)
    (hmass : Finset.univ.sum f = 2 ^ K) :
    2 ^ K ≤ Finset.univ.sum (nfoldFpCyclicConv q K m f) + (m - 1) * q := by
  match m, hm with
  | 1, _ =>
    simp only [nfoldFpCyclicConv, Nat.sub_self, zero_mul, add_zero]
    exact hmass ▸ le_refl _
  | m + 2, _ =>
    set h := (m + 2) / 2 with h_def
    have hh : h ≥ 1 := by omega
    set u := nfoldFpCyclicConv q K h f
    set Mu := Finset.univ.sum u
    have ih := nfoldFpCyclicConv_mass_lower f h hh hmass
    change 2 ^ K ≤ Mu + (h - 1) * q at ih
    set sq := fpCyclicConv q K u u
    set Msq := Finset.univ.sum sq
    have h_sq_mass := fpCyclicConv_mass_bound (q := q) (K := K) u u
    change Mu * Mu ≤ 2 ^ K * Msq + q * (2 ^ K - 1) at h_sq_mass
    -- Key: squaring step preserves mass up to (2h-1)*q error
    -- We prove 2^K ≤ Msq + (2h-1)*q
    -- Rewrite to avoid ℕ subtraction: (2h-1)*q = (h-1)*q + h*q since h ≥ 1
    have h_Msq_bound : 2 ^ K ≤ Msq + (2 * h - 1) * q := by
      -- Weaken h_sq_mass: Mu*Mu ≤ 2^K * (Msq + q)
      have hsq_weak : Mu * Mu ≤ 2 ^ K * (Msq + q) := by
        have : q * (2 ^ K - 1) ≤ q * 2 ^ K := Nat.mul_le_mul_left q (Nat.sub_le _ _)
        calc Mu * Mu ≤ 2 ^ K * Msq + q * (2 ^ K - 1) := h_sq_mass
          _ ≤ 2 ^ K * Msq + q * 2 ^ K := by omega
          _ = 2 ^ K * (Msq + q) := by ring
      -- Suffices to show form without ℕ subtraction
      suffices hsuff : 2 ^ K ≤ Msq + q + (h - 1) * q + (h - 1) * q by
        have h2h : 2 * h - 1 = (h - 1) + (h - 1) + 1 := by omega
        rw [h2h]; linarith
      -- Work in ℤ for the nonlinear reasoning
      suffices h_z : (2 : ℤ) ^ K ≤ ↑Msq + ↑q + (↑h - 1) * ↑q + (↑h - 1) * ↑q by
        exact_mod_cast h_z
      have hih_z : (2 : ℤ) ^ K ≤ ↑Mu + (↑h - 1) * ↑q := by exact_mod_cast ih
      have hsq_z : (↑Mu : ℤ) * ↑Mu ≤ (2 : ℤ) ^ K * (↑Msq + ↑q) := by exact_mod_cast hsq_weak
      have hMu_ge : (↑Mu : ℤ) ≥ (2 : ℤ) ^ K - (↑h - 1) * ↑q := by linarith
      -- Case split on whether 2^K ≤ (h-1)*q
      by_cases hcase : (2 : ℤ) ^ K ≤ (↑h - 1) * ↑q
      · nlinarith [Int.natCast_nonneg Msq, Int.natCast_nonneg q]
      · push Not at hcase
        have hlo : (0 : ℤ) ≤ (2 : ℤ) ^ K - (↑h - 1) * ↑q := by linarith
        have hMu_sq : (↑Mu : ℤ) * ↑Mu ≥ ((2 : ℤ) ^ K - (↑h - 1) * ↑q) * ((2 : ℤ) ^ K - (↑h - 1) * ↑q) :=
          mul_self_le_mul_self hlo hMu_ge
        nlinarith [sq_nonneg ((↑h - 1 : ℤ) * ↑q)]
    simp only [nfoldFpCyclicConv]
    by_cases heven : (m + 2) % 2 = 0
    · -- Even case: result = sq
      simp only [heven, ite_true]
      show 2 ^ K ≤ Msq + (m + 2 - 1) * q
      -- m + 2 = 2h (since even), so m + 2 - 1 = 2h - 1
      have hm2 : m + 2 - 1 = 2 * h - 1 := by omega
      rw [hm2]; exact h_Msq_bound
    · -- Odd case: result = fpCyclicConv(sq, f)
      simp only [heven, ite_false]
      show 2 ^ K ≤ Finset.univ.sum (fpCyclicConv q K sq f) + (m + 2 - 1) * q
      set v := fpCyclicConv q K sq f
      set Mv := Finset.univ.sum v
      have h_odd_mass := fpCyclicConv_mass_bound (q := q) (K := K) sq f
      rw [hmass] at h_odd_mass
      change Msq * 2 ^ K ≤ 2 ^ K * Mv + q * (2 ^ K - 1) at h_odd_mass
      -- Msq ≤ Mv + q (cancel 2^K)
      have hMv_bound : Msq ≤ Mv + q := by
        have : Msq * 2 ^ K ≤ (Mv + q) * 2 ^ K := by
          calc Msq * 2 ^ K ≤ 2 ^ K * Mv + q * (2 ^ K - 1) := h_odd_mass
            _ ≤ 2 ^ K * Mv + q * 2 ^ K := by
              have : q * (2 ^ K - 1) ≤ q * 2 ^ K := Nat.mul_le_mul_left q (Nat.sub_le _ _)
              linarith
            _ = (Mv + q) * 2 ^ K := by ring
        exact Nat.le_of_mul_le_mul_right this (by positivity)
      -- m + 2 - 1 = 2*h (since m+2 is odd and m+2 = 2h+1)
      have hm_eq : m + 2 - 1 = 2 * h := by omega
      rw [hm_eq]
      -- From hMv_bound + h_Msq_bound:
      -- Mv + 2*h*q ≥ Msq - q + 2*h*q = Msq + (2h-1)*q ≥ 2^K
      -- But Msq ≤ Mv + q, so Mv + q ≥ Msq, i.e., Mv ≥ Msq - q (in ℕ, Msq ≤ Mv + q)
      -- Msq + (2*h-1)*q ≤ (Mv + q) + (2*h-1)*q = Mv + q + (2*h-1)*q = Mv + 2*h*q
      have : Msq + (2 * h - 1) * q ≤ Mv + 2 * h * q := by
        -- From hMv_bound: Msq ≤ Mv + q
        -- (2*h-1)*q + q = 2*h*q (since h ≥ 1)
        nlinarith [Nat.sub_add_cancel (show 1 ≤ 2 * h from by omega)]
      omega
  termination_by m

/-- Reverse pipeline bound: the exact tail weight is bounded by the fp result
    plus a rounding error, under the condition that the inputs have the right total mass.

    Specifically, if `c₁ * Σ f = 2^K` and `c₂ * Σ g = 2^K`, then the rounding
    error from the pipeline is at most `(m + 1) * q * (2^K)^m`. -/
private theorem pipeline_reverse_bound {q K B : ℕ} [NeZero q] (c₁ c₂ : ℕ)
    (f g : Fin q → ℕ) (m : ℕ) (hm : m ≥ 1)
    (hmass_f : Finset.univ.sum (fun j => c₁ * f j) = 2 ^ K)
    (hmass_g : Finset.univ.sum (fun j => c₂ * g j) = 2 ^ K) :
    c₁ ^ m * c₂ * funTailWeight q B (cyclicConv q (iterCyclicConv q m f) g) ≤
      frodoFailureNumeratorMath q K B (fun j => c₁ * f j) (fun j => c₂ * g j) m *
        (2 ^ K) ^ m +
      (m + 1) * q * (2 ^ K) ^ m := by
  set cf := fun j => c₁ * f j
  set cg := fun j => c₂ * g j
  set v := nfoldFpCyclicConv q K m cf
  set fp := frodoFailureNumeratorMath q K B cf cg m
  -- fp = funTailWeight(fpCyclicConv(v, cg))
  -- Step 1: The pointwise bound from nfoldFpCyclicConv_le_real
  have h_nfold : ∀ j, v j * (2 ^ K) ^ (m - 1) ≤ c₁ ^ m * iterCyclicConv q m f j :=
    nfoldFpCyclicConv_le_real c₁ f m hm
  -- Step 2: Define remainder r(j) = c₁^m * iterConv(m,f)(j) - v(j) * (2^K)^(m-1) ≥ 0
  set T := (2 ^ K) ^ (m - 1)
  set r := fun j => c₁ ^ m * iterCyclicConv q m f j - v j * T
  -- The addition equation: c₁^m * iterConv(m,f)(j) = v(j)*T + r(j)
  have h_decomp : ∀ j, c₁ ^ m * iterCyclicConv q m f j = v j * T + r j := by
    intro j
    show c₁ ^ m * iterCyclicConv q m f j =
        v j * T + (c₁ ^ m * iterCyclicConv q m f j - v j * T)
    exact (Nat.add_sub_cancel' (h_nfold j)).symm
  -- Step 3: Rewrite exact convolution using the decomposition
  -- c₁^m * c₂ * cyclicConv(iterConv(m,f), g)(i)
  --   = cyclicConv(c₁^m * iterConv(m,f), c₂*g)(i)                    [const_mul_both]
  --   = cyclicConv(v*T + r, c₂*g)(i)                                   [h_decomp]
  --   = cyclicConv(v*T, c₂*g)(i) + cyclicConv(r, c₂*g)(i)            [add_left]
  --   = T * cyclicConv(v, c₂*g)(i) + cyclicConv(r, c₂*g)(i)          [const_mul_left]
  have h_conv_decomp : ∀ i,
      cyclicConv q (fun j => c₁ ^ m * iterCyclicConv q m f j) cg i =
      T * cyclicConv q v cg i + cyclicConv q r cg i := by
    intro i
    rw [show (fun j => c₁ ^ m * iterCyclicConv q m f j) =
        (fun j => v j * T + r j) from funext h_decomp]
    rw [cyclicConv_add_left]
    congr 1
    rw [show (fun j => v j * T) = (fun j => T * v j) from funext fun j => mul_comm _ _]
    exact cyclicConv_const_mul_left T v cg i
  -- Step 4: Lift to funTailWeight
  -- LHS = c₁^m * c₂ * funTailWeight(cyclicConv(iterConv(m,f), g))
  --      = funTailWeight(cyclicConv(c₁^m*iterConv(m,f), c₂*g))      [const_mul_both + funTailWeight_const_mul]
  --      = funTailWeight(T*cyclicConv(v,cg) + cyclicConv(r,cg))       [h_conv_decomp]
  --      = T*funTailWeight(cyclicConv(v,cg)) + funTailWeight(cyclicConv(r,cg))  [funTailWeight_add + const_mul]
  have h_lhs_eq :
      c₁ ^ m * c₂ * funTailWeight q B (cyclicConv q (iterCyclicConv q m f) g) =
      T * funTailWeight q B (cyclicConv q v cg) + funTailWeight q B (cyclicConv q r cg) := by
    -- Pointwise identity
    have h_pw : ∀ i,
        c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i =
        T * cyclicConv q v cg i + cyclicConv q r cg i := by
      intro i
      calc c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i
          = cyclicConv q (fun j => c₁ ^ m * iterCyclicConv q m f j) cg i := by
            rw [cyclicConv_const_mul_left, cyclicConv_const_mul_right]; ring
        _ = T * cyclicConv q v cg i + cyclicConv q r cg i := h_conv_decomp i
    -- Lift scalar outside funTailWeight, then use pointwise identity
    rw [show c₁ ^ m * c₂ * funTailWeight q B (cyclicConv q (iterCyclicConv q m f) g) =
        funTailWeight q B (fun i => c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i) from by
      rw [show (fun i => c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i) =
          (fun i => (c₁ ^ m * c₂) * cyclicConv q (iterCyclicConv q m f) g i) from
        funext fun i => by ring]; rw [← funTailWeight_const_mul]]
    rw [show (fun i => c₁ ^ m * c₂ * cyclicConv q (iterCyclicConv q m f) g i) =
        (fun i => T * cyclicConv q v cg i + cyclicConv q r cg i) from funext h_pw]
    rw [funTailWeight_add, funTailWeight_const_mul]
  -- Step 5: Bound Part B — floor-division error
  have h_fp_def : fp = funTailWeight q B (fpCyclicConv q K v cg) := rfl
  have h_partB : funTailWeight q B (cyclicConv q v cg) ≤ fp * 2 ^ K + q * (2 ^ K - 1) := by
    simp only [funTailWeight]
    calc Finset.univ.sum (fun i : Fin q =>
            if min i.val (q - i.val) ≥ q / 2 ^ (B + 1)
            then cyclicConv q v cg i else 0)
        ≤ Finset.univ.sum (fun i : Fin q =>
            if min i.val (q - i.val) ≥ q / 2 ^ (B + 1)
            then fpCyclicConv q K v cg i * 2 ^ K + (2 ^ K - 1) else 0) := by
          apply Finset.sum_le_sum; intro i _; split
          · exact fpCyclicConv_reverse v cg i
          · exact le_refl 0
      _ ≤ Finset.univ.sum (fun i : Fin q =>
            (if min i.val (q - i.val) ≥ q / 2 ^ (B + 1)
            then fpCyclicConv q K v cg i else 0) * 2 ^ K +
            (if min i.val (q - i.val) ≥ q / 2 ^ (B + 1)
            then 2 ^ K - 1 else 0)) := by
          apply Finset.sum_le_sum; intro i _; split <;> omega
      _ = (Finset.univ.sum fun i : Fin q =>
            (if min i.val (q - i.val) ≥ q / 2 ^ (B + 1)
            then fpCyclicConv q K v cg i else 0) * 2 ^ K) +
          (Finset.univ.sum fun i : Fin q =>
            if min i.val (q - i.val) ≥ q / 2 ^ (B + 1)
            then 2 ^ K - 1 else 0) := Finset.sum_add_distrib
      _ ≤ fp * 2 ^ K + q * (2 ^ K - 1) := by
          apply Nat.add_le_add
          · -- Σ (fp_i * 2^K) ≤ fp * 2^K
            conv_lhs => arg 2; ext i
                        rw [show (if min i.val (q - i.val) ≥ q / 2 ^ (B + 1) then
                            fpCyclicConv q K v cg i else 0) * 2 ^ K =
                          2 ^ K * (if min i.val (q - i.val) ≥ q / 2 ^ (B + 1) then
                            fpCyclicConv q K v cg i else 0) from mul_comm _ _]
            rw [← Finset.mul_sum, mul_comm]
            exact le_rfl
          · calc _ ≤ Finset.univ.sum (fun _ : Fin q => 2 ^ K - 1) :=
                  Finset.sum_le_sum fun i _ => by split <;> omega
              _ = q * (2 ^ K - 1) := by simp [Finset.sum_const]
  -- Step 6: Bound Part A — nfold rounding error
  -- funTailWeight(cyclicConv(r, cg)) ≤ Σ r * Σ cg = Σ r * 2^K ≤ (m-1)*q*T * 2^K
  have h_partA : funTailWeight q B (cyclicConv q r cg) ≤ (m - 1) * q * (2 ^ K) ^ m := by
    calc funTailWeight q B (cyclicConv q r cg)
        ≤ Finset.univ.sum (cyclicConv q r cg) := funTailWeight_le_sum _
      _ = Finset.univ.sum r * Finset.univ.sum cg := cyclicConv_total_mass r cg
      _ = Finset.univ.sum r * 2 ^ K := by rw [hmass_g]
      _ ≤ (m - 1) * q * T * 2 ^ K := by
          apply Nat.mul_le_mul_right
          -- Need: Σ r ≤ (m-1)*q*T
          -- Σ r = Σ (c₁^m * iterConv - v*T) = c₁^m * Σ iterConv - T * Σ v
          -- = (2^K)^m - T * Σ v  ≤  (m-1)*q*T
          -- Step A: Σ r = (2^K)^m - T * Σ v
          have h_sum_r : Finset.univ.sum r = c₁ ^ m * Finset.univ.sum (iterCyclicConv q m f) -
              T * Finset.univ.sum v := by
            rw [show r = fun j => c₁ ^ m * iterCyclicConv q m f j - v j * T from rfl]
            rw [Finset.sum_tsub_distrib Finset.univ (f := fun j => c₁ ^ m * iterCyclicConv q m f j)
              (g := fun j => v j * T) (fun j _ => h_nfold j)]
            rw [show (fun j : Fin q => c₁ ^ m * iterCyclicConv q m f j) =
                (fun j => c₁ ^ m * iterCyclicConv q m f j) from rfl,
              ← Finset.mul_sum]
            rw [show (fun j : Fin q => v j * T) = fun j => T * v j from
              funext fun j => mul_comm _ _]
            rw [← Finset.mul_sum]
          -- Step B: c₁^m * Σ iterConv = (2^K)^m
          have h_exact_mass : c₁ ^ m * Finset.univ.sum (iterCyclicConv q m f) = (2 ^ K) ^ m := by
            rw [iterCyclicConv_total_mass, ← mul_pow]
            have : c₁ * Finset.univ.sum f = 2 ^ K := by
              have := hmass_f
              rw [show Finset.univ.sum cf = Finset.univ.sum (fun j => c₁ * f j) from rfl] at this
              rw [Finset.mul_sum]; exact this
            rw [this]
          -- Step C: T * Σ v ≥ (2^K)^m - (m-1)*q*T  (from mass lower bound)
          have h_mass_lower := nfoldFpCyclicConv_mass_lower cf m hm hmass_f
          -- h_mass_lower : 2^K ≤ Σ v + (m-1)*q, i.e., Σ v ≥ 2^K - (m-1)*q
          -- So T * Σ v ≥ T * (2^K - (m-1)*q) ≥ T*2^K - (m-1)*q*T = (2^K)^m - (m-1)*q*T
          -- Therefore Σ r = (2^K)^m - T*Σv ≤ (m-1)*q*T
          rw [h_sum_r, h_exact_mass]
          -- Goal: (2^K)^m - T * Σ v ≤ (m-1)*q*T
          -- Suffices: T * Σ v + (m-1)*q*T ≥ (2^K)^m
          -- = T * (Σ v + (m-1)*q) ≥ T * 2^K = (2^K)^m
          have hT_2K : T * 2 ^ K = (2 ^ K) ^ m := by
            show (2 ^ K) ^ (m - 1) * 2 ^ K = (2 ^ K) ^ m
            rw [← pow_succ]; congr 1; omega
          suffices h : T * Finset.univ.sum v + (m - 1) * q * T ≥ (2 ^ K) ^ m by omega
          calc (2 ^ K) ^ m = T * 2 ^ K := hT_2K.symm
            _ ≤ T * (Finset.univ.sum v + (m - 1) * q) :=
              Nat.mul_le_mul_left _ h_mass_lower
            _ = T * Finset.univ.sum v + (m - 1) * q * T := by ring
      _ = (m - 1) * q * (2 ^ K) ^ m := by
          rw [show (m - 1) * q * T * 2 ^ K = (m - 1) * q * (T * 2 ^ K) from by ring]
          have hT_eq : T * 2 ^ K = (2 ^ K) ^ m := by
            show (2 ^ K) ^ (m - 1) * 2 ^ K = (2 ^ K) ^ m
            rw [← pow_succ]; congr 1; omega
          rw [hT_eq]
  -- Step 7: Combine Parts A and B
  rw [h_lhs_eq]
  have hT_2K : T * 2 ^ K = (2 ^ K) ^ m := by
    show (2 ^ K) ^ (m - 1) * 2 ^ K = (2 ^ K) ^ m
    rw [← pow_succ]; congr 1; omega
  calc T * funTailWeight q B (cyclicConv q v cg) + funTailWeight q B (cyclicConv q r cg)
      ≤ T * (fp * 2 ^ K + q * (2 ^ K - 1)) + (m - 1) * q * (2 ^ K) ^ m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h_partB) h_partA
    _ ≤ fp * (2 ^ K) ^ m + q * (2 ^ K) ^ m + (m - 1) * q * (2 ^ K) ^ m := by
        have : T * (q * (2 ^ K - 1)) ≤ q * (2 ^ K) ^ m := by
          calc T * (q * (2 ^ K - 1)) = q * (T * (2 ^ K - 1)) := by ring
            _ ≤ q * (T * 2 ^ K) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = q * (2 ^ K) ^ m := by rw [hT_2K]
        nlinarith
    _ = fp * (2 ^ K) ^ m + (m - 1 + 1) * q * (2 ^ K) ^ m := by ring
    _ = fp * (2 ^ K) ^ m + m * q * (2 ^ K) ^ m := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [this]
    _ ≤ fp * (2 ^ K) ^ m + (m + 1) * q * (2 ^ K) ^ m := by
        apply Nat.add_le_add_left; apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right; omega

theorem frodoFailureNumeratorSparse_ge_exact (K : ℕ) (hK : K ≥ 32) :
    (exactFailureTailWeight p : ℝ) * 2 ^ K / (errorTotalWeight p : ℝ) ≤
      (frodoFailureNumeratorSparse p K hK : ℝ) +
        ↑((2 * n p + 1) * q p) := by
  rw [frodoFailureNumeratorSparse_eq_mathP]
  unfold frodoFailureNumeratorMathP
  rw [funext (arrayEval_prod_eq p K hK), funext (arrayEval_noise_eq p K (by omega))]
  rw [show (fun i => χ_prod_weight_modq p i * 2 ^ (K - 32)) =
      fun i => 2 ^ (K - 32) * χ_prod_weight_modq p i from funext fun i => mul_comm _ _]
  rw [show (fun i => χ_weight_modq p i * 2 ^ (K - 16)) =
      fun i => 2 ^ (K - 16) * χ_weight_modq p i from funext fun i => mul_comm _ _]
  set m := 2 * n p
  have hm : m ≥ 1 := by cases p <;> decide
  -- Use the reverse pipeline bound
  have hmass_f : Finset.univ.sum (fun j => 2 ^ (K - 32) * χ_prod_weight_modq p j) = 2 ^ K := by
    rw [← Finset.mul_sum, χ_prod_weight_modq_total, ← pow_add]
    congr 1; omega
  have hmass_g : Finset.univ.sum (fun j => 2 ^ (K - 16) * χ_weight_modq p j) = 2 ^ K := by
    rw [← Finset.mul_sum, χ_weight_modq_total, ← pow_add]
    congr 1; omega
  have hbound := pipeline_reverse_bound (2 ^ (K - 32)) (2 ^ (K - 16))
    (χ_prod_weight_modq p) (χ_weight_modq p) m hm hmass_f hmass_g
    (q := q p) (K := K) (B := B p)
  rw [show funTailWeight (q p) (B p)
      (cyclicConv (q p) (iterCyclicConv (q p) m (χ_prod_weight_modq p)) (χ_weight_modq p)) =
      exactFailureTailWeight p from by rw [exactFailureTailWeight_eq_cyc]; rfl] at hbound
  -- hbound : C * exact_tail ≤ fp * S + (m+1)*q*S
  -- Goal: exact_tail * 2^K / errorTotalWeight ≤ fp + (m+1)*q
  -- Note: C/S = 2^K / errorTotalWeight (same as in _le_exact)
  have hKm_pos : (0 : ℝ) < ((2 : ℝ) ^ K) ^ m := by positivity
  have hbound_real :
      ↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) * ↑(exactFailureTailWeight p) /
        ((2 : ℝ) ^ K) ^ m ≤
      (↑(frodoFailureNumeratorMath (q p) K (B p)
          (fun j => 2 ^ (K - 32) * χ_prod_weight_modq p j)
          (fun j => 2 ^ (K - 16) * χ_weight_modq p j) m) : ℝ) + ↑((m + 1) * q p) := by
    rw [div_le_iff₀ hKm_pos]
    calc ↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) * ↑(exactFailureTailWeight p)
        = ↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16) * exactFailureTailWeight p) := by push_cast; ring
      _ ≤ ↑(frodoFailureNumeratorMath (q p) K (B p)
              (fun j => 2 ^ (K - 32) * χ_prod_weight_modq p j)
              (fun j => 2 ^ (K - 16) * χ_weight_modq p j) m *
            (2 ^ K) ^ m + (m + 1) * q p * (2 ^ K) ^ m) := by exact_mod_cast hbound
      _ = (↑(frodoFailureNumeratorMath (q p) K (B p)
              (fun j => 2 ^ (K - 32) * χ_prod_weight_modq p j)
              (fun j => 2 ^ (K - 16) * χ_weight_modq p j) m) + ↑((m + 1) * q p)) *
            ((2 : ℝ) ^ K) ^ m := by push_cast; ring
  have hscale : (↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) : ℝ) / ((2 : ℝ) ^ K) ^ m =
      (2 : ℝ) ^ K / ↑(errorTotalWeight p) := by
    unfold errorTotalWeight
    have : ((((2 : ℕ) ^ 32) ^ (2 * n p) * 2 ^ 16 : ℕ) : ℝ) =
        ((2 : ℝ) ^ 32) ^ (2 * n p) * (2 : ℝ) ^ 16 := by push_cast; ring
    rw [this]
    rw [show ((2 : ℝ) ^ (K - 32)) ^ m = (2 : ℝ) ^ ((K - 32) * m) from by rw [← pow_mul]]
    rw [show ((2 : ℝ) ^ K) ^ m = (2 : ℝ) ^ (K * m) from by rw [← pow_mul]]
    rw [show ((2 : ℝ) ^ 32) ^ (2 * n p) = (2 : ℝ) ^ (32 * (2 * n p)) from by rw [← pow_mul]]
    rw [← pow_add, ← pow_add, div_eq_div_iff (by positivity) (by positivity),
      ← pow_add, ← pow_add]
    congr 1
    have hm_eq : m = 2 * n p := rfl
    rw [hm_eq]
    have h32 : K - 32 + 32 = K := by omega
    have h16 : K - 16 + 16 = K := by omega
    clear hbound hbound_real hKm_pos hm this
    nlinarith [Nat.sub_add_cancel (show 32 ≤ K from by omega),
               Nat.sub_add_cancel (show 16 ≤ K from by omega)]
  calc ↑(exactFailureTailWeight p) * 2 ^ K / ↑(errorTotalWeight p)
      = ↑(exactFailureTailWeight p) * (↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) /
          ((2 : ℝ) ^ K) ^ m) := by rw [hscale]; ring
    _ = ↑((2 ^ (K - 32)) ^ m * 2 ^ (K - 16)) * ↑(exactFailureTailWeight p) /
          ((2 : ℝ) ^ K) ^ m := by ring
    _ ≤ ↑(frodoFailureNumeratorMath _ _ _ _ _ _) + ↑((m + 1) * q p) := hbound_real

/-! #### Union bound over ciphertext coefficients -/

end ExactFailureProb

/-! ### Failure Probability Bounds

We establish the decryption failure probability for each FrodoKEM parameter set
by computing `frodoFailureNumeratorSparse` (the per-coefficient failure weight
at K=300 fixed-point precision) and verifying two-sided bounds.

**Interpretation.** The total failure probability (union bound over `nbar² = 64`
coefficients) is approximately `t / 2^300` where `t = 64 · num` and `num` is the
per-coefficient numerator. The failure exponent is `-log₂(t / 2^300) = 300 - log₂(t)`.

**20th-power trick.** We localize `log₂(t)` via `2^a < t^20 < 2^b`, which gives
`a/20 < log₂(t) < b/20`. With `b - a ∈ {1, 2}`, this pins the exponent to an interval
of width `0.05` or `0.1`, uniquely determining the one-decimal-place value from [ISO, Table A.1].

**Rounding error.** The K=300 fixed-point computation introduces total rounding
error bounded by `2^(-283)` — negligible compared to the failure probabilities.
-/

section FailureProbabilityBounds

/-! #### Per-coefficient failure numerators -/

/- The below theorems proved by native_decide compute the sparse failure decryption
   probability and are therefore a bit slow. They will take several minutes and are
   sorted in increasing order. In particular, the 640 parameter set takes a while.
   To avoid repeated checking, replace native_decide with sorry. -/

/-- SL1344: exact per-coefficient failure numerator (K=300 fixed-point). -/
theorem frodoFailureNumerator_1344 :
    frodoFailureNumeratorSparse .SL1344 300 (by omega) = 3126315549238 := by
  native_decide

/-- SL976: exact per-coefficient failure numerator (K=300 fixed-point). -/
theorem frodoFailureNumerator_976 :
    frodoFailureNumeratorSparse .SL976 300 (by omega) =
      26924629527484112602761911802 := by
  native_decide

/-- SL640: exact per-coefficient failure numerator (K=300 fixed-point). -/
theorem frodoFailureNumerator_640 :
    frodoFailureNumeratorSparse .SL640 300 (by omega) =
      55141903183930725946320674465657709825615090078 := by
  native_decide

/-! #### Union bound: total failure probability ≤ 1

The total decryption failure probability (union bound over `nbar² = 64`
ciphertext coefficients) is at most 1.  The proof uses
`frodoFailureNumeratorSparse_ge_exact` to upper-bound the exact tail weight
via the fixed-point numerator plus rounding error, then verifies the resulting
pure-arithmetic bound per parameter set (rewriting with the numerator values
already computed above to avoid redundant `native_decide` evaluation). -/

/-- For each parameter set, `64 * (fp_numerator + (2n+1) * q) ≤ 2^300`.
    Uses the concrete numerator values from `frodoFailureNumerator_*` so the
    expensive sparse convolution is not re-run. -/
private theorem fp_rounding_bound_le_pow300 (p : SecurityLevel) :
    64 * (frodoFailureNumeratorSparse p 300 (by omega) +
      (2 * n p + 1) * q p) ≤ 2 ^ 300 := by
  cases p
  · rw [frodoFailureNumerator_640]; native_decide
  · rw [frodoFailureNumerator_976]; native_decide
  · rw [frodoFailureNumerator_1344]; native_decide

/-- The total decryption failure probability (union bound over `nbar² = 64`
    ciphertext coefficients) is at most 1. -/
theorem totalFailureProb_le (p : SecurityLevel) :
    nbar ^ 2 * exactFailureProbPerCoeff p ≤ 1 := by
  unfold exactFailureProbPerCoeff nbar
  have hET := errorTotalWeight_pos p
  have hET_real : (0 : ℝ) < ↑(errorTotalWeight p) := by exact_mod_cast hET
  -- Suffices: 64 * exactFailureTailWeight p ≤ errorTotalWeight p
  suffices h : (64 : ℝ) * ↑(exactFailureTailWeight p) ≤ ↑(errorTotalWeight p) by
    calc (↑8 : ℝ) ^ 2 * (↑(exactFailureTailWeight p) / ↑(errorTotalWeight p))
        = 64 * ↑(exactFailureTailWeight p) / ↑(errorTotalWeight p) := by ring
      _ ≤ 1 := (div_le_one hET_real).mpr h
  -- Use _ge_exact at K=300
  have hge := frodoFailureNumeratorSparse_ge_exact p 300 (by omega)
  rw [div_le_iff₀ hET_real] at hge
  -- hge : ↑(exactFailureTailWeight p) * 2^300 ≤ (↑fp + q*(log+2)) * ↑(errorTotalWeight p)
  have hbound := fp_rounding_bound_le_pow300 p
  -- Combine: 64 * tail * K₀ ≤ 64*(fp+q*(log+2)) * total ≤ K₀ * total
  set K₀ : ℝ := (2 : ℝ) ^ (300 : ℕ)
  -- Fold 2^300 in hge into K₀ so tactics don't try to evaluate the large literal
  change ↑(exactFailureTailWeight p) * K₀ ≤ _ at hge
  have hK₀_pos : (0 : ℝ) < K₀ := by positivity
  have hbound_real : (64 : ℝ) * (↑(frodoFailureNumeratorSparse p 300 (by omega)) +
      ↑((2 * n p + 1) * q p)) ≤ K₀ := by
    change _ ≤ (2 : ℝ) ^ (300 : ℕ)
    push_cast; exact_mod_cast hbound
  calc (64 : ℝ) * ↑(exactFailureTailWeight p)
      = 64 * ↑(exactFailureTailWeight p) * K₀ / K₀ := by field_simp
    _ ≤ (64 * (↑(frodoFailureNumeratorSparse p 300 (by omega)) +
          ↑((2 * n p + 1) * q p))) *
          ↑(errorTotalWeight p) / K₀ := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hK₀_pos)
        have h1 := mul_le_mul_of_nonneg_left hge (show (0:ℝ) ≤ 64 by norm_num)
        rw [← mul_assoc] at h1; rwa [← mul_assoc] at h1
    _ ≤ K₀ * ↑(errorTotalWeight p) / K₀ := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hK₀_pos)
        exact mul_le_mul_of_nonneg_right hbound_real (by positivity)
    _ = ↑(errorTotalWeight p) := by field_simp

/-! #### Total failure weights

The total failure weight `t = nbar² · num = 64 · num` incorporates the union bound
over all `nbar² = 64` ciphertext coefficients. We define abbreviations as concrete
values (avoiding expensive re-computation) and prove they equal
`64 * frodoFailureNumeratorSparse` via the numerator theorems. -/

/-- Total failure weight for SL1344: `nbar² · per-coefficient numerator`. -/
abbrev frodoFailureWeight_1344 : ℕ := 200084195151232

/-- Total failure weight for SL976. -/
abbrev frodoFailureWeight_976 : ℕ := 1723176289758983206576762355328

/-- Total failure weight for SL640. -/
abbrev frodoFailureWeight_640 : ℕ := 3529081803771566460564523165802093428839365764992

/-- `frodoFailureWeight_1344 = 64 * frodoFailureNumeratorSparse`. -/
theorem frodoFailureWeight_1344_eq :
    frodoFailureWeight_1344 = 64 * frodoFailureNumeratorSparse .SL1344 300 (by omega) := by
  rw [frodoFailureNumerator_1344]

/-- `frodoFailureWeight_976 = 64 * frodoFailureNumeratorSparse`. -/
theorem frodoFailureWeight_976_eq :
    frodoFailureWeight_976 = 64 * frodoFailureNumeratorSparse .SL976 300 (by omega) := by
  rw [frodoFailureNumerator_976]

/-- `frodoFailureWeight_640 = 64 * frodoFailureNumeratorSparse`. -/
theorem frodoFailureWeight_640_eq :
    frodoFailureWeight_640 = 64 * frodoFailureNumeratorSparse .SL640 300 (by omega) := by
  rw [frodoFailureNumerator_640]

/-! #### Narrow 20th-power bounds

These bounds pin `log₂(t)` to an interval of width `1/20 = 0.05`,
computed via `native_decide` on the concrete weight values. -/

/-- SL1344: `2^950 < t^20 < 2^951`, i.e., `log₂(t) ∈ (47.50, 47.55)`. -/
theorem frodoFailureExponent_1344_narrow :
    2 ^ 950 < frodoFailureWeight_1344 ^ 20 ∧
    frodoFailureWeight_1344 ^ 20 < 2 ^ 951 := by
  native_decide

/-- SL976: `2^2008 < t^20 < 2^2009`, i.e., `log₂(t) ∈ (100.40, 100.45)`. -/
theorem frodoFailureExponent_976_narrow :
    2 ^ 2008 < frodoFailureWeight_976 ^ 20 ∧
    frodoFailureWeight_976 ^ 20 < 2 ^ 2009 := by
  native_decide

/-- SL640: `2^3225 < t^20 < 2^3226`, i.e., `log₂(t) ∈ (161.25, 161.30)`. -/
theorem frodoFailureExponent_640_narrow :
    2 ^ 3225 < frodoFailureWeight_640 ^ 20 ∧
    frodoFailureWeight_640 ^ 20 < 2 ^ 3226 := by
  native_decide

/-! #### Real-valued failure exponent bounds

We define the (approximate) failure probability as `t / 2^K` where `t` is the total
failure weight and `K = 300` is the fixed-point precision, then convert the 20th-power
bounds to formal `Real.logb` statements about `-logb 2 (failureProb)`.

The key translation: `2^a < t^20 ∧ t^20 < 2^b` for natural `t > 0` implies
`a/20 < Real.logb 2 t < b/20`, using `lt_logb_iff_rpow_lt` and `logb_lt_iff_lt_rpow`
together with `logb_pow`. -/

/-- Approximate failure probability for SL1344 (union bound, K=300 fixed-point). -/
noncomputable def frodoFailureProb_1344 : ℝ :=
  (frodoFailureWeight_1344 : ℝ) / 2 ^ 300

/-- Approximate failure probability for SL976. -/
noncomputable def frodoFailureProb_976 : ℝ :=
  (frodoFailureWeight_976 : ℝ) / 2 ^ 300

/-- Approximate failure probability for SL640. -/
noncomputable def frodoFailureProb_640 : ℝ :=
  (frodoFailureWeight_640 : ℝ) / 2 ^ 300

open Real in
/-- `-logb 2 (failureProb) = 300 - logb 2 t` for any positive failure weight `t`. -/
private theorem neg_logb_failureProb {t : ℕ} (ht : 0 < t) :
    -logb 2 ((t : ℝ) / 2 ^ 300) = 300 - logb 2 (t : ℝ) := by
  rw [logb_div (by positivity) (by positivity), logb_pow,
    show logb 2 (2 : ℝ) = 1 from logb_self_eq_one (by norm_num)]
  ring

open Real in
/-- Helper: translate `2^lo < t^n ∧ t^n < 2^hi` (for `t > 0`, `n > 0`) into
    `lo/n < logb 2 t < hi/n`. -/
private theorem logb_bounds_of_pow_bounds
    {t : ℕ} {n lo hi : ℕ}
    (ht : 0 < t) (hn : 0 < n)
    (hlo : 2 ^ lo < t ^ n)
    (hhi : t ^ n < 2 ^ hi) :
    (lo : ℝ) / n < logb 2 (t : ℝ) ∧ logb 2 (t : ℝ) < hi / n := by
  have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htn_real : (0 : ℝ) < (t : ℝ) ^ (n : ℕ) := pow_pos ht_real n
  have hone_lt_two : (1 : ℝ) < 2 := by norm_num
  -- Cast hypotheses to ℝ
  have hlo_real : (2 : ℝ) ^ lo < (t : ℝ) ^ n := by exact_mod_cast hlo
  have hhi_real : (t : ℝ) ^ n < (2 : ℝ) ^ hi := by exact_mod_cast hhi
  constructor
  · -- lo / n < logb 2 t  ↔  lo < n * logb 2 t = logb 2 (t^n)
    rw [div_lt_iff₀ hn_real, mul_comm, ← logb_pow]
    rw [lt_logb_iff_rpow_lt hone_lt_two htn_real, rpow_natCast]
    exact hlo_real
  · -- logb 2 t < hi / n  ↔  logb 2 (t^n) = n * logb 2 t < hi
    rw [lt_div_iff₀ hn_real, mul_comm, ← logb_pow]
    rw [logb_lt_iff_lt_rpow hone_lt_two htn_real, rpow_natCast]
    exact hhi_real

open Real in
/-- SL1344: `-log₂(failure prob) ∈ (5049/20, 5051/20)`, i.e., rounds to **252.5**.
    Here `5049/20 = 252.45` and `5051/20 = 252.55`. -/
theorem frodoFailureExponent_1344 :
    (5049 : ℝ) / 20 < -logb 2 frodoFailureProb_1344 ∧
    -logb 2 frodoFailureProb_1344 < 5051 / 20 := by
  have key : -logb 2 frodoFailureProb_1344 = 300 - logb 2 (frodoFailureWeight_1344 : ℝ) := by
    unfold frodoFailureProb_1344
    exact neg_logb_failureProb (by native_decide)
  rw [key]
  have ⟨_, hhi⟩ := frodoFailureExponent_1344_narrow
  have ⟨hlog_lo, hlog_hi⟩ := logb_bounds_of_pow_bounds
    (by native_decide) (by omega : 0 < 20)
    (by native_decide : 2 ^ 949 < frodoFailureWeight_1344 ^ 20)
    hhi
  constructor <;> [linarith; linarith]

open Real in
/-- SL1344: `-log₂(failure prob) ∈ (252.45, 252.55)`, with decimal literals. -/
theorem frodoFailureExponent_1344_decimal :
    (252.45 : ℝ) < -logb 2 frodoFailureProb_1344 ∧
    -logb 2 frodoFailureProb_1344 < (252.55 : ℝ) := by
  have ⟨h₁, h₂⟩ := frodoFailureExponent_1344
  constructor <;> [linarith [show (252.45 : ℝ) = 5049 / 20 by norm_num];
                    linarith [show (252.55 : ℝ) = 5051 / 20 by norm_num]]

open Real in
/-- SL976: `-log₂(failure prob) ∈ (3991/20, 3993/20)`, i.e., rounds to **199.6**.
    Here `3991/20 = 199.55` and `3993/20 = 199.65`. -/
theorem frodoFailureExponent_976 :
    (3991 : ℝ) / 20 < -logb 2 frodoFailureProb_976 ∧
    -logb 2 frodoFailureProb_976 < 3993 / 20 := by
  have key : -logb 2 frodoFailureProb_976 = 300 - logb 2 (frodoFailureWeight_976 : ℝ) := by
    unfold frodoFailureProb_976
    exact neg_logb_failureProb (by native_decide)
  rw [key]
  have ⟨_, hhi⟩ := frodoFailureExponent_976_narrow
  have ⟨hlog_lo, hlog_hi⟩ := logb_bounds_of_pow_bounds
    (by native_decide) (by omega : 0 < 20)
    (by native_decide : 2 ^ 2007 < frodoFailureWeight_976 ^ 20)
    hhi
  constructor <;> [linarith; linarith]

open Real in
/-- SL976: `-log₂(failure prob) ∈ (199.55, 199.65)`, with decimal literals. -/
theorem frodoFailureExponent_976_decimal :
    (199.55 : ℝ) < -logb 2 frodoFailureProb_976 ∧
    -logb 2 frodoFailureProb_976 < (199.65 : ℝ) := by
  have ⟨h₁, h₂⟩ := frodoFailureExponent_976
  constructor <;> [linarith [show (199.55 : ℝ) = 3991 / 20 by norm_num];
                    linarith [show (199.65 : ℝ) = 3993 / 20 by norm_num]]

open Real in
/-- SL640: `-log₂(failure prob) ∈ (2774/20, 2775/20)`, i.e., rounds to **138.7**.
    Here `2774/20 = 138.70` and `2775/20 = 138.75`. -/
theorem frodoFailureExponent_640 :
    (2774 : ℝ) / 20 < -logb 2 frodoFailureProb_640 ∧
    -logb 2 frodoFailureProb_640 < 2775 / 20 := by
  have key : -logb 2 frodoFailureProb_640 = 300 - logb 2 (frodoFailureWeight_640 : ℝ) := by
    unfold frodoFailureProb_640
    exact neg_logb_failureProb (by native_decide)
  rw [key]
  have ⟨hlo, hhi⟩ := frodoFailureExponent_640_narrow
  have ⟨hlog_lo, hlog_hi⟩ := logb_bounds_of_pow_bounds
    (by native_decide) (by omega : 0 < 20)
    hlo hhi
  constructor <;> [linarith; linarith]

open Real in
/-- SL640: `-log₂(failure prob) ∈ (138.70, 138.75)`, with decimal literals. -/
theorem frodoFailureExponent_640_decimal :
    (138.70 : ℝ) < -logb 2 frodoFailureProb_640 ∧
    -logb 2 frodoFailureProb_640 < (138.75 : ℝ) := by
  have ⟨h₁, h₂⟩ := frodoFailureExponent_640
  constructor <;> [linarith [show (138.70 : ℝ) = 2774 / 20 by norm_num];
                    linarith [show (138.75 : ℝ) = 2775 / 20 by norm_num]]

end FailureProbabilityBounds

end Spec.Frodo
