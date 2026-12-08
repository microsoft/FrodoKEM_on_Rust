/-
  Encoding/Decode2.lean — `frodo_decode` (matrix → bit string).

  Rust source: `src/frodokem/mod.rs::frodo_decode` (L563).
  Spec target: `Spec.FrodoKEM.Decode` (Spec.lean L339).

  ## Algorithm

  Dual of `frodo_encode`.  Each input coefficient `c ∈ ZMod (q sl)`
  is decoded to `dc sl c ∈ {0, ..., 2^B - 1}` (round-to-nearest of
  `c * 2^B / q`); the `B sl` bits of the decoded value are packed
  into the output byte stream in the same per-cell layout as
  `frodo_encode`.

  ## Decompose plan

  Same shape as `frodo_encode`: nested `nbar × nbar` loop; no fold
  helper needed.

  ## FC

  `bytesToBitstring out_final = Decode sl (toMatrixQ sl in_mat)`,
  bridged via the same `B sl * nbar * nbar = lensec sl` cast.
-/
import Properties.FrodoKEM.Basic
import Properties.Iterators
import Properties.FrodoKEM.Encoding.DcCorrespondence

open Aeneas Aeneas.Std Result
open Spec
open Spec.FrodoKEM
open Properties.FrodoKEM
open frodokem

namespace Properties.FrodoKEM

set_option maxHeartbeats 4000000

/-! ## Pure helpers for `Decode` — `dcVal` and `decode_wordVal`

**STRICT FORM**: every indexed access uses `[]'h` with a bound proof,
never `[]!`.  All accesses into `m : Slice U16` carry an explicit
`< m.length` hypothesis. -/

/-- Per-cell decoded value as a `ℕ`.  Wraps `Spec.FrodoKEM.dc` applied to
the `u16ToZq` projection of `x`. -/
noncomputable def dcVal (sl : SecurityLevel) (x : Std.U16) : ℕ :=
  dc sl (u16ToZq sl x)

/-- `dcVal` is bounded by `2^B sl`. -/
private theorem dcVal_lt (sl : SecurityLevel) (x : Std.U16) :
    dcVal sl x < 2 ^ B sl := by
  unfold dcVal dc
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))

/-- Expected value of the U64 word accumulator after processing the
`count` cells starting at flat index `base` in slice `m`.

Inductive on `count`.  At step `n+1`, accumulator gains the term
`dcVal sl (m[base + n]) * 2 ^ (n * B sl)` from the `n`th cell of this
stripe.  **STRICT FORM**: requires `base + count ≤ m.length` so all
accesses are bound-checked.  -/
noncomputable def decode_wordVal (sl : SecurityLevel)
    (m : Slice Std.U16) (base count : ℕ) (h_bound : base + count ≤ m.val.length) :
    ℕ :=
  match hc : count with
  | 0 => 0
  | n + 1 =>
    decode_wordVal sl m base n (by omega) +
      dcVal sl (m.val[base + n]'(by omega)) * 2 ^ (n * B sl)

@[simp]
private theorem decode_wordVal_zero (sl : SecurityLevel)
    (m : Slice Std.U16) (base : ℕ) (h_bound : base + 0 ≤ m.val.length) :
    decode_wordVal sl m base 0 h_bound = 0 := by
  unfold decode_wordVal; rfl

private theorem decode_wordVal_succ (sl : SecurityLevel)
    (m : Slice Std.U16) (base n : ℕ) (h_bound : base + (n + 1) ≤ m.val.length) :
    decode_wordVal sl m base (n + 1) h_bound =
      decode_wordVal sl m base n (by omega) +
        dcVal sl (m.val[base + n]'(by omega)) * 2 ^ (n * B sl) := by
  rfl

/-- `decode_wordVal` is bounded by `2 ^ (count * B sl)`. -/
private theorem decode_wordVal_lt (sl : SecurityLevel)
    (m : Slice Std.U16) (base count : ℕ) (h_bound : base + count ≤ m.val.length) :
    decode_wordVal sl m base count h_bound < 2 ^ (count * B sl) := by
  induction count with
  | zero => simp [decode_wordVal_zero]
  | succ n ih =>
    rw [decode_wordVal_succ]
    have hB_pos : 0 < B sl := by cases sl <;> decide
    have hpow_pos : 0 < 2 ^ (n * B sl) := Nat.pos_of_ne_zero (by positivity)
    have h_prev_lt : decode_wordVal sl m base n (by omega) ≤ 2 ^ (n * B sl) - 1 :=
      Nat.le_sub_one_of_lt (ih (by omega))
    have h_dc_lt : dcVal sl (m.val[base + n]'(by omega)) ≤ 2 ^ B sl - 1 :=
      Nat.le_sub_one_of_lt (dcVal_lt sl _)
    have hB_pow_ge : 1 ≤ 2 ^ B sl := Nat.pos_of_ne_zero (by positivity)
    have hprod : 2 ^ (n * B sl) ≤ 2 ^ B sl * 2 ^ (n * B sl) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
    calc decode_wordVal sl m base n (by omega) +
          dcVal sl (m.val[base + n]'(by omega)) * 2 ^ (n * B sl)
        ≤ (2 ^ (n * B sl) - 1) + (2 ^ B sl - 1) * 2 ^ (n * B sl) := by
          apply Nat.add_le_add h_prev_lt
          exact Nat.mul_le_mul_right _ h_dc_lt
      _ = 2 ^ B sl * 2 ^ (n * B sl) - 1 := by
          rw [Nat.sub_one_mul]
          omega
      _ = 2 ^ ((n + 1) * B sl) - 1 := by
          congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]; ring
      _ < 2 ^ ((n + 1) * B sl) :=
          Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) Nat.one_pos

/-! ## Bridge from `dcVal` to the computable `specDcComputable` -/

/-- `dcVal sl x = specDcComputable sl x.val` — both compute `dc sl _` on
the U16 input, the former via `u16ToZq` and the latter via direct cast. -/
private theorem dcVal_eq_specDcComputable (sl : SecurityLevel) (x : Std.U16) :
    dcVal sl x = specDcComputable sl x.val := by
  unfold dcVal specDcComputable u16ToZq
  congr 1
  show ZMod.cast (n := UInt16.size) x.val = ((x.val : ℕ) : ZMod (q sl))
  rw [ZMod.cast_natCast (h := ?_)]
  · cases sl <;> decide

/-! ## OR-of-shifted-pieces equals addition

Used in the inner-loop proof: when `word` has all its bits below position
`pos` and `piece` fits in `width` bits, `(word ||| piece <<< pos)` equals
`word + piece * 2^pos` (no overlap, so OR = ADD).

This is the U64-specific lemma; the BV proof goes through
`BitVec.add_eq_or_of_and_eq_zero`. -/

private theorem u64_or_shift_eq_add
    (word piece : Std.U64) (pos width : ℕ)
    (h_word : word.val < 2 ^ pos)
    (h_piece : piece.val < 2 ^ width)
    (h_fit : pos + width ≤ 64)
    (shifted : Std.U64)
    (h_shifted : shifted.val = piece.val * 2 ^ pos) :
    (word ||| shifted).val = word.val + piece.val * 2 ^ pos := by
  rw [Std.UScalar.val_or, h_shifted]
  /- Step 1: AND = 0 because of non-overlap. -/
  have h_and : word.val &&& (piece.val * 2 ^ pos) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    by_cases hi : i < pos
    · have : (piece.val * 2 ^ pos).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [show ¬ (i ≥ pos) from by omega]
      simp [this]
    · have : word.val.testBit i = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le h_word
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]
  /- Step 2: both values fit in 64 bits. -/
  have h_word64 : word.val < 2 ^ 64 := by
    have h := word.hmax
    have : Std.U64.size = 2 ^ 64 := by native_decide
    omega
  have h_shift64 : piece.val * 2 ^ pos < 2 ^ 64 := by
    calc piece.val * 2 ^ pos
        < 2 ^ width * 2 ^ pos :=
          Nat.mul_lt_mul_of_pos_right h_piece (Nat.pos_of_ne_zero (by positivity))
      _ = 2 ^ (width + pos) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  /- Step 3: sum fits in 64 bits — derived from non-overlap. -/
  have h_sum64 : word.val + piece.val * 2 ^ pos < 2 ^ 64 := by
    suffices h : (word.val + piece.val * 2 ^ pos : Int) < 2 ^ 64 by exact_mod_cast h
    calc (word.val + piece.val * 2 ^ pos : Int)
        ≤ (2 ^ pos - 1) + (2 ^ width - 1) * (2 : Int) ^ pos := by
          have hpos_one : (1 : ℤ) ≤ (2 : ℤ)^pos := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hwidth_one : (1 : ℤ) ≤ (2 : ℤ)^width := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hcast_pos : (((2 : ℕ)^pos - 1 : ℕ) : ℤ) = (2 : ℤ)^pos - 1 := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
            push_cast; ring
          have hcast_width : (((2 : ℕ)^width - 1 : ℕ) : ℤ) = (2 : ℤ)^width - 1 := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
            push_cast; ring
          have h1 : (word.val : ℤ) ≤ (2 : ℤ) ^ pos - 1 := by
            have hcast : (word.val : ℤ) ≤ ((2 ^ pos - 1 : ℕ) : ℤ) := by
              exact_mod_cast Nat.le_sub_one_of_lt h_word
            rw [hcast_pos] at hcast
            exact hcast
          have h2 : (piece.val : ℤ) ≤ (2 : ℤ) ^ width - 1 := by
            have hcast : (piece.val : ℤ) ≤ ((2 ^ width - 1 : ℕ) : ℤ) := by
              exact_mod_cast Nat.le_sub_one_of_lt h_piece
            rw [hcast_width] at hcast
            exact hcast
          apply Int.add_le_add h1
          apply Int.mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 ^ (width + pos) - 1 := by ring
      _ < 2 ^ 64 := by
          have : (2 : Int) ^ (width + pos) ≤ 2 ^ 64 := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
          have h_pos : (0 : Int) < 2 ^ (64 : ℕ) := by positivity
          omega
  /- Step 4: bridge through BitVec. -/
  have h_bv_and : (BitVec.ofNat 64 word.val) &&&
      (BitVec.ofNat 64 (piece.val * 2 ^ pos)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
               Nat.mod_eq_of_lt h_word64, Nat.mod_eq_of_lt h_shift64]
    exact h_and
  have key := (BitVec.add_eq_or_of_and_eq_zero _ _ h_bv_and).symm
  have h3 := congrArg BitVec.toNat key
  simp only [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt h_word64, Nat.mod_eq_of_lt h_shift64] at h3
  rw [h3]
  exact Nat.mod_eq_of_lt h_sum64

/-! ## Bridge: scalar ops (AND/+rounding/shr/AND mask) compute `dcVal`

This is the core arithmetic fact for the inner loop: the Rust chain
`((x &&& QMASK) + rounding) % 2^16 / 2^shift &&& mask` equals
`dcVal sl x`.  Proved by reducing to `implDcNat`/`specDcComputable` via
`dc_nat_eq` (chunked native_decide). -/

private theorem dc_extraction_val (sl : SecurityLevel) (m_elem : Std.U16)
    (qmask mask rounding : Std.U16) (shift : Std.Usize)
    (h_qmask : qmask = qmaskU16 sl)
    (h_mask : mask.val = 2 ^ B sl - 1)
    (h_rounding : rounding.val = 2 ^ (D sl - B sl - 1))
    (h_shift : shift.val = D sl - B sl) :
    (((m_elem &&& qmask).val + rounding.val) % 2 ^ 16 / 2 ^ shift.val) &&& mask.val =
      dcVal sl m_elem := by
  have hq : qmask.val = 2 ^ D sl - 1 := by
    subst h_qmask; cases sl <;> decide
  simp only [Std.UScalar.val_and, hq, h_rounding, h_shift, h_mask]
  change implDcNat sl m_elem.val = dcVal sl m_elem
  have h_lt : m_elem.val < 2 ^ 16 := by
    have h := m_elem.hmax
    have : Std.U16.size = 2 ^ 16 := by native_decide
    omega
  rw [dc_nat_eq sl m_elem.val h_lt]
  exact (dcVal_eq_specDcComputable sl m_elem).symm

/-! ## `testBit` decomposition of `decode_wordVal`

`decode_wordVal` packs `count` non-overlapping `B`-bit values into a `ℕ`.
This lemma states that bit `j*B+k` of the packed word equals bit `k` of
the `j`th packed cell. -/

/-- Bit decomposition of `decode_wordVal` — strict form (`[]'` with bound). -/
private theorem decode_wordVal_testBit (sl : SecurityLevel)
    (m : Slice Std.U16) (base count k : ℕ) (j : ℕ)
    (hj : j < count) (hk : k < B sl)
    (hn : count * B sl ≤ 64)
    (h_bound : base + count ≤ m.val.length) :
    Nat.testBit (decode_wordVal sl m base count h_bound) (j * B sl + k) =
      Nat.testBit (dcVal sl (m.val[base + j]'(by omega))) k := by
  induction count with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    rw [decode_wordVal_succ]
    rw [Nat.add_comm, Nat.mul_comm]
    rw [Nat.testBit_two_pow_mul_add _ (decode_wordVal_lt sl m base n (by omega))]
    by_cases hjn : j < n
    · have hB_pos : 0 < B sl := by cases sl <;> decide
      have hstep : (j + 1) * B sl ≤ n * B sl :=
        Nat.mul_le_mul_right _ hjn
      have hlt : j * B sl + k < n * B sl := by
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      simp only [hlt, ↓reduceIte]
      exact ih hjn (by
        have hmul : n * B sl ≤ (n + 1) * B sl :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega) (by omega)
    · have hjeq : j = n := by omega
      have hB_pos : 0 < B sl := by cases sl <;> decide
      have hge : ¬ (j * B sl + k < n * B sl) := by
        subst hjeq; omega
      simp only [hge, ↓reduceIte]
      congr 1
      · subst hjeq; congr 1
      · subst hjeq; omega

/-! ## Bridge: `Decode_getElem`

Characterises the `Decode` spec function via a single-position equation:
at the flat index `(I * nbar + J) * B sl + K` (with `I, J < nbar`,
`K < B sl`), `Decode sl C` returns `(dc sl C[I][J]).testBit K`.

Proved by triple `List.foldl` induction over the `attach`-ed range lists,
using `FoldlHelpers.foldl_set_distinct_extract` as the single-cell
extractor.  The middle and outer levels are specialised to `Decode`'s body
shape (cannot factor through a `v_at : ℕ → ℕ → Bool` because the body
`(dc sl C[i][j]).testBit k` needs the subtype-membership bound to access
`C[i]` and `C[i][j]`).

These helpers are FrodoKEM-specific (parameterised over `i0`, `C`) and
private to this file. -/

/-- Position bound used throughout: `(I * nbar + J) * B sl + K < B sl * nbar * nbar`. -/
private theorem decode_pos_bound (sl : SecurityLevel) (i j k : ℕ)
    (hi : i < nbar) (hj : j < nbar) (hk : k < B sl) :
    (i * nbar + j) * B sl + k < B sl * nbar * nbar := by
  have h1 : (i + 1) * nbar ≤ nbar * nbar := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : (i * nbar + j + 1) * B sl ≤ nbar * nbar * B sl :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  have h_eq : B sl * nbar * nbar = nbar * nbar * B sl := by ring
  omega

/-- Inclusive variant: `(I * nbar + J) * B sl + B sl ≤ B sl * nbar * nbar`. -/
private theorem decode_pos_bound_le (sl : SecurityLevel) (i j : ℕ)
    (hi : i < nbar) (hj : j < nbar) :
    (i * nbar + j) * B sl + B sl ≤ B sl * nbar * nbar := by
  have h1 : (i + 1) * nbar ≤ nbar * nbar := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : (i * nbar + j + 1) * B sl ≤ nbar * nbar * B sl :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  have h_eq : B sl * nbar * nbar = nbar * nbar * B sl := by ring
  omega

/-- Innermost foldl extract: at position `base + K` in the range `[base, base + D)`,
the foldl returns `v_at K`. -/
private theorem decode_inner_get
    {M : ℕ} (base D : ℕ) (h_bd : base + D ≤ M) (v_at : ℕ → Bool) (init : Vector Bool M)
    (K : ℕ) (hK : K < D) :
    ((List.range' 0 D).attach.foldl
      (fun (b : Vector Bool M) (k : {k // k ∈ List.range' 0 D}) =>
        b.set (base + k.val) (v_at k.val) (by
          have := List.mem_range'_1.mp k.property; omega)) init)[base + K]'(by omega)
      = v_at K := by
  have h_bd' : ∀ i ∈ List.range' 0 D, base + i < M := by
    intro i hi; have := List.mem_range'_1.mp hi; omega
  have h_inj : ∀ i ∈ List.range' 0 D, ∀ j ∈ List.range' 0 D,
                  base + i = base + j → i = j := fun _ _ _ _ h => by omega
  have h_nd : (List.range' 0 D).Nodup := List.nodup_range'
  have key := FoldlHelpers.foldl_set_distinct_extract (List.range' 0 D)
                (fun k => base + k) h_bd' h_inj h_nd v_at init (base + K) (by omega)
  rw [key]
  have h_ex : ∃ i ∈ List.range' 0 D, base + i = base + K :=
    ⟨K, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩
  rw [dif_pos h_ex, show h_ex.choose = K by have := h_ex.choose_spec; omega]

/-- Innermost foldl frame: at position `p` outside `[base, base + D)`,
the foldl leaves `init[p]` unchanged. -/
private theorem decode_inner_frame
    {M : ℕ} (base D : ℕ) (h_bd : base + D ≤ M) (v_at : ℕ → Bool) (init : Vector Bool M)
    (p : ℕ) (hp : p < M) (h_out : p < base ∨ base + D ≤ p) :
    ((List.range' 0 D).attach.foldl
      (fun (b : Vector Bool M) (k : {k // k ∈ List.range' 0 D}) =>
        b.set (base + k.val) (v_at k.val) (by
          have := List.mem_range'_1.mp k.property; omega)) init)[p]'hp = init[p]'hp := by
  have h_bd' : ∀ i ∈ List.range' 0 D, base + i < M := by
    intro i hi; have := List.mem_range'_1.mp hi; omega
  have h_inj : ∀ i ∈ List.range' 0 D, ∀ j ∈ List.range' 0 D,
                  base + i = base + j → i = j := fun _ _ _ _ h => by omega
  have h_nd : (List.range' 0 D).Nodup := List.nodup_range'
  have key := FoldlHelpers.foldl_set_distinct_extract (List.range' 0 D)
                (fun k => base + k) h_bd' h_inj h_nd v_at init p hp
  rw [key]
  have h_no : ¬ ∃ i ∈ List.range' 0 D, base + i = p := by
    rintro ⟨i, hi, heq⟩; have := List.mem_range'_1.mp hi
    rcases h_out with h | h <;> omega
  rw [dif_neg h_no]

/-- Middle-level frame: at position `P` disjoint from every `(i0*nbar+j)*B sl` block
for `j ∈ jjs`, the middle foldl leaves `init[P]` unchanged. -/
private theorem decode_middle_tail_frame
    (sl : SecurityLevel) (C : MatrixQ nbar nbar (q sl))
    (i0 : ℕ) (h_i0 : i0 < nbar)
    (P : ℕ) (hP : P < B sl * nbar * nbar)
    (jjs : List ℕ) (h_bd_jjs : ∀ j ∈ jjs, j < nbar)
    (h_out : ∀ j ∈ jjs, P < (i0*nbar+j)*B sl ∨ (i0*nbar+j)*B sl + B sl ≤ P)
    (init : Vector Bool (B sl * nbar * nbar)) :
    (jjs.attach.foldl
      (fun (b : Vector Bool (B sl * nbar * nbar)) (j : {j // j ∈ jjs}) =>
        (List.range' 0 (B sl)).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (k : {k // k ∈ List.range' 0 (B sl)}) =>
            b'.set ((i0 * nbar + j.val) * B sl + k.val)
              ((dc sl ((C[i0]'h_i0)[j.val]'(h_bd_jjs j.val j.property))).testBit k.val) (by
                have hk := List.mem_range'_1.mp k.property
                exact decode_pos_bound sl i0 j.val k.val h_i0
                        (h_bd_jjs j.val j.property) (by omega))) b)
      init)[P]'hP = init[P]'hP := by
  induction jjs generalizing init with
  | nil => simp
  | cons jj0 jjs' ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_jj0_in : jj0 ∈ jj0 :: jjs' := List.mem_cons_self
    have h_bd_jjs' : ∀ j ∈ jjs', j < nbar :=
      fun j hj => h_bd_jjs j (List.mem_cons.mpr (Or.inr hj))
    have h_out_jjs' : ∀ j ∈ jjs', P < (i0*nbar+j)*B sl ∨ (i0*nbar+j)*B sl + B sl ≤ P :=
      fun j hj => h_out j (List.mem_cons.mpr (Or.inr hj))
    have h_bd_jj0 : jj0 < nbar := h_bd_jjs jj0 h_jj0_in
    have h_out_jj0 := h_out jj0 h_jj0_in
    have h_bd_base : (i0*nbar+jj0)*B sl + B sl ≤ B sl * nbar * nbar :=
      decode_pos_bound_le sl i0 jj0 h_i0 h_bd_jj0
    have h_head_frame :=
      decode_inner_frame ((i0*nbar+jj0)*B sl) (B sl) h_bd_base
        (fun k => (dc sl ((C[i0]'h_i0)[jj0]'h_bd_jj0)).testBit k)
        init P hP h_out_jj0
    have ih_app := ih h_bd_jjs' h_out_jjs'
        ((List.range' 0 (B sl)).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (k : {k // k ∈ List.range' 0 (B sl)}) =>
            b'.set ((i0 * nbar + jj0) * B sl + k.val)
              ((dc sl ((C[i0]'h_i0)[jj0]'h_bd_jj0)).testBit k.val) (by
                have hk := List.mem_range'_1.mp k.property
                exact decode_pos_bound sl i0 jj0 k.val h_i0 h_bd_jj0 (by omega))) init)
    exact ih_app.trans h_head_frame

/-- Middle-level extract: at position `(i0*nbar+J)*B sl + K` with `J ∈ L`,
the middle foldl returns `(dc sl C[i0][J]).testBit K`. -/
private theorem decode_middle_get
    (sl : SecurityLevel) (C : MatrixQ nbar nbar (q sl))
    (i0 : ℕ) (h_i0 : i0 < nbar)
    (L : List ℕ) (h_bd_L : ∀ j ∈ L, j < nbar) (h_nd : L.Nodup)
    (init : Vector Bool (B sl * nbar * nbar))
    (J K : ℕ) (h_J_in : J ∈ L) (hK : K < B sl) :
    (L.attach.foldl
      (fun (b : Vector Bool (B sl * nbar * nbar)) (j : {j // j ∈ L}) =>
        (List.range' 0 (B sl)).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (k : {k // k ∈ List.range' 0 (B sl)}) =>
            b'.set ((i0 * nbar + j.val) * B sl + k.val)
              ((dc sl ((C[i0]'h_i0)[j.val]'(h_bd_L j.val j.property))).testBit k.val) (by
                have hk := List.mem_range'_1.mp k.property
                exact decode_pos_bound sl i0 j.val k.val h_i0
                        (h_bd_L j.val j.property) (by omega))) b)
      init)[(i0 * nbar + J) * B sl + K]'(decode_pos_bound sl i0 J K h_i0
                                              (h_bd_L J h_J_in) hK)
      = (dc sl ((C[i0]'h_i0)[J]'(h_bd_L J h_J_in))).testBit K := by
  induction L generalizing init with
  | nil => exact absurd h_J_in List.not_mem_nil
  | cons j0 js ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_j0_in : j0 ∈ j0 :: js := List.mem_cons_self
    have h_bd_js : ∀ j ∈ js, j < nbar :=
      fun j hj => h_bd_L j (List.mem_cons.mpr (Or.inr hj))
    have h_nd_js : js.Nodup := h_nd.of_cons
    have h_j0_notin : j0 ∉ js := (List.nodup_cons.mp h_nd).1
    have h_bd_j0 : j0 < nbar := h_bd_L j0 h_j0_in
    by_cases h_J_eq : J = j0
    · have h_eq_sym : j0 = J := h_J_eq.symm
      subst h_eq_sym
      have h_bd_base : (i0*nbar+j0)*B sl + B sl ≤ B sl * nbar * nbar :=
        decode_pos_bound_le sl i0 j0 h_i0 h_bd_j0
      have h_head_get := decode_inner_get ((i0 * nbar + j0) * B sl) (B sl) h_bd_base
        (fun k => (dc sl ((C[i0]'h_i0)[j0]'h_bd_j0)).testBit k) init K hK
      have h_out_tail : ∀ j ∈ js,
          (i0*nbar+j0)*B sl + K < (i0*nbar+j)*B sl ∨
          (i0*nbar+j)*B sl + B sl ≤ (i0*nbar+j0)*B sl + K := by
        intro j hj
        have h_j_lt : j < nbar := h_bd_js j hj
        have h_j_ne : j ≠ j0 := fun heq => h_j0_notin (heq ▸ hj)
        rcases Nat.lt_or_gt_of_ne h_j_ne with hlt | hgt
        · right
          have : (i0*nbar+j+1) * B sl ≤ (i0*nbar+j0) * B sl :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · left
          have : (i0*nbar+j0+1) * B sl ≤ (i0*nbar+j) * B sl :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h_pos_lt : (i0*nbar+j0)*B sl + K < B sl * nbar * nbar :=
        decode_pos_bound sl i0 j0 K h_i0 h_bd_j0 hK
      have h_tail_app := decode_middle_tail_frame sl C i0 h_i0
        ((i0*nbar+j0)*B sl + K) h_pos_lt js h_bd_js h_out_tail
        ((List.range' 0 (B sl)).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (k : {k // k ∈ List.range' 0 (B sl)}) =>
            b'.set ((i0 * nbar + j0) * B sl + k.val)
              ((dc sl ((C[i0]'h_i0)[j0]'h_bd_j0)).testBit k.val) (by
                have hk := List.mem_range'_1.mp k.property
                exact decode_pos_bound sl i0 j0 k.val h_i0 h_bd_j0 (by omega))) init)
      exact h_tail_app.trans h_head_get
    · have h_J_in_js : J ∈ js := by
        cases h_J_in with
        | head => exact absurd rfl h_J_eq
        | tail _ h => exact h
      exact ih h_bd_js h_nd_js
        ((List.range' 0 (B sl)).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (k : {k // k ∈ List.range' 0 (B sl)}) =>
            b'.set ((i0 * nbar + j0) * B sl + k.val)
              ((dc sl ((C[i0]'h_i0)[j0]'h_bd_j0)).testBit k.val) (by
                have hk := List.mem_range'_1.mp k.property
                exact decode_pos_bound sl i0 j0 k.val h_i0 h_bd_j0 (by omega))) init)
        h_J_in_js

/-- Middle-level full-block frame: range `[0, nbar)`, position `P` outside the
whole `[i0*nbar*B, (i0+1)*nbar*B)` block. -/
private theorem decode_middle_frame_block
    (sl : SecurityLevel) (C : MatrixQ nbar nbar (q sl))
    (i0 : ℕ) (h_i0 : i0 < nbar)
    (P : ℕ) (hP : P < B sl * nbar * nbar)
    (h_out_block : P < i0 * nbar * B sl ∨ (i0 + 1) * nbar * B sl ≤ P)
    (init : Vector Bool (B sl * nbar * nbar)) :
    ((List.range' 0 nbar).attach.foldl
      (fun (b : Vector Bool (B sl * nbar * nbar))
           (j : {j // j ∈ List.range' 0 nbar}) =>
        (List.range' 0 (B sl)).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (k : {k // k ∈ List.range' 0 (B sl)}) =>
            b'.set ((i0 * nbar + j.val) * B sl + k.val)
              ((dc sl ((C[i0]'h_i0)[j.val]'(by
                have := List.mem_range'_1.mp j.property; omega))).testBit k.val) (by
                have hk := List.mem_range'_1.mp k.property
                have hj := List.mem_range'_1.mp j.property
                exact decode_pos_bound sl i0 j.val k.val h_i0 (by omega) (by omega))) b)
      init)[P]'hP = init[P]'hP := by
  apply decode_middle_tail_frame sl C i0 h_i0 P hP (List.range' 0 nbar)
    (fun j hj => by have := List.mem_range'_1.mp hj; omega)
  intro j hj
  have hj_lt : j < nbar := by have := List.mem_range'_1.mp hj; omega
  have h_block_lo : i0 * nbar * B sl ≤ (i0*nbar+j) * B sl := by
    have : i0 * nbar ≤ i0 * nbar + j := by omega
    exact Nat.mul_le_mul_right _ this
  have h_block_hi : (i0*nbar+j+1) * B sl ≤ (i0+1) * nbar * B sl := by
    have : i0*nbar + j + 1 ≤ (i0+1) * nbar := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.mul_le_mul_right _ this
  rw [Nat.add_mul, Nat.one_mul] at h_block_hi
  rcases h_out_block with h | h
  · left; omega
  · right; omega

/-- Outer-level frame: at position `P` outside every `[i*nbar*B, (i+1)*nbar*B)` block
for `i ∈ iis`, the outer foldl leaves `init[P]` unchanged. -/
private theorem decode_outer_tail_frame
    (sl : SecurityLevel) (C : MatrixQ nbar nbar (q sl))
    (P : ℕ) (hP : P < B sl * nbar * nbar)
    (iis : List ℕ) (h_bd_iis : ∀ i ∈ iis, i < nbar)
    (h_out : ∀ i ∈ iis, P < i * nbar * B sl ∨ (i + 1) * nbar * B sl ≤ P)
    (init : Vector Bool (B sl * nbar * nbar)) :
    (iis.attach.foldl
      (fun (b : Vector Bool (B sl * nbar * nbar)) (i : {i // i ∈ iis}) =>
        (List.range' 0 nbar).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (j : {j // j ∈ List.range' 0 nbar}) =>
            (List.range' 0 (B sl)).attach.foldl
              (fun (b'' : Vector Bool (B sl * nbar * nbar))
                   (k : {k // k ∈ List.range' 0 (B sl)}) =>
                b''.set ((i.val * nbar + j.val) * B sl + k.val)
                  ((dc sl ((C[i.val]'(h_bd_iis i.val i.property))[j.val]'(by
                    have := List.mem_range'_1.mp j.property; omega))).testBit k.val) (by
                    have hk := List.mem_range'_1.mp k.property
                    have hj := List.mem_range'_1.mp j.property
                    exact decode_pos_bound sl i.val j.val k.val
                            (h_bd_iis i.val i.property) (by omega) (by omega))) b') b)
      init)[P]'hP = init[P]'hP := by
  induction iis generalizing init with
  | nil => simp
  | cons i0 iis' ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_i0_in : i0 ∈ i0 :: iis' := List.mem_cons_self
    have h_bd_iis' : ∀ i ∈ iis', i < nbar :=
      fun i hi => h_bd_iis i (List.mem_cons.mpr (Or.inr hi))
    have h_out_iis' : ∀ i ∈ iis', P < i * nbar * B sl ∨ (i + 1) * nbar * B sl ≤ P :=
      fun i hi => h_out i (List.mem_cons.mpr (Or.inr hi))
    have h_bd_i0 : i0 < nbar := h_bd_iis i0 h_i0_in
    have h_out_i0 := h_out i0 h_i0_in
    have h_head_frame := decode_middle_frame_block sl C i0 h_bd_i0 P hP h_out_i0 init
    have ih_app := ih h_bd_iis' h_out_iis'
      ((List.range' 0 nbar).attach.foldl
        (fun (b' : Vector Bool (B sl * nbar * nbar))
             (j : {j // j ∈ List.range' 0 nbar}) =>
          (List.range' 0 (B sl)).attach.foldl
            (fun (b'' : Vector Bool (B sl * nbar * nbar))
                 (k : {k // k ∈ List.range' 0 (B sl)}) =>
              b''.set ((i0 * nbar + j.val) * B sl + k.val)
                ((dc sl ((C[i0]'h_bd_i0)[j.val]'(by
                  have := List.mem_range'_1.mp j.property; omega))).testBit k.val) (by
                  have hk := List.mem_range'_1.mp k.property
                  have hj := List.mem_range'_1.mp j.property
                  exact decode_pos_bound sl i0 j.val k.val h_bd_i0
                          (by omega) (by omega))) b') init)
    exact ih_app.trans h_head_frame

/-- Outer-level extract: at position `(I*nbar+J)*B sl + K` with `I ∈ L`,
the outer foldl returns `(dc sl C[I][J]).testBit K`. -/
private theorem decode_outer_get
    (sl : SecurityLevel) (C : MatrixQ nbar nbar (q sl))
    (L : List ℕ) (h_bd_L : ∀ i ∈ L, i < nbar) (h_nd : L.Nodup)
    (init : Vector Bool (B sl * nbar * nbar))
    (I J K : ℕ) (h_I_in : I ∈ L) (hJ : J < nbar) (hK : K < B sl) :
    (L.attach.foldl
      (fun (b : Vector Bool (B sl * nbar * nbar)) (i : {i // i ∈ L}) =>
        (List.range' 0 nbar).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (j : {j // j ∈ List.range' 0 nbar}) =>
            (List.range' 0 (B sl)).attach.foldl
              (fun (b'' : Vector Bool (B sl * nbar * nbar))
                   (k : {k // k ∈ List.range' 0 (B sl)}) =>
                b''.set ((i.val * nbar + j.val) * B sl + k.val)
                  ((dc sl ((C[i.val]'(h_bd_L i.val i.property))[j.val]'(by
                    have := List.mem_range'_1.mp j.property; omega))).testBit k.val) (by
                    have hk := List.mem_range'_1.mp k.property
                    have hj := List.mem_range'_1.mp j.property
                    exact decode_pos_bound sl i.val j.val k.val
                            (h_bd_L i.val i.property) (by omega) (by omega))) b') b)
      init)[(I * nbar + J) * B sl + K]'(decode_pos_bound sl I J K
                                          (h_bd_L I h_I_in) hJ hK)
      = (dc sl ((C[I]'(h_bd_L I h_I_in))[J]'hJ)).testBit K := by
  induction L generalizing init with
  | nil => exact absurd h_I_in List.not_mem_nil
  | cons i0 iis ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_i0_in : i0 ∈ i0 :: iis := List.mem_cons_self
    have h_bd_iis : ∀ i ∈ iis, i < nbar :=
      fun i hi => h_bd_L i (List.mem_cons.mpr (Or.inr hi))
    have h_nd_iis : iis.Nodup := h_nd.of_cons
    have h_i0_notin : i0 ∉ iis := (List.nodup_cons.mp h_nd).1
    have h_bd_i0 : i0 < nbar := h_bd_L i0 h_i0_in
    by_cases h_I_eq : I = i0
    · have h_eq_sym : i0 = I := h_I_eq.symm
      subst h_eq_sym
      have h_head_get := decode_middle_get sl C i0 h_bd_i0 (List.range' 0 nbar)
        (fun j hj => by have := List.mem_range'_1.mp hj; omega)
        List.nodup_range' init J K
        (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩) hK
      have h_pos_lt : (i0*nbar+J)*B sl + K < B sl * nbar * nbar :=
        decode_pos_bound sl i0 J K h_bd_i0 hJ hK
      have h_out_tail : ∀ i ∈ iis,
          (i0*nbar+J)*B sl + K < i * nbar * B sl ∨
          (i+1) * nbar * B sl ≤ (i0*nbar+J)*B sl + K := by
        intro i hi
        have hi_lt : i < nbar := h_bd_iis i hi
        have h_i_ne : i ≠ i0 := fun heq => h_i0_notin (heq ▸ hi)
        rcases Nat.lt_or_gt_of_ne h_i_ne with hlt | hgt
        · right
          have h1 : (i+1) * nbar ≤ i0 * nbar := Nat.mul_le_mul_right _ (by omega)
          have h2 : (i+1) * nbar * B sl ≤ i0 * nbar * B sl :=
            Nat.mul_le_mul_right _ h1
          have h3 : i0 * nbar * B sl ≤ (i0*nbar+J)*B sl + K := by
            have : i0 * nbar ≤ i0 * nbar + J := by omega
            have := Nat.mul_le_mul_right (B sl) this
            omega
          omega
        · left
          have h1 : (i0+1) * nbar ≤ i * nbar := Nat.mul_le_mul_right _ (by omega)
          have h2 : (i0+1) * nbar * B sl ≤ i * nbar * B sl :=
            Nat.mul_le_mul_right _ h1
          have h3 : (i0*nbar+J)*B sl + K < (i0+1) * nbar * B sl := by
            have h4 : (i0*nbar+J+1) * B sl ≤ (i0+1) * nbar * B sl := by
              have : i0*nbar + J + 1 ≤ (i0+1) * nbar := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              exact Nat.mul_le_mul_right _ this
            rw [Nat.add_mul, Nat.one_mul] at h4
            omega
          omega
      have h_tail_app := decode_outer_tail_frame sl C
        ((i0*nbar+J)*B sl + K) h_pos_lt iis h_bd_iis h_out_tail
        ((List.range' 0 nbar).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (j : {j // j ∈ List.range' 0 nbar}) =>
            (List.range' 0 (B sl)).attach.foldl
              (fun (b'' : Vector Bool (B sl * nbar * nbar))
                   (k : {k // k ∈ List.range' 0 (B sl)}) =>
                b''.set ((i0 * nbar + j.val) * B sl + k.val)
                  ((dc sl ((C[i0]'h_bd_i0)[j.val]'(by
                    have := List.mem_range'_1.mp j.property; omega))).testBit k.val) (by
                    have hk := List.mem_range'_1.mp k.property
                    have hj := List.mem_range'_1.mp j.property
                    exact decode_pos_bound sl i0 j.val k.val h_bd_i0
                            (by omega) (by omega))) b') init)
      exact h_tail_app.trans h_head_get
    · have h_I_in_iis : I ∈ iis := by
        cases h_I_in with
        | head => exact absurd rfl h_I_eq
        | tail _ h => exact h
      exact ih h_bd_iis h_nd_iis
        ((List.range' 0 nbar).attach.foldl
          (fun (b' : Vector Bool (B sl * nbar * nbar))
               (j : {j // j ∈ List.range' 0 nbar}) =>
            (List.range' 0 (B sl)).attach.foldl
              (fun (b'' : Vector Bool (B sl * nbar * nbar))
                   (k : {k // k ∈ List.range' 0 (B sl)}) =>
                b''.set ((i0 * nbar + j.val) * B sl + k.val)
                  ((dc sl ((C[i0]'h_bd_i0)[j.val]'(by
                    have := List.mem_range'_1.mp j.property; omega))).testBit k.val) (by
                    have hk := List.mem_range'_1.mp k.property
                    have hj := List.mem_range'_1.mp j.property
                    exact decode_pos_bound sl i0 j.val k.val h_bd_i0
                            (by omega) (by omega))) b') init)
        h_I_in_iis

/-- **Bridge**: `Decode sl C` at flat index `(I*nbar+J)*B sl + K` returns
`(dc sl C[I][J]).testBit K`. -/
theorem Decode_getElem (sl : SecurityLevel) (C : MatrixQ nbar nbar (q sl))
    (I J K : ℕ) (hI : I < nbar) (hJ : J < nbar) (hK : K < B sl) :
    (Decode sl C)[(I * nbar + J) * B sl + K]'(decode_pos_bound sl I J K hI hJ hK)
      = (dc sl ((C[I]'hI)[J]'hJ)).testBit K := by
  unfold Decode
  simp only [_root_.Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
    bind_pure, pure_bind, List.forIn'_pure_yield_eq_foldl,
    Nat.div_one, tsub_zero, add_tsub_cancel_right]
  simp only [pure]
  have h_bd_L : ∀ i ∈ List.range' 0 nbar, i < nbar := by
    intro i hi; have := List.mem_range'_1.mp hi; omega
  have h_I_in : I ∈ List.range' 0 nbar :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  have key := decode_outer_get sl C (List.range' 0 nbar) h_bd_L List.nodup_range'
    (Vector.replicate (B sl * nbar * nbar) (false : Bool)) I J K h_I_in hJ hK
  convert key using 2; try rfl

/-- `dcVal sl m[pos]` equals the spec-side `dc` applied to the corresponding
matrix entry of `toMatrixQ (sliceToMatrixU16 m hm)`. -/
private theorem dcVal_eq_spec_dc (sl : SecurityLevel)
    (m : Slice Std.U16) (hm : m.length = nbar * nbar)
    (pos : ℕ) (h_pos : pos < nbar * nbar) :
    dcVal sl (m.val[pos]'(by show pos < m.val.length; rw [show m.val.length = m.length from rfl, hm]; exact h_pos)) =
      dc sl (((toMatrixQ sl (sliceToMatrixU16 m hm))[pos / nbar]'(by
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h_pos)))[pos % nbar]'(by
                exact Nat.mod_lt _ (by decide))) := by
  unfold dcVal
  have h_div : pos / nbar < nbar := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h_pos)
  have h_mod : pos % nbar < nbar := Nat.mod_lt _ (by decide)
  have h_recombine : pos / nbar * nbar + pos % nbar = pos := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [toMatrixQ_getElem sl _ (pos / nbar) (pos % nbar) h_div h_mod]
  rw [sliceToMatrixU16_getElem m hm (pos / nbar * nbar + pos % nbar)
        (by rw [h_recombine]; exact h_pos)]
  congr 2
  congr 1
  exact h_recombine.symm

/-- `Decode sl C` at flat bit index `idx` is `(dcVal sl m[idx / B sl]).testBit (idx % B sl)`,
where `C = toMatrixQ sl (sliceToMatrixU16 m hm)`.  Composes `Decode_getElem` with
`dcVal_eq_spec_dc`. -/
private theorem decode_bit_eq_dcVal_testBit (sl : SecurityLevel)
    (m : Slice Std.U16) (hm : m.length = nbar * nbar) (idx : ℕ)
    (h_idx : idx < B sl * nbar * nbar) :
    ((Decode sl (toMatrixQ sl (sliceToMatrixU16 m hm)))[idx]'h_idx) =
      Nat.testBit (dcVal sl (m.val[idx / B sl]'(by
        show idx / B sl < m.val.length
        rw [show m.val.length = m.length from rfl, hm]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.mul_assoc]; exact h_idx))) (idx % B sl) := by
  have hB_pos : 0 < B sl := by cases sl <;> decide
  have h_idx_assoc : idx < B sl * (nbar * nbar) := by
    rw [← Nat.mul_assoc]; exact h_idx
  have h_pos_lt : idx / B sl < nbar * nbar :=
    Nat.div_lt_of_lt_mul h_idx_assoc
  have h_I : idx / B sl / nbar < nbar :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h_pos_lt)
  have h_J : idx / B sl % nbar < nbar := Nat.mod_lt _ (by decide)
  have h_K : idx % B sl < B sl := Nat.mod_lt _ hB_pos
  have h_recombine_pos : idx / B sl / nbar * nbar + idx / B sl % nbar = idx / B sl := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have h_recombine : (idx / B sl / nbar * nbar + idx / B sl % nbar) * B sl + idx % B sl = idx := by
    rw [h_recombine_pos, Nat.mul_comm]; exact Nat.div_add_mod _ _
  have key := Decode_getElem sl (toMatrixQ sl (sliceToMatrixU16 m hm))
    (idx / B sl / nbar) (idx / B sl % nbar) (idx % B sl) h_I h_J h_K
  -- Restate goal index via h_recombine, then close with key + dcVal_eq_spec_dc.
  -- Use `convert` to handle the dependent index/bound pair.
  have hgoal : ((Decode sl (toMatrixQ sl (sliceToMatrixU16 m hm)))[(idx / B sl / nbar * nbar +
                  idx / B sl % nbar) * B sl + idx % B sl]'(by rw [h_recombine]; exact h_idx)) =
      Nat.testBit (dcVal sl (m.val[idx / B sl]'(by
          show idx / B sl < m.val.length
          rw [show m.val.length = m.length from rfl, hm]; exact h_pos_lt))) (idx % B sl) := by
    rw [key]
    congr 1
    rw [dcVal_eq_spec_dc sl m hm (idx / B sl) h_pos_lt]
  -- Now adapt hgoal to the actual goal (different idx forms).
  convert hgoal using 2
  exact h_recombine.symm

/- ## Inner loop (`frodo_decode_loop0_loop0`) — termination + overflow safety

The inner loop reads `m[i+j]` for `j ∈ [iter.start, iter.«end»)`, packs the
`b`-bit-decoded values into the accumulator `word` (returned), and does NOT
mutate any slice.  Its only proof obligation is that no arithmetic step
overflows (cell index `i + j ≤ Usize.max`, shift count `b * j < 64`).  We
package this as a True-post spec with the necessary preconditions. -/

/-- **Spec for `frodo_decode_loop0_loop0`** — termination + overflow-safe. -/
@[step]
theorem frodo_decode_loop0_loop0.spec
    (p : Spec.FrodoKEM.Params)
    (iter : core.ops.range.Range Std.Usize) (m : Slice Std.U16)
    (b : Std.Usize) (mask : Std.U16) (rounding : Std.U16)
    (shift : Std.Usize) (i : Std.Usize) (word : Std.U64)
    (h_idx : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j < m.length)
    (h_ovf : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j ≤ Std.Usize.max)
    (h_shift : shift.val < 16)
    (h_b_pos : 0 < b.val) (h_b_end : b.val * iter.«end».val ≤ 64) :
    frodokem.frodo_decode_loop0_loop0 p.Inst iter m b mask rounding shift i word
      ⦃ (_ : Std.U64) => True ⦄ := by
  unfold frodokem.frodo_decode_loop0_loop0
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _j, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_curr_idx := h_idx iter.start.val (le_refl _) h
    have h_curr_ovf := h_ovf iter.start.val (le_refl _) h
    have h_b_mul_lt : b.val * iter.start.val < b.val * iter.«end».val :=
      Nat.mul_lt_mul_of_pos_left h h_b_pos
    step as ⟨ i1 ⟩
    step as ⟨ i2 ⟩
    step with Inst_QMASK.spec_val_p (p := p) as ⟨ i3, _ ⟩
    step as ⟨ x ⟩
    step as ⟨ i4 ⟩
    step as ⟨ i5 ⟩
    step as ⟨ extracted ⟩
    step as ⟨ i6 ⟩
    step as ⟨ i7 ⟩
    have h_i7_lt : i7.val < 64 := by
      have h_mul : b.val * iter.start.val < b.val * iter.«end».val :=
        Nat.mul_lt_mul_of_pos_left h h_b_pos
      have := h_b_end
      agrind
    step as ⟨ i8 ⟩
    step as ⟨ word1 ⟩
    apply frodo_decode_loop0_loop0.spec p
    · intro j' hj'_lo hj'_hi
      exact h_idx j' (by agrind) (by have := hend'; agrind)
    · intro j' hj'_lo hj'_hi
      exact h_ovf j' (by agrind) (by have := hend'; agrind)
    · exact h_shift
    · exact h_b_pos
    · have := hend'; agrind
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
termination_by iter.«end».val - iter.start.val
decreasing_by agrind

/-- **Strengthened spec for `frodo_decode_loop0_loop0`** — tracks the
word accumulator value.  After the inner loop runs from `iter.start` to
`iter.end`, the returned `word'` satisfies
`word'.val = decode_wordVal sl m i.val iter.end.val`.

All slice accesses use `m.val[idx]'(by …)`
with explicit bound hypotheses. -/
private theorem frodo_decode_loop0_loop0.spec_val
    (p : Spec.FrodoKEM.Params)
    (iter : core.ops.range.Range Std.Usize) (m : Slice Std.U16)
    (b : Std.Usize) (mask : Std.U16) (rounding : Std.U16)
    (shift : Std.Usize) (i : Std.Usize) (word : Std.U64)
    (h_start_le : iter.start.val ≤ iter.«end».val)
    (h_idx : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j < m.val.length)
    (h_ovf : ∀ j, iter.start.val ≤ j → j < iter.«end».val →
      i.val + j ≤ Std.Usize.max)
    (h_shift_lt : shift.val < 16)
    (h_b_pos : 0 < b.val)
    (h_b_end : b.val * iter.«end».val ≤ 64)
    (h_b_val : b.val = B p.sl)
    (h_mask_val : mask.val = 2 ^ B p.sl - 1)
    (h_rounding_val : rounding.val = 2 ^ (D p.sl - B p.sl - 1))
    (h_shift_val : shift.val = D p.sl - B p.sl)
    (h_i_base_bound : i.val + iter.start.val ≤ m.val.length)
    (h_word_inv : word.val = decode_wordVal p.sl m i.val iter.start.val
      h_i_base_bound) :
    frodokem.frodo_decode_loop0_loop0 p.Inst iter m b mask rounding shift i word
      ⦃ (word' : Std.U64) =>
          ∃ (h : i.val + iter.«end».val ≤ m.val.length),
            word'.val = decode_wordVal p.sl m i.val iter.«end».val h ⦄ := by
  unfold frodokem.frodo_decode_loop0_loop0
  by_cases h : iter.start.val < iter.«end».val
  · let* ⟨ _j, iter1, hsome, hstart', hend' ⟩ ← IteratorRange_next_some
    rw [hsome]; simp only []
    have h_curr_idx : i.val + iter.start.val < m.val.length :=
      h_idx iter.start.val (le_refl _) h
    have h_curr_ovf := h_ovf iter.start.val (le_refl _) h
    have h_b_mul_lt : b.val * iter.start.val < b.val * iter.«end».val :=
      Nat.mul_lt_mul_of_pos_left h h_b_pos
    have hB_pos : 0 < B p.sl := by rw [← h_b_val]; exact h_b_pos
    step as ⟨ i1, hi1 ⟩
    have h_i1_eq : i1.val = i.val + iter.start.val := by scalar_tac
    step as ⟨ i2, hi2 ⟩
    step with Inst_QMASK.spec_val_p (p := p) as ⟨ i3, hi3 ⟩
    step as ⟨ x, hx_and, _ ⟩
    step as ⟨ i4, hi4 ⟩
    step as ⟨ i5, hi5_shr, _ ⟩
    step as ⟨ extracted, hext_and, _ ⟩
    step as ⟨ i6, hi6 ⟩
    step as ⟨ i7, hi7 ⟩
    have h_i7_lt : i7.val < 64 := by
      have h_mul : b.val * iter.start.val < b.val * iter.«end».val :=
        Nat.mul_lt_mul_of_pos_left h h_b_pos
      have := h_b_end
      agrind
    step as ⟨ i8, hi8_shl, _ ⟩
    step as ⟨ word1, hw1_or, _ ⟩
    /- i2.val = (m.val[i.val + iter.start.val]'_).val (slice indexing) -/
    have h_i2_eq : i2.val = (m.val[i.val + iter.start.val]'h_curr_idx).val := by
      rw [hi2]
      have aux : ∀ (k : ℕ) (h : k < m.val.length) (hk : k = i.val + iter.start.val),
          (m.val[k]'h).val = (m.val[i.val + iter.start.val]'h_curr_idx).val := by
        intros k h hk; subst hk; rfl
      exact aux i1.val (by rw [h_i1_eq]; exact h_curr_idx) h_i1_eq
    /- i4.val = (x.val + rounding.val) % 2 ^ 16 (wrapping_add) -/
    have hi4_val : i4.val = (x.val + rounding.val) % 2 ^ 16 := by
      have heq := Std.UScalar.wrapping_add_val_eq x rounding
      simp only [Std.UScalar.size] at heq
      rw [hi4]; exact heq
    /- i5.val = i4.val / 2 ^ shift.val (logical shift right) -/
    have h_i5_div : i5.val = i4.val / 2 ^ shift.val := by
      rw [Nat.shiftRight_eq_div_pow] at hi5_shr; exact hi5_shr
    /- x.val = i2.val &&& i3.val (bitwise AND) -/
    have h_x_val : x.val = i2.val &&& i3.val := by
      rw [hx_and, Std.UScalar.val_and]
    /- extracted.val = i5.val &&& mask.val (final AND mask) -/
    have h_ext_eq : extracted.val = i5.val &&& mask.val := by
      rw [hext_and, Std.UScalar.val_and]
    /- extracted.val = dcVal p.sl (m.val[i.val + iter.start.val]'_) -/
    have h_extracted_eq : extracted.val =
        dcVal p.sl (m.val[i.val + iter.start.val]'h_curr_idx) := by
      rw [h_ext_eq, h_i5_div, hi4_val, h_x_val, hi3, h_i2_eq]
      have :
          ((m.val[i.val + iter.start.val]'h_curr_idx).val &&& (qmaskU16 p.sl).val) =
          ((m.val[i.val + iter.start.val]'h_curr_idx) &&& qmaskU16 p.sl).val := by
        rw [Std.UScalar.val_and]
      rw [this]
      exact dc_extraction_val p.sl (m.val[i.val + iter.start.val]'h_curr_idx)
        (qmaskU16 p.sl) mask rounding shift rfl h_mask_val h_rounding_val h_shift_val
    /- i6.val = extracted.val (U16 → U64 widening cast) -/
    have h_i6_val : i6.val = extracted.val := by
      have hcast := Std.UScalar.cast_val_eq (src_ty := .U16) .U64 extracted
      rw [hi6, hcast]
      apply Nat.mod_eq_of_lt
      exact Nat.lt_of_lt_of_le extracted.hmax (by decide)
    /- i7.val = b.val * iter.start.val = iter.start.val * B p.sl -/
    have h_shift_amt : i7.val = iter.start.val * B p.sl := by
      have : i7.val = b.val * iter.start.val := by scalar_tac
      rw [this, h_b_val]; ring
    /- extracted.val < 2 ^ B p.sl -/
    have h_dc_lt : extracted.val < 2 ^ B p.sl := by
      rw [h_extracted_eq]; exact dcVal_lt p.sl _
    /- i8.val = extracted.val * 2 ^ (iter.start.val * B p.sl) -/
    have h_i8_val : i8.val = extracted.val * 2 ^ (iter.start.val * B p.sl) := by
      rw [Nat.shiftLeft_eq] at hi8_shl
      rw [h_i6_val, h_shift_amt] at hi8_shl
      rw [hi8_shl]
      apply Nat.mod_eq_of_lt
      calc extracted.val * 2 ^ (iter.start.val * B p.sl)
          < 2 ^ B p.sl * 2 ^ (iter.start.val * B p.sl) :=
            Nat.mul_lt_mul_of_pos_right h_dc_lt (Nat.pos_of_ne_zero (by positivity))
        _ = 2 ^ (B p.sl + iter.start.val * B p.sl) := by rw [← Nat.pow_add]
        _ = 2 ^ ((iter.start.val + 1) * B p.sl) := by ring_nf
        _ ≤ 2 ^ 64 := by
            apply Nat.pow_le_pow_right (by norm_num)
            have := h_b_end; rw [← h_b_val]; agrind
        _ ≤ Std.U64.size := by
            have : Std.U64.size = 2 ^ 64 := by native_decide
            omega
    /- word.val < 2 ^ (iter.start.val * B p.sl) -/
    have h_word_lt : word.val < 2 ^ (iter.start.val * B p.sl) := by
      rw [h_word_inv]; exact decode_wordVal_lt p.sl m i.val iter.start.val _
    /- word1.val = word.val + extracted.val * 2 ^ (iter.start.val * B p.sl) -/
    have h_or_eq : word1.val =
        word.val + extracted.val * 2 ^ (iter.start.val * B p.sl) := by
      have hw1 : word1.val = (word ||| i8).val := by rw [hw1_or]
      have h_i6_lt : i6.val < 2 ^ B p.sl := by rw [h_i6_val]; exact h_dc_lt
      have h_i8_from_i6 : i8.val = i6.val * 2 ^ (iter.start.val * B p.sl) := by
        rw [h_i6_val]; exact h_i8_val
      rw [hw1, u64_or_shift_eq_add word i6 (iter.start.val * B p.sl) (B p.sl)
        h_word_lt h_i6_lt (by have := h_b_end; rw [← h_b_val]; agrind)
        i8 h_i8_from_i6, h_i6_val]
    /- New bound for recursive call: i.val + (iter.start.val + 1) ≤ m.val.length -/
    have h_succ_bound : i.val + (iter.start.val + 1) ≤ m.val.length := by
      have : i.val + iter.start.val < m.val.length := h_curr_idx
      omega
    /- word1.val = decode_wordVal _ _ _ (iter.start.val + 1) -/
    have h_word1_inv : word1.val =
        decode_wordVal p.sl m i.val (iter.start.val + 1) h_succ_bound := by
      rw [decode_wordVal_succ, h_or_eq, h_word_inv, h_extracted_eq]
    /- Recursive call setup -/
    have h_start_le' : iter1.start.val ≤ iter1.«end».val := by
      rw [hstart', hend']; omega
    have h_idx' : ∀ j', iter1.start.val ≤ j' → j' < iter1.«end».val →
        i.val + j' < m.val.length := by
      intro j' hj'_lo hj'_hi
      have hj' : iter.start.val ≤ j' := by rw [hstart'] at hj'_lo; omega
      have hj'h : j' < iter.«end».val := by rw [hend'] at hj'_hi; exact hj'_hi
      exact h_idx j' hj' hj'h
    have h_ovf' : ∀ j', iter1.start.val ≤ j' → j' < iter1.«end».val →
        i.val + j' ≤ Std.Usize.max := by
      intro j' hj'_lo hj'_hi
      have hj' : iter.start.val ≤ j' := by rw [hstart'] at hj'_lo; omega
      have hj'h : j' < iter.«end».val := by rw [hend'] at hj'_hi; exact hj'_hi
      exact h_ovf j' hj' hj'h
    have h_b_end' : b.val * iter1.«end».val ≤ 64 := by rw [hend']; exact h_b_end
    have h_i_base_bound' : i.val + iter1.start.val ≤ m.val.length := by
      rw [hstart']; exact h_succ_bound
    have h_word_inv' : word1.val =
        decode_wordVal p.sl m i.val iter1.start.val h_i_base_bound' := by
      have hstart_eq : iter1.start.val = iter.start.val + 1 := by rw [hstart']
      -- Use congrArg via Eq.mpr to handle dependent bound
      have : ∀ (k : ℕ) (h : i.val + k ≤ m.val.length) (hk : k = iter.start.val + 1),
          decode_wordVal p.sl m i.val k h =
          decode_wordVal p.sl m i.val (iter.start.val + 1) (hk ▸ h) := by
        intros k h hk; subst hk; rfl
      rw [this _ _ hstart_eq]
      exact h_word1_inv
    apply Std.WP.spec_mono
    · exact frodo_decode_loop0_loop0.spec_val p iter1 m b mask rounding shift i word1
        h_start_le' h_idx' h_ovf' h_shift_lt h_b_pos h_b_end'
        h_b_val h_mask_val h_rounding_val h_shift_val
        h_i_base_bound' h_word_inv'
    · intro word' ⟨hb', hw'⟩
      refine ⟨?_, ?_⟩
      · rw [← hend']; exact hb'
      · rw [hw']; congr 1; rw [hend']
  · step as ⟨ _o, _iter1, hnone, _ ⟩
    rw [hnone]; simp only [WP.spec_ok]
    refine ⟨?_, ?_⟩
    · -- i.val + iter.«end».val ≤ m.val.length
      have h_eq : iter.start.val = iter.«end».val := Nat.le_antisymm h_start_le (by agrind)
      rw [← h_eq]; exact h_i_base_bound
    · -- word.val = decode_wordVal _ _ _ _ _
      have h_eq : iter.start.val = iter.«end».val := Nat.le_antisymm h_start_le (by agrind)
      have aux : ∀ (k : ℕ) (h : i.val + k ≤ m.val.length) (hk : iter.start.val = k),
          decode_wordVal p.sl m i.val k h =
          decode_wordVal p.sl m i.val iter.start.val (hk ▸ h) := by
        intros k h hk; subst hk; rfl
      rw [aux _ _ h_eq]
      exact h_word_inv
termination_by iter.«end».val - iter.start.val
decreasing_by agrind


@[step]
theorem frodo_decode_loop0.spec
    (p : Spec.FrodoKEM.Params)
    (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (out : Slice Std.U8) (m : Slice Std.U16) (b : Std.Usize)
    (mask : Std.U16) (rounding : Std.U16) (shift : Std.Usize)
    (out_index : Std.Usize)
    (n : ℕ) (h_m_len : m.length = n) (h_n : n = nbar * nbar)
    (n_out : ℕ) (h_out_len_eq : out.length = n_out)
    (h_end : iter.iter.«end».val = n)
    (h_step : iter.step_by.val = 16)
    (h_shift : shift.val < 16)
    (h_b_pos : 0 < b.val) (h_2b_le_8 : 2 * b.val ≤ 8)
    (h_div : 16 ∣ (iter.iter.«end».val - iter.iter.start.val))
    (h_out_len : out_index.val + 2 * b.val *
                ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
                ≤ n_out)
    (h_out_ovf : out_index.val + 2 * b.val *
                ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
                ≤ Std.Usize.max)
    (h_start_le : iter.iter.start.val ≤ iter.iter.«end».val) :
    frodokem.frodo_decode_loop0 p.Inst iter out m b mask rounding shift out_index
      ⦃ (res : Slice Std.U8) => res.length = n_out ⦄ := by
  rw [frodokem.frodo_decode_loop0.eq_def]
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · have h_gap : iter.iter.«end».val - iter.iter.start.val ≥ 16 := by
      obtain ⟨k, hk⟩ := h_div; agrind
    have h_bound_some : iter.iter.start.val + 16 ≤ n := by agrind
    have h_remain :
        1 ≤ (iter.iter.«end».val - iter.iter.start.val + 15) / 16 := by
      agrind
    have h_2b_max : 2 * b.val ≤ Std.Usize.max := by agrind
    have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      rw [h_step]; agrind
    let* ⟨ _o, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [hsome]; simp only []
    /- Inner: word ← frodo_decode_loop0_loop0 with range [0, 16) at i = iter.start. -/
    have h_inner_idx : ∀ j, (0 : ℕ) ≤ j → j < 16 →
        iter.iter.start.val + j < m.length := by
      intro j _ hj_hi; rw [h_m_len]; agrind
    have h_inner_ovf : ∀ j, (0 : ℕ) ≤ j → j < 16 →
        iter.iter.start.val + j ≤ Std.Usize.max := by
      intro j _ hj_hi; agrind
    have h_inner_b_end : b.val * 16 ≤ 64 := by agrind
    step with frodo_decode_loop0_loop0.spec (p := p) as ⟨ word ⟩
    step as ⟨ bytes ⟩
    step as ⟨ i1, hi1 ⟩
    have h_mul_le :
        2 * b.val ≤ 2 * b.val *
          ((iter.iter.«end».val - iter.iter.start.val + 15) / 16) :=
      Nat.le_mul_of_pos_right _ (by agrind)
    step as ⟨ i2, hi2 ⟩
    step as ⟨ ret_arr, idx_back, _h_view, h_ret_len, h_back_eq ⟩
    step as ⟨ s1, _, hs1_len ⟩
    have h_copy_len : ret_arr.length = s1.length := by
      rw [h_ret_len, hs1_len, hi1]; agrind
    step as ⟨ s2 ⟩
    step as ⟨ out_index1, hout_index1 ⟩
    have hend_eq : iter1.iter.«end».val = iter.iter.«end».val :=
      congrArg Std.UScalar.val hend'
    have hstep_eq : iter1.step_by = iter.step_by := hstep'
    have h_new_start : iter1.iter.start.val = iter.iter.start.val + 16 := by
      rw [hstart', h_step]
    have h_idx_eq : out_index1.val = out_index.val + 2 * b.val := by agrind
    obtain ⟨k, hk⟩ := h_div
    have hk1 : k ≥ 1 := by agrind
    have h_quot :
        (iter.iter.«end».val - iter.iter.start.val + 15) / 16 = k := by
      agrind
    have h_quot' :
        (iter.iter.«end».val - (iter.iter.start.val + 16) + 15) / 16
          = k - 1 := by agrind
    have h_mul_split :
        2 * b.val * k = 2 * b.val + 2 * b.val * (k - 1) := by
      calc 2 * b.val * k
          = 2 * b.val * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk1]
        _ = 2 * b.val * (k - 1) + 2 * b.val := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = 2 * b.val + 2 * b.val * (k - 1) := by ring
    /- Length-preservation of out via back closure. -/
    have h_back_len : (idx_back s2).length = n_out := by
      have := h_back_eq s2; agrind
    apply Aeneas.Std.WP.spec_mono
    · exact frodo_decode_loop0.spec p iter1 (idx_back s2) m b mask rounding
            shift out_index1
            n h_m_len h_n
            n_out h_back_len
            (hend_eq.trans h_end)
            ((congrArg (·.val) hstep_eq).trans h_step)
            h_shift h_b_pos h_2b_le_8
            (by rw [hend_eq, h_new_start]; exact ⟨k - 1, by agrind⟩)
            (by rw [hend_eq, h_new_start, h_quot', h_idx_eq]
                rw [h_quot, h_mul_split] at h_out_len; agrind)
            (by rw [hend_eq, h_new_start, h_quot', h_idx_eq]
                rw [h_quot, h_mul_split] at h_out_ovf; agrind)
            (by rw [hend_eq, h_new_start]; agrind)
    · intro out' h_out'; exact h_out'
  · push Not at hlt
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only []
    exact h_out_len_eq
  termination_by iter.iter.«end».val - iter.iter.start.val
  decreasing_by
    rw [hend', hstart', h_step]; agrind

/-- **Strengthened spec for `frodo_decode_loop0`** — extends the length-only
post with a per-bit equality `bytesToBits res = Decode m` on the prefix
`[0, iter.iter.«end».val * B p.sl)`.  Carries an `hdone` invariant over the
recursive partial_fixpoint: bits before `iter.iter.start.val * B p.sl` are
already correct in the input `out`.

Strict-form port of Son's `decode2_loop0_full_spec_gen`
(`Properties/EncodeDecode.lean:1514+`). -/
private theorem frodo_decode_loop0.spec_gen_val
    (p : Spec.FrodoKEM.Params)
    (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (out : Slice Std.U8) (m : Slice Std.U16) (b : Std.Usize)
    (mask : Std.U16) (rounding : Std.U16) (shift : Std.Usize)
    (out_index : Std.Usize)
    (hm : m.length = nbar * nbar)
    (h_out_len : out.length = lensec p.sl / 8)
    (h_end : iter.iter.«end».val = nbar * nbar)
    (h_step : iter.step_by.val = 16)
    (h_shift_lt : shift.val < 16)
    (h_b_pos : 0 < b.val) (h_b_le_4 : b.val ≤ 4)
    (h_2b_le_8 : 2 * b.val ≤ 8)
    (h_start_le : iter.iter.start.val ≤ iter.iter.«end».val)
    (h_div : 16 ∣ (iter.iter.«end».val - iter.iter.start.val))
    (h_out_avail : out_index.val + 2 * b.val *
                ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
                ≤ out.length)
    (h_out_ovf : out_index.val + 2 * b.val *
                ((iter.iter.«end».val - iter.iter.start.val + 15) / 16)
                ≤ Std.Usize.max)
    (h_b_val : b.val = B p.sl)
    (h_mask_val : mask.val = 2 ^ B p.sl - 1)
    (h_shift_val : shift.val = D p.sl - B p.sl)
    (h_rounding_val : rounding.val = 2 ^ (D p.sl - B p.sl - 1))
    (h_16_div_start : 16 ∣ iter.iter.start.val)
    (h_out_index : out_index.val = iter.iter.start.val / 16 * (2 * B p.sl))
    (hdone : ∀ (idx : ℕ) (h_idx : idx < B p.sl * nbar * nbar),
      idx < iter.iter.start.val * B p.sl →
      ((Spec.bytesToBits (out.toSpec _ h_out_len)).cast
            (by cases h : p.sl <;> rfl))[idx]'h_idx =
        ((Decode p.sl (toMatrixQ p.sl (sliceToMatrixU16 m hm)))[idx]'h_idx)) :
    frodokem.frodo_decode_loop0 p.Inst iter out m b mask rounding shift out_index
      ⦃ (res : Slice Std.U8) =>
          ∃ (h_res_len : res.length = lensec p.sl / 8),
            ∀ (idx : ℕ) (h_idx : idx < B p.sl * nbar * nbar),
              idx < iter.iter.«end».val * B p.sl →
              ((Spec.bytesToBits (res.toSpec _ h_res_len)).cast
                    (by cases h : p.sl <;> rfl))[idx]'h_idx =
                ((Decode p.sl (toMatrixQ p.sl (sliceToMatrixU16 m hm)))[idx]'h_idx) ⦄ := by
  rw [frodokem.frodo_decode_loop0.eq_def]
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · -- Some case: derive bounds and process one chunk.
    have h_gap : iter.iter.«end».val - iter.iter.start.val ≥ 16 := by
      obtain ⟨k, hk⟩ := h_div; agrind
    have h_bound_some : iter.iter.start.val + 16 ≤ nbar * nbar := by agrind
    have h_remain :
        1 ≤ (iter.iter.«end».val - iter.iter.start.val + 15) / 16 := by agrind
    have h_2b_max : 2 * b.val ≤ Std.Usize.max := by agrind
    have h_no_overflow :
        iter.iter.start.val + iter.step_by.val ≤ Std.Usize.max := by
      rw [h_step]; agrind
    let* ⟨ _o, iter1, hsome, hstart', hend', hstep' ⟩ ←
      Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec
    rw [hsome]; simp only []
    /- Inner: word ← frodo_decode_loop0_loop0 with range [0, 16) at i = iter.start. -/
    have h_inner_idx : ∀ j, (0 : ℕ) ≤ j → j < 16 →
        iter.iter.start.val + j < m.length := by
      intro j _ hj_hi; rw [hm]; agrind
    have h_inner_ovf : ∀ j, (0 : ℕ) ≤ j → j < 16 →
        iter.iter.start.val + j ≤ Std.Usize.max := by
      intro j _ hj_hi; agrind
    have h_inner_b_end : b.val * 16 ≤ 64 := by agrind
    -- Use the value-spec version of the inner loop.
    have h_i_base : iter.iter.start.val + (0 : ℕ) ≤ m.val.length := by
      rw [show m.val.length = m.length from rfl, hm]; agrind
    have h_word_zero : (0#u64).val = decode_wordVal p.sl m iter.iter.start.val 0 h_i_base := by
      rw [decode_wordVal_zero]; rfl
    have h_inner_idx' : ∀ j, (0 : ℕ) ≤ j → j < 16 →
        iter.iter.start.val + j < m.val.length := by
      intro j hj_lo hj_hi
      rw [show m.val.length = m.length from rfl]; exact h_inner_idx j hj_lo hj_hi
    have h_inner_ovf' : ∀ j, (0 : ℕ) ≤ j → j < 16 →
        iter.iter.start.val + j ≤ Std.Usize.max := by
      intro j hj_lo hj_hi
      exact h_inner_ovf j hj_lo hj_hi
    step with frodo_decode_loop0_loop0.spec_val (p := p)
      (iter := { start := 0#usize, «end» := 16#usize })
      (m := m) (b := b) (mask := mask) (rounding := rounding) (shift := shift)
      (i := iter.iter.start) (word := 0#u64) as ⟨ word, h_i_end, hword_val ⟩
    step as ⟨ bytes, hbytes ⟩
    step as ⟨ i1, hi1 ⟩
    have h_mul_le :
        2 * b.val ≤ 2 * b.val *
          ((iter.iter.«end».val - iter.iter.start.val + 15) / 16) :=
      Nat.le_mul_of_pos_right _ (by agrind)
    step as ⟨ i2, hi2 ⟩
    step as ⟨ ret_arr, idx_back, _h_view, h_ret_len, h_back_eq ⟩
    step as ⟨ s1, hs1_view, hs1_len ⟩
    have h_copy_len : ret_arr.length = s1.length := by
      rw [h_ret_len, hs1_len, hi1]; agrind
    step as ⟨ s2, hs2_eq_s1 ⟩
    step as ⟨ out_index1, hout_index1 ⟩
    have hend_eq : iter1.iter.«end».val = iter.iter.«end».val :=
      congrArg Std.UScalar.val hend'
    have hstep_eq : iter1.step_by = iter.step_by := hstep'
    have h_new_start : iter1.iter.start.val = iter.iter.start.val + 16 := by
      rw [hstart', h_step]
    have h_idx_eq : out_index1.val = out_index.val + 2 * b.val := by agrind
    obtain ⟨k, hk⟩ := h_div
    have hk1 : k ≥ 1 := by agrind
    have h_quot :
        (iter.iter.«end».val - iter.iter.start.val + 15) / 16 = k := by agrind
    have h_quot' :
        (iter.iter.«end».val - (iter.iter.start.val + 16) + 15) / 16 = k - 1 := by
      agrind
    have h_mul_split :
        2 * b.val * k = 2 * b.val + 2 * b.val * (k - 1) := by
      calc 2 * b.val * k
          = 2 * b.val * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk1]
        _ = 2 * b.val * (k - 1) + 2 * b.val := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = 2 * b.val + 2 * b.val * (k - 1) := by ring
    have h_back_len : (idx_back s2).length = lensec p.sl / 8 := by
      have := h_back_eq s2; agrind
    -- Build hdone' for the recursive call.
    have hB_pos : 0 < B p.sl := by rw [← h_b_val]; exact h_b_pos
    have hdone' : ∀ (idx : ℕ) (h_idx : idx < B p.sl * nbar * nbar),
        idx < (iter.iter.start.val + 16) * B p.sl →
        ((Spec.bytesToBits ((idx_back s2).toSpec _ h_back_len)).cast
              (by cases h : p.sl <;> rfl))[idx]'h_idx =
          ((Decode p.sl (toMatrixQ p.sl (sliceToMatrixU16 m hm)))[idx]'h_idx) := by
      intro idx h_idx hlt_new
      -- Common bound facts.
      have h_lensec_div : 8 * (lensec p.sl / 8) = B p.sl * nbar * nbar := by
        cases h : p.sl <;> rfl
      have h_idx_lensec : idx < 8 * (lensec p.sl / 8) := h_lensec_div ▸ h_idx
      have h_byte_bd : idx / 8 < lensec p.sl / 8 :=
        Nat.div_lt_of_lt_mul h_idx_lensec
      have h_byte_bd_idx_back : idx / 8 < (idx_back s2).val.length := by
        show idx / 8 < (idx_back s2).length; rw [h_back_len]; exact h_byte_bd
      have h_byte_bd_out : idx / 8 < out.val.length := by
        show idx / 8 < out.length; rw [h_out_len]; exact h_byte_bd
      -- Bridge start*B ↔ 8*out_index using 16 ∣ start and out_index = (start/16) * (2B).
      have h_startB_eq : iter.iter.start.val * B p.sl = 8 * out_index.val := by
        obtain ⟨q, hq⟩ := h_16_div_start
        rw [h_out_index, hq, Nat.mul_div_cancel_left _ (by decide : (0:ℕ) < 16)]; ring
      -- Unfold LHS bytesToBits to byte-level testBit form.
      have hLHS_unfold : ((Spec.bytesToBits ((idx_back s2).toSpec _ h_back_len)).cast
              (by cases h : p.sl <;> rfl))[idx]'h_idx =
            ((idx_back s2).val[idx/8]'h_byte_bd_idx_back).bv.toNat.testBit (idx % 8) := by
        simp only [Vector.getElem_cast, Spec.bytesToBits, Vector.getElem_ofFn,
          Aeneas.Std.Slice.toSpec, sliceToSpecBytes]
      rw [hLHS_unfold]
      by_cases h_old : idx < iter.iter.start.val * B p.sl
      · -- Frame branch: bit unchanged from `out`.
        have h_frame : idx / 8 < out_index.val := by
          have h_idx_lt_8oi : idx < 8 * out_index.val := h_startB_eq ▸ h_old
          exact Nat.div_lt_of_lt_mul h_idx_lt_8oi
        have heq_val : (idx_back s2).val = out.val.setSlice! out_index.val s2.val := by
          rw [h_back_eq s2]; rfl
        have h_idx_bd_set : idx / 8 < (out.val.setSlice! out_index.val s2.val).length := by
          rw [List.length_setSlice!]; exact h_byte_bd_out
        have h_idx_back_val :
            (idx_back s2).val[idx/8]'h_byte_bd_idx_back =
              out.val[idx/8]'h_byte_bd_out := by
          have h_aux :
              ∀ (l : List U8) (h₁ : idx/8 < l.length) (heq : l = out.val.setSlice! out_index.val s2.val),
                l[idx/8]'h₁ = out.val[idx/8]'h_byte_bd_out := by
            intro l h₁ heq; subst heq
            exact List.getElem_setSlice!_prefix _ _ _ _ ⟨h_frame, h_byte_bd_out⟩
          exact h_aux _ h_byte_bd_idx_back heq_val
        rw [h_idx_back_val]
        -- Now LHS = out.val[idx/8].bv.toNat.testBit(idx%8). Close via hdone.
        have hRHS_unfold : ((Spec.bytesToBits (out.toSpec _ h_out_len)).cast
                (by cases h : p.sl <;> rfl))[idx]'h_idx =
              (out.val[idx/8]'h_byte_bd_out).bv.toNat.testBit (idx % 8) := by
          simp only [Vector.getElem_cast, Spec.bytesToBits, Vector.getElem_ofFn,
            Aeneas.Std.Slice.toSpec, sliceToSpecBytes]
        rw [← hRHS_unfold]
        exact hdone idx h_idx h_old
      · -- Fresh branch: bit comes from the new `word` (h_i_end).
        push Not at h_old
        -- n = bit-offset within the 16-element chunk.
        have h_idx_ge : iter.iter.start.val * B p.sl ≤ idx := h_old
        have hn_lt : idx - iter.iter.start.val * B p.sl < 16 * B p.sl := by
          have h_sum : idx < iter.iter.start.val * B p.sl + 16 * B p.sl := by
            rw [← Nat.add_mul]; exact hlt_new
          exact Nat.sub_lt_left_of_lt_add h_idx_ge h_sum
        have h_idx_eq_decomp :
            idx = iter.iter.start.val * B p.sl + (idx - iter.iter.start.val * B p.sl) :=
          (Nat.add_sub_cancel' h_idx_ge).symm
        -- idx/B and idx%B in terms of n.
        have h_n_div_B :
            idx / B p.sl =
              iter.iter.start.val +
              (idx - iter.iter.start.val * B p.sl) / B p.sl := by
          conv_lhs => rw [h_idx_eq_decomp]
          rw [Nat.add_comm (iter.iter.start.val * B p.sl) _,
              Nat.add_mul_div_right _ _ hB_pos, Nat.add_comm]
        have h_n_mod_B :
            idx % B p.sl =
              (idx - iter.iter.start.val * B p.sl) % B p.sl := by
          conv_lhs => rw [h_idx_eq_decomp]
          rw [Nat.add_comm (iter.iter.start.val * B p.sl) _,
              Nat.add_mul_mod_self_right]
        have h_n_split :
            idx - iter.iter.start.val * B p.sl =
              (idx - iter.iter.start.val * B p.sl) / B p.sl * B p.sl +
              (idx - iter.iter.start.val * B p.sl) % B p.sl := by
          have h := Nat.div_add_mod (idx - iter.iter.start.val * B p.sl) (B p.sl)
          have h2 : B p.sl * ((idx - iter.iter.start.val * B p.sl) / B p.sl) =
              ((idx - iter.iter.start.val * B p.sl) / B p.sl) * B p.sl :=
            Nat.mul_comm _ _
          omega
        have h_j_lt_16 :
            (idx - iter.iter.start.val * B p.sl) / B p.sl < 16 := by
          have h_aux : idx - iter.iter.start.val * B p.sl < B p.sl * 16 :=
            (Nat.mul_comm 16 (B p.sl)) ▸ hn_lt
          exact Nat.div_lt_of_lt_mul h_aux
        have h_k_lt_B : (idx - iter.iter.start.val * B p.sl) % B p.sl < B p.sl :=
          Nat.mod_lt _ hB_pos
        -- Byte position arithmetic.
        have h_idx_div8 :
            idx / 8 =
              out_index.val + (idx - iter.iter.start.val * B p.sl) / 8 := by
          have h_eq : idx =
              (idx - iter.iter.start.val * B p.sl) + out_index.val * 8 := by
            have := h_startB_eq; have := h_idx_eq_decomp; omega
          conv_lhs => rw [h_eq]
          rw [Nat.add_mul_div_right _ _ (by decide : (0:ℕ) < 8), Nat.add_comm]
        have h_n_mod_8 :
            idx % 8 = (idx - iter.iter.start.val * B p.sl) % 8 := by
          have h_eq : idx =
              (idx - iter.iter.start.val * B p.sl) + out_index.val * 8 := by
            have := h_startB_eq; have := h_idx_eq_decomp; omega
          conv_lhs => rw [h_eq]
          rw [Nat.add_mul_mod_self_right]
        have h_n_div_8 :
            idx / 8 - out_index.val = (idx - iter.iter.start.val * B p.sl) / 8 := by
          rw [h_idx_div8]; omega
        -- n < 64 (since n < 16*B and B ≤ 4).
        have hn_lt_64 : idx - iter.iter.start.val * B p.sl < 64 := by
          have hB4 : B p.sl ≤ 4 := h_b_val ▸ h_b_le_4
          have h_step1 : 16 * B p.sl ≤ 16 * 4 := Nat.mul_le_mul_left _ hB4
          have h_step2 : (16 : ℕ) * 4 = 64 := by decide
          exact Nat.lt_of_lt_of_le hn_lt (h_step2 ▸ h_step1)
        have h_n8_lt_8 : (idx - iter.iter.start.val * B p.sl) / 8 < 8 := by
          apply Nat.div_lt_of_lt_mul
          have h64 : (8 : ℕ) * 8 = 64 := by decide
          exact h64 ▸ hn_lt_64
        have h_n8_lt_2B :
            (idx - iter.iter.start.val * B p.sl) / 8 < 2 * B p.sl := by
          apply Nat.div_lt_of_lt_mul
          have : 8 * (2 * B p.sl) = 16 * B p.sl := by ring
          rw [this]; exact hn_lt
        have h_byte_ge : out_index.val ≤ idx / 8 := by rw [h_idx_div8]; omega
        -- s1.val length and contents.
        have hs1_view' : s1.val = bytes.val.slice 0 i1.val := by
          have := hs1_view
          rw [show (↑bytes.to_slice : List U8) = bytes.val from rfl] at this
          exact this
        have hs1_len' : s1.val.length = 2 * b.val := by
          rw [show s1.val.length = s1.length from rfl, hs1_len, hi1]
        have hs2_len : s2.val.length = 2 * b.val := by
          rw [show s2.val = s1.val from congrArg (·.val) hs2_eq_s1]; exact hs1_len'
        -- Byte at idx/8 lives in the middle of setSlice!.
        have heq_val : (idx_back s2).val = out.val.setSlice! out_index.val s2.val := by
          rw [h_back_eq s2]; rfl
        have h_byte_lt_2B :
            idx / 8 - out_index.val < s2.val.length := by
          rw [hs2_len, h_n_div_8, h_b_val]; exact h_n8_lt_2B
        have h_idx_bd_set : idx / 8 < (out.val.setSlice! out_index.val s2.val).length := by
          rw [List.length_setSlice!]; exact h_byte_bd_out
        have h_idx_back_val :
            (idx_back s2).val[idx/8]'h_byte_bd_idx_back =
              s2.val[idx/8 - out_index.val]'h_byte_lt_2B := by
          have h_aux :
              ∀ (l : List U8) (h₁ : idx/8 < l.length)
                (heq : l = out.val.setSlice! out_index.val s2.val),
                l[idx/8]'h₁ =
                  s2.val[idx/8 - out_index.val]'h_byte_lt_2B := by
            intro l h₁ heq; subst heq
            exact List.getElem_setSlice!_middle _ _ _ _
              ⟨h_byte_ge, h_byte_lt_2B, h_byte_bd_out⟩
          exact h_aux _ h_byte_bd_idx_back heq_val
        rw [h_idx_back_val]
        -- Replace s2 ↦ s1 ↦ slice of bytes.
        have h_idx_off_eq : idx/8 - out_index.val =
            (idx - iter.iter.start.val * B p.sl) / 8 := h_n_div_8
        have h_byte_lt_s1 :
            (idx - iter.iter.start.val * B p.sl) / 8 < s1.val.length := by
          rw [hs1_len', h_b_val]; exact h_n8_lt_2B
        have h_s2s1 :
            s2.val[idx/8 - out_index.val]'h_byte_lt_2B =
              s1.val[(idx - iter.iter.start.val * B p.sl) / 8]'h_byte_lt_s1 := by
          -- Pure-propositional: factor through a helper that quantifies over
          -- both lists and both bounds, then specialize with `hs2_eq_s1`.
          have h_aux :
              ∀ (l₁ l₂ : List U8) (i j : ℕ)
                (h₁ : i < l₁.length) (h₂ : j < l₂.length)
                (hL : l₁ = l₂) (hij : i = j),
                l₁[i]'h₁ = l₂[j]'h₂ := by
            intro l₁ l₂ i j h₁ h₂ hL hij; subst hL; subst hij; rfl
          exact h_aux _ _ _ _ _ _ (congrArg (·.val) hs2_eq_s1) h_idx_off_eq
        rw [h_s2s1]
        -- Bound for bytes.val and h_i_end.bv.toLEBytes.
        have h_toLE_len : h_i_end.bv.toLEBytes.length = 8 := by
          rw [BitVec.toLEBytes_length]
        have h_bytes_len : bytes.val.length = 8 := by
          rw [hbytes, List.length_map]; exact h_toLE_len
        have h_byte_lt_bytes :
            (idx - iter.iter.start.val * B p.sl) / 8 < bytes.val.length := by
          rw [h_bytes_len]; exact h_n8_lt_8
        have h_toLE_bd : (idx - iter.iter.start.val * B p.sl) / 8 < h_i_end.bv.toLEBytes.length := by
          rw [h_toLE_len]; exact h_n8_lt_8
        -- Combined LHS chain: s1 → bytes → toLEBytes.bv. One helper that takes both
        -- list equalities, avoiding any rewrite into the bound proofs.
        have h_s1_bv_eq :
            (s1.val[(idx - iter.iter.start.val * B p.sl) / 8]'h_byte_lt_s1).bv =
              h_i_end.bv.toLEBytes[(idx - iter.iter.start.val * B p.sl) / 8]'h_toLE_bd := by
          have h_aux :
              ∀ (l₁ l₂ : List U8)
                (h₁ : (idx - iter.iter.start.val * B p.sl) / 8 < l₁.length)
                (h₂ : (idx - iter.iter.start.val * B p.sl) / 8 < l₂.length)
                (h_le : l₁ = l₂.slice 0 i1.val)
                (h_bytes : l₂ = List.map (UScalar.mk (ty := .U8)) h_i_end.bv.toLEBytes),
                (l₁[(idx - iter.iter.start.val * B p.sl) / 8]'h₁).bv =
                  h_i_end.bv.toLEBytes[(idx - iter.iter.start.val * B p.sl) / 8]'h_toLE_bd := by
            intro l₁ l₂ h₁ h₂ h_le h_bytes
            subst h_bytes; subst h_le
            simp only [List.slice, List.getElem_take, List.getElem_drop,
                       Nat.zero_add, List.getElem_map]
          exact h_aux s1.val bytes.val h_byte_lt_s1 h_byte_lt_bytes hs1_view' hbytes
        rw [h_s1_bv_eq]
        -- Goal: (h_i_end.bv.toLEBytes[n/8]'h_toLE_bd).toNat.testBit (idx%8) = ...
        rw [h_n_mod_8]
        have h_n_mod_8_lt : (idx - iter.iter.start.val * B p.sl) % 8 < 8 :=
          Nat.mod_lt _ (by decide)
        have h_byte_off_lt_64 :
            8 * ((idx - iter.iter.start.val * B p.sl) / 8) +
              (idx - iter.iter.start.val * B p.sl) % 8 < 64 := by
          have h_dm := Nat.div_add_mod (idx - iter.iter.start.val * B p.sl) 8
          omega
        -- Apply BitVec.toLEBytes_getElem_testBit:
        --   (v.toLEBytes[i]'hi).testBit j = v[8*i+j]
        -- which is defeq to (v.toLEBytes[i]'hi).toNat.testBit j on the LHS.
        rw [show
              (h_i_end.bv.toLEBytes[(idx - iter.iter.start.val * B p.sl) / 8]'h_toLE_bd).toNat.testBit
                ((idx - iter.iter.start.val * B p.sl) % 8) =
                h_i_end.bv[8 * ((idx - iter.iter.start.val * B p.sl) / 8) +
                  (idx - iter.iter.start.val * B p.sl) % 8]'h_byte_off_lt_64
              from
              BitVec.toLEBytes_getElem_testBit h_i_end.bv _ _ h_toLE_bd
                ⟨h_n_mod_8_lt, h_byte_off_lt_64⟩]
        -- Reduce 8*(n/8) + n%8 = n
        have h_div_mod : 8 * ((idx - iter.iter.start.val * B p.sl) / 8) +
            (idx - iter.iter.start.val * B p.sl) % 8 =
              idx - iter.iter.start.val * B p.sl := by
          have := Nat.div_add_mod (idx - iter.iter.start.val * B p.sl) 8; omega
        -- LHS now: h_i_end.bv[n] (with bound = hn_lt_64)
        rw [show h_i_end.bv[8 * ((idx - iter.iter.start.val * B p.sl) / 8) +
                  (idx - iter.iter.start.val * B p.sl) % 8]'h_byte_off_lt_64 =
                h_i_end.bv[idx - iter.iter.start.val * B p.sl]'hn_lt_64 from by
          have h_aux :
              ∀ (k : ℕ) (hk : k < 64) (heq : k = idx - iter.iter.start.val * B p.sl),
                h_i_end.bv[k]'hk = h_i_end.bv[idx - iter.iter.start.val * B p.sl]'hn_lt_64 := by
            intro k hk heq; subst heq; rfl
          exact h_aux _ _ h_div_mod]
        rw [BitVec.getElem_eq_testBit_toNat _ _ hn_lt_64]
        -- Now LHS = h_i_end.bv.toNat.testBit n
        -- Convert to h_i_end.val (since UScalar.bv_toNat: h_i_end.bv.toNat = h_i_end.val)
        rw [show h_i_end.bv.toNat = h_i_end.val from (UScalar.bv_toNat h_i_end).symm]
        -- Combine with RHS via decode_bit_eq_dcVal_testBit + decode_wordVal_testBit.
        rw [decode_bit_eq_dcVal_testBit p.sl m hm idx h_idx]
        -- Goal: testBit (h_i_end.val) n = testBit (dcVal m[idx/B]) (idx%B)
        rw [h_n_mod_B]
        rw [hword_val]
        -- Goal: testBit (decode_wordVal ...) n = testBit (dcVal m[idx/B]) (n%B)
        conv_lhs => rw [h_n_split]
        -- Goal: testBit (decode_wordVal ...) (j*B + k) = testBit (dcVal m[idx/B]) k
        -- Bridge `m[idx/B]` ↦ `m[start + j]` via helper that abstracts both index
        -- and bound (rw fails due to dependent bound proof referencing the rewritten index).
        have h_m_bd_idx_div : idx / B p.sl < m.val.length := by
          have h_div : idx / B p.sl < nbar * nbar := by
            have h_assoc : B p.sl * nbar * nbar = B p.sl * (nbar * nbar) := by ring
            rw [h_assoc] at h_idx
            exact Nat.div_lt_of_lt_mul h_idx
          rw [show m.val.length = m.length from rfl, hm]; exact h_div
        have h_m_bd_jB : iter.iter.start.val +
            (idx - iter.iter.start.val * B p.sl) / B p.sl < m.val.length := by
          rw [show m.val.length = m.length from rfl, hm]
          have h_b16 : iter.iter.start.val + 16 ≤ nbar * nbar := h_bound_some
          omega
        have h_dcVal_eq :
            dcVal p.sl (m.val[idx / B p.sl]'h_m_bd_idx_div) =
              dcVal p.sl (m.val[iter.iter.start.val +
                (idx - iter.iter.start.val * B p.sl) / B p.sl]'h_m_bd_jB) := by
          have h_aux :
              ∀ (i j : ℕ) (hi : i < m.val.length) (hj : j < m.val.length)
                (heq : i = j),
                dcVal p.sl (m.val[i]'hi) = dcVal p.sl (m.val[j]'hj) := by
            intro i j hi hj heq; subst heq; rfl
          exact h_aux _ _ _ _ h_n_div_B
        rw [h_dcVal_eq]
        have h_m_bd : iter.iter.start.val +
              (idx - iter.iter.start.val * B p.sl) / B p.sl ≤ m.val.length := by
          rw [show m.val.length = m.length from rfl, hm]
          have : iter.iter.start.val + 16 ≤ nbar * nbar := h_bound_some
          omega
        exact decode_wordVal_testBit p.sl m iter.iter.start.val 16
          ((idx - iter.iter.start.val * B p.sl) % B p.sl)
          ((idx - iter.iter.start.val * B p.sl) / B p.sl)
          h_j_lt_16 h_k_lt_B (by have := h_b_le_4; have := h_b_val; omega) (by
            have : iter.iter.start.val + 16 ≤ nbar * nbar := h_bound_some
            rw [show m.val.length = m.length from rfl, hm]; omega)
    -- Recursive call.
    apply Aeneas.Std.WP.spec_mono
    · exact frodo_decode_loop0.spec_gen_val p iter1 (idx_back s2) m b mask rounding
            shift out_index1 hm h_back_len
            (hend_eq.trans h_end)
            ((congrArg (·.val) hstep_eq).trans h_step)
            h_shift_lt h_b_pos h_b_le_4 h_2b_le_8
            (by rw [hend_eq, h_new_start]; agrind)
            (by rw [hend_eq, h_new_start]; exact ⟨k - 1, by agrind⟩)
            (by rw [hend_eq, h_new_start, h_quot', h_idx_eq, h_back_len]
                rw [h_quot] at h_out_avail
                have h_aux : out_index.val + 2 * b.val ≤ lensec p.sl / 8 := by
                  have := h_mul_split; have := h_remain; agrind
                agrind)
            (by rw [hend_eq, h_new_start, h_quot', h_idx_eq]
                rw [h_quot, h_mul_split] at h_out_ovf
                agrind)
            h_b_val h_mask_val h_shift_val h_rounding_val
            (by rw [h_new_start]; exact Dvd.dvd.add h_16_div_start ⟨1, by agrind⟩)
            (by rw [h_new_start, h_idx_eq, h_out_index, h_b_val]
                rw [Nat.add_div_right _ (by decide : (0 : ℕ) < 16)]
                ring)
            (by intro idx h_idx hlt_new
                rw [h_new_start] at hlt_new
                exact hdone' idx h_idx hlt_new)
    · intro out_f h_out_f
      obtain ⟨h_res_len, h_eq⟩ := h_out_f
      refine ⟨h_res_len, ?_⟩
      intro idx h_idx hlt
      exact h_eq idx h_idx (by rw [hend_eq]; exact hlt)
  · -- None case: iterator exhausted, all bits covered by hdone.
    push Not at hlt
    let* ⟨ _o, _iter1, hnone, _ ⟩ ← Aeneas.Std.core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec
    rw [hnone]; simp only []
    refine ⟨h_out_len, ?_⟩
    intro idx h_idx hlt_end
    have h_idx_lt_start : idx < iter.iter.start.val * B p.sl := by
      have hB_nn : 0 ≤ B p.sl := Nat.zero_le _
      have hlt' : iter.iter.«end».val * B p.sl ≤ iter.iter.start.val * B p.sl :=
        Nat.mul_le_mul_right _ hlt
      exact Nat.lt_of_lt_of_le hlt_end hlt'
    exact hdone idx h_idx h_idx_lt_start
termination_by iter.iter.«end».val - iter.iter.start.val
decreasing_by
  rw [hend', hstart', h_step]; agrind


@[step]
theorem frodo_decode.spec
    (p : Spec.FrodoKEM.Params)
    (out : Slice Std.U8) (m : Slice Std.U16)
    (h_m_len : m.length = nbar * nbar)
    (h_out_len : out.length = lensec p.sl / 8) :
    frodokem.frodo_decode p.Inst out m
      ⦃ out' =>
          ∃ (h_out_len' : out'.length = lensec p.sl / 8),
            (Spec.bytesToBits (out'.toSpec _ h_out_len')).cast
                (by cases h : p.sl <;> rfl) =
              Decode p.sl (toMatrixQ p.sl (sliceToMatrixU16 m h_m_len)) ⦄ := by
  unfold frodokem.frodo_decode
  -- NBAR * NBAR
  step as ⟨ i, h_i ⟩
  have h_i_val : i.val = 64 := by rw [h_i]; native_decide
  -- wrapping_mul NBAR NBAR
  step as ⟨ wrap, h_wrap ⟩
  have h_wrap_val : wrap.val = 64 := by
    have : wrap = frodokem.NBAR.wrapping_mul frodokem.NBAR := h_wrap
    subst this; native_decide
  -- massert m.length = wrap.val
  step
  -- BYTES_LENSEC
  step as ⟨ bl, h_bl ⟩
  have h_bl_val : bl.val = lensec p.sl / 8 := h_bl
  -- massert out.length = bl
  step
  have h_bl_le : bl.val ≤ 32 := by rw [h_bl_val]; cases p.sl <;> decide
  -- i1 = 8 * bl
  step as ⟨ i1, h_i1 ⟩
  have h_i1_val : i1.val = 8 * (lensec p.sl / 8) := by rw [h_i1, h_bl_val]
  have h_i1_le : i1.val ≤ 256 := by rw [h_i1_val]; cases p.sl <;> decide
  -- b = i1 / i
  step as ⟨ b, h_b ⟩
  have h_b_val : b.val = B p.sl := by
    rw [h_b, h_i1_val, h_i_val]
    cases p.sl <;> decide
  have h_b_pos : 0 < b.val := by rw [h_b_val]; cases p.sl <;> decide
  have h_b_le : 2 * b.val ≤ 8 := by rw [h_b_val]; cases p.sl <;> decide
  -- i2 = 1 <<< b (shift bound auto-discharged for b ≤ 4)
  step as ⟨ i2, h_i2, _ ⟩
  have h_i2_val : i2.val = 2 ^ B p.sl := by
    rw [h_i2, h_b_val]
    cases p.sl <;> (simp [Spec.FrodoKEM.B]; native_decide)
  have h_i2_ge : 1 ≤ i2.val := by rw [h_i2_val]; cases p.sl <;> decide
  -- mask = i2 - 1
  step as ⟨ mask, h_mask ⟩
  have h_mask_val : mask.val = 2 ^ B p.sl - 1 := by
    rw [h_mask, h_i2_val]
  -- LOGQ
  step as ⟨ logq, h_logq ⟩
  have h_logq_val : logq.val = D p.sl := h_logq
  -- i4 = logq - b
  step as ⟨ i4, h_i4 ⟩
  · rw [h_b_val, h_logq_val]; cases p.sl <;> decide
  have h_i4_val : i4.val = D p.sl - B p.sl := by
    rw [h_i4, h_logq_val, h_b_val]
  -- i5 = i4 - 1
  step as ⟨ i5, h_i5 ⟩
  · rw [h_i4_val]; cases p.sl <;> decide
  have h_i5_val : i5.val = D p.sl - B p.sl - 1 := by
    rw [h_i5, h_i4_val]
  have h_i5_lt : i5.val < 16 := by rw [h_i5_val]; cases p.sl <;> decide
  -- rounding = 1 <<< i5
  step as ⟨ rounding, h_rounding, _ ⟩
  have h_rounding_val : rounding.val = 2 ^ (D p.sl - B p.sl - 1) := by
    rw [h_rounding, h_i5_val]
    cases p.sl <;> (simp [Spec.FrodoKEM.B, Spec.FrodoKEM.D]; native_decide)
  -- shift = logq - b
  step as ⟨ shift, h_shift ⟩
  have h_shift_val : shift.val = D p.sl - B p.sl := by
    rw [h_shift, h_logq_val, h_b_val]
  have h_shift_lt : shift.val < 16 := by rw [h_shift_val]; cases p.sl <;> decide
  -- step_by iterator
  step as ⟨ iter, h_iter_iter, h_iter_step ⟩
  have h_iter_start : iter.iter.start.val = 0 := by rw [h_iter_iter]; rfl
  have h_iter_end : iter.iter.«end».val = 64 := by rw [h_iter_iter]; exact h_i_val
  have h_iter_step_val : iter.step_by.val = 16 := by rw [h_iter_step]; rfl
  -- Loop spec gives length and per-bit equality.
  have h_div_start : (16 : ℕ) ∣ iter.iter.start.val := by
    rw [h_iter_start]; exact ⟨0, by decide⟩
  have h_out_index_eq : (0#usize).val = iter.iter.start.val / 16 * (2 * B p.sl) := by
    rw [h_iter_start]; simp
  have hdone_init :
      ∀ (idx : ℕ) (h_idx : idx < B p.sl * nbar * nbar),
        idx < iter.iter.start.val * B p.sl →
        ((Spec.bytesToBits (out.toSpec _ h_out_len)).cast
              (by cases h : p.sl <;> rfl))[idx]'h_idx =
          ((Decode p.sl (toMatrixQ p.sl (sliceToMatrixU16 m h_m_len)))[idx]'h_idx) := by
    intro idx h_idx h_lt
    rw [h_iter_start] at h_lt; omega
  have hloop := frodo_decode_loop0.spec_gen_val p iter out m b mask rounding shift 0#usize
    h_m_len h_out_len
    (by rw [h_iter_end]; rfl)
    h_iter_step_val
    h_shift_lt h_b_pos (by rw [h_b_val]; cases p.sl <;> decide) h_b_le
    (by rw [h_iter_end, h_iter_start]; decide)
    (by rw [h_iter_end, h_iter_start]; exact ⟨4, by decide⟩)
    (by rw [h_iter_end, h_iter_start, h_b_val, h_out_len]
        cases p.sl <;> simp [Spec.FrodoKEM.B, lensec])
    (by rw [h_iter_end, h_iter_start, h_b_val]
        cases p.sl <;> (simp [Spec.FrodoKEM.B]; scalar_tac))
    h_b_val h_mask_val h_shift_val h_rounding_val
    h_div_start h_out_index_eq hdone_init
  apply Std.WP.spec_mono hloop
  rintro out_f ⟨h_out_f_len, h_eq⟩
  refine ⟨h_out_f_len, ?_⟩
  -- Apply Vector.ext using the per-bit equation, with iter.end = 64 = nbar*nbar.
  apply Vector.ext
  intro idx h_idx_bound
  have h_idx_lt : idx < iter.iter.«end».val * B p.sl := by
    rw [h_iter_end]
    have hperm : B p.sl * nbar * nbar = 64 * B p.sl := by
      have : nbar = 8 := by decide
      rw [this]; ring
    rw [hperm] at h_idx_bound
    exact h_idx_bound
  exact h_eq idx h_idx_bound h_idx_lt

end Properties.FrodoKEM
