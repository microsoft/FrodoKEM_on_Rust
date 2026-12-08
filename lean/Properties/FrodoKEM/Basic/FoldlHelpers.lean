/-
  Basic/FoldlHelpers.lean — generic foldl/Vector.set plumbing
  used by Pack, Unpack, and Decode2 bit-stream characterizations.

  **Campaign rule (strict):** no `[]!`, no `.set!`, no
  `if i < n then ... else ...` branching in any theorem statement.
  Reads use `xs[i]'h`; writes use `xs.set i x h`.  Iteration
  variables carry their own bound via `.attach`-based subtype
  membership; outer preconditions (e.g. `s + N ≤ M`) supply the
  per-step bound proofs.

  Lifted (with non-trivial adaptation) from Son's
  `Properties/PackUnpack.lean` L1481–1916 (FrodoKEM_on_Rust port).
-/
import Mathlib.Data.Vector.Basic
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Fin

namespace Properties.FrodoKEM.FoldlHelpers

/-! ### Core auxiliary

The workhorse: characterise the result of a `.set`-foldl over an
attached list `l.attach` whose elements are distinct and all in
range. -/

/-- Reading position `pos` after writing every distinct in-bounds index
in `l` returns `f pos` if `pos ∈ l`, otherwise the initial value. -/
theorem foldl_set_distinct {α} {M : Nat} (l : List Nat)
    (h_bd : ∀ i ∈ l, i < M) (h_nd : l.Nodup)
    (f : Nat → α) (init : Vector α M) (pos : Nat) (hpos : pos < M) :
    (List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (f i.val) (h_bd i.val i.property))
      init l.attach)[pos]'hpos =
    if pos ∈ l then f pos else init[pos]'hpos := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_x : x < M := h_bd x (List.mem_cons.mpr (Or.inl rfl))
    have h_bd_xs : ∀ i ∈ xs, i < M :=
      fun i hi => h_bd i (List.mem_cons.mpr (Or.inr hi))
    have h_nd_xs : xs.Nodup := h_nd.of_cons
    have hx_not_in : x ∉ xs := (List.nodup_cons.mp h_nd).1
    show (List.foldl
            (fun (v : Vector α M) (y : {y // y ∈ xs}) =>
              v.set y.val (f y.val) (h_bd_xs y.val y.property))
            (init.set x (f x) h_x) xs.attach)[pos]'hpos
        = if pos ∈ x :: xs then f pos else init[pos]'hpos
    rw [ih h_bd_xs h_nd_xs (init.set x (f x) h_x)]
    by_cases h_eq : pos = x
    · subst h_eq
      have h_notin : pos ∉ xs := hx_not_in
      simp [h_notin, Vector.getElem_set_self]
    · have h_ne : x ≠ pos := fun h => h_eq h.symm
      rw [Vector.getElem_set_ne h_x hpos h_ne]
      simp [List.mem_cons, h_eq]

/-- Subtype-indexed variant of `foldl_set_distinct`: `f` receives the
SUBTYPE element `i : {i // i ∈ l}` (carrying the membership proof), so the
lambda body can construct `α` using bounds derived from `i.property` without
needing to be defined for arbitrary `ℕ`.

When `pos ∈ l`, the result is `f ⟨pos, h_pos_in⟩`. -/
theorem foldl_set_distinct_sub {α} {M : Nat} (l : List Nat)
    (h_bd : ∀ i ∈ l, i < M) (h_nd : l.Nodup)
    (f : {i // i ∈ l} → α) (init : Vector α M) (pos : Nat) (hpos : pos < M)
    (h_pos_in : pos ∈ l) :
    (List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (f i) (h_bd i.val i.property))
      init l.attach)[pos]'hpos =
    f ⟨pos, h_pos_in⟩ := by
  classical
  let f_total : ℕ → α := fun n =>
    if h : n ∈ l then f ⟨n, h⟩ else f ⟨pos, h_pos_in⟩
  have h_body_eq :
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (f i) (h_bd i.val i.property))
      = (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (f_total i.val) (h_bd i.val i.property)) := by
    funext v i
    congr 1
    simp [f_total, i.property]
  rw [h_body_eq, foldl_set_distinct l h_bd h_nd f_total init pos hpos]
  simp [h_pos_in, f_total]

/-! ### Generalised distinctness: writing at `extract i` for an injective `extract`

Generalises `foldl_set_distinct` to the case where the foldl writes at a
*derived* position `extract i` (not directly at `i`).  Required for Pack's
inner foldl which writes at composite positions `(i*n2+j)*D + k`. -/

/-- Reading position `pos` after writing `f i.val` at `extract i.val` for
every `i ∈ l`, where `extract` is injective on `l`. -/
theorem foldl_set_distinct_extract {α} {M : Nat} (l : List Nat)
    (extract : Nat → Nat)
    (h_bd : ∀ i ∈ l, extract i < M)
    (h_inj : ∀ i ∈ l, ∀ j ∈ l, extract i = extract j → i = j)
    (h_nd : l.Nodup)
    (f : Nat → α) (init : Vector α M) (pos : Nat) (hpos : pos < M) :
    (List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set (extract i.val) (f i.val) (h_bd i.val i.property))
      init l.attach)[pos]'hpos =
    (if h : ∃ i ∈ l, extract i = pos then f h.choose else init[pos]'hpos) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_x : extract x < M := h_bd x (List.mem_cons.mpr (Or.inl rfl))
    have h_bd_xs : ∀ i ∈ xs, extract i < M :=
      fun i hi => h_bd i (List.mem_cons.mpr (Or.inr hi))
    have h_inj_xs : ∀ i ∈ xs, ∀ j ∈ xs, extract i = extract j → i = j :=
      fun i hi j hj => h_inj i (List.mem_cons.mpr (Or.inr hi)) j (List.mem_cons.mpr (Or.inr hj))
    have h_nd_xs : xs.Nodup := h_nd.of_cons
    have hx_not_in : x ∉ xs := (List.nodup_cons.mp h_nd).1
    show (List.foldl
            (fun (v : Vector α M) (y : {y // y ∈ xs}) =>
              v.set (extract y.val) (f y.val) (h_bd_xs y.val y.property))
            (init.set (extract x) (f x) h_x) xs.attach)[pos]'hpos
        = (if h : ∃ i ∈ x :: xs, extract i = pos then f h.choose else init[pos]'hpos)
    rw [ih h_bd_xs h_inj_xs h_nd_xs (init.set (extract x) (f x) h_x)]
    by_cases h_xeq : extract x = pos
    · have h_RHS_ex : ∃ i ∈ x :: xs, extract i = pos :=
        ⟨x, List.mem_cons_self, h_xeq⟩
      rw [dif_pos h_RHS_ex]
      have h_RHS_choose : h_RHS_ex.choose = x := by
        have hsp := h_RHS_ex.choose_spec
        exact h_inj _ hsp.1 _ List.mem_cons_self (hsp.2.trans h_xeq.symm)
      rw [h_RHS_choose]
      by_cases h_xs_ex : ∃ i ∈ xs, extract i = pos
      · rw [dif_pos h_xs_ex]
        have h_xs_choose_x : h_xs_ex.choose = x := by
          have hsp := h_xs_ex.choose_spec
          exact h_inj _ (List.mem_cons.mpr (Or.inr hsp.1)) _ List.mem_cons_self
            (hsp.2.trans h_xeq.symm)
        exfalso; exact hx_not_in (h_xs_choose_x ▸ h_xs_ex.choose_spec.1)
      · rw [dif_neg h_xs_ex]
        subst h_xeq
        exact Vector.getElem_set_self ..
    · rw [Vector.getElem_set_ne h_x hpos (fun h => h_xeq h)]
      by_cases h_xs_ex : ∃ i ∈ xs, extract i = pos
      · rw [dif_pos h_xs_ex]
        have h_RHS_ex : ∃ i ∈ x :: xs, extract i = pos :=
          ⟨h_xs_ex.choose, List.mem_cons.mpr (Or.inr h_xs_ex.choose_spec.1),
           h_xs_ex.choose_spec.2⟩
        rw [dif_pos h_RHS_ex]
        have h_eq_choose : h_RHS_ex.choose = h_xs_ex.choose := by
          have hsp_R := h_RHS_ex.choose_spec
          have hsp_xs := h_xs_ex.choose_spec
          exact h_inj _ hsp_R.1 _ (List.mem_cons.mpr (Or.inr hsp_xs.1))
            (hsp_R.2.trans hsp_xs.2.symm)
        rw [h_eq_choose]
      · rw [dif_neg h_xs_ex]
        have h_RHS_not : ¬ ∃ i ∈ x :: xs, extract i = pos := by
          rintro ⟨i, hi, heq⟩
          rcases List.mem_cons.mp hi with h | h
          · subst h; exact h_xeq heq
          · exact h_xs_ex ⟨i, h, heq⟩
        rw [dif_neg h_RHS_not]

/-! ### Convenience corollaries for `List.range'`

These wrap `foldl_set_distinct` with the common iteration shape used
throughout Pack/Unpack/Decode2. -/

/-- Bounded membership in `List.range' s N`: every element is `< M`
when `s + N ≤ M`. -/
theorem mem_range'_lt {s N M : Nat} (hN : s + N ≤ M)
    {i : Nat} (hi : i ∈ List.range' s N) : i < M := by
  have := List.mem_range'_1.mp hi
  omega

/-- Two strict-form stripe foldls with propositionally-equal start positions
are equal.  The bound proof on the RHS is automatically transported from the
LHS bound via `hss ▸`.  Used to bridge stripe forms like `(a*n2 + x)*D` vs
`a*n2*D + x*D` that are ring-equal but not syntactically equal — `simp_rw`
fails here because rewriting the index under the binder also rewrites the
captured bound proof. -/
theorem foldl_stripe_subst {α} {M : Nat} (s s' D : Nat) (hss : s = s')
    (f : Nat → α) (h_bd : s + D ≤ M) (init : Vector α M) :
    (List.range' s D).attach.foldl
      (fun (b : Vector α M) (i : {i // i ∈ List.range' s D}) =>
        b.set i.val (f i.val) (mem_range'_lt h_bd i.property))
      init =
    (List.range' s' D).attach.foldl
      (fun (b : Vector α M) (i : {i // i ∈ List.range' s' D}) =>
        b.set i.val (f i.val) (mem_range'_lt (hss ▸ h_bd) i.property))
      init := by
  subst hss; rfl

/-- Offset rebinding: writing at `base + k` for `k ∈ [0, D)` equals
writing at `i` for `i ∈ [base, base + D)` with `g (i - base)`. -/
theorem foldl_offset_eq_flat {α} {M : Nat} (base D : Nat) (h_bound : base + D ≤ M)
    (g : Nat → α) (init : Vector α M) :
    (List.range' 0 D).attach.foldl
      (fun (b : Vector α M) (k : {k // k ∈ List.range' 0 D}) =>
        b.set (base + k.val) (g k.val)
          (by have := List.mem_range'_1.mp k.property; omega))
      init =
    (List.range' base D).attach.foldl
      (fun (b : Vector α M) (i : {i // i ∈ List.range' base D}) =>
        b.set i.val (g (i.val - base))
          (by have := List.mem_range'_1.mp i.property; omega))
      init := by
  apply Vector.ext
  intro pos hpos
  rw [foldl_set_distinct_extract (List.range' 0 D) (fun k => base + k)
        (by intro k hk; show base + k < M; have := List.mem_range'_1.mp hk; omega)
        (by intro k _ k' _ heq
            change base + k = base + k' at heq
            omega)
        (List.nodup_range' ..) g init pos hpos]
  rw [foldl_set_distinct_extract (List.range' base D) (fun i => i)
        (by intro i hi; show i < M; have := List.mem_range'_1.mp hi; omega)
        (by intro _ _ _ _ heq; exact heq)
        (List.nodup_range' ..) (fun i => g (i - base)) init pos hpos]
  by_cases h_in : base ≤ pos ∧ pos < base + D
  · have h_LHS_ex : ∃ k ∈ List.range' 0 D, base + k = pos :=
      ⟨pos - base, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
    have h_RHS_ex : ∃ i ∈ List.range' base D, i = pos :=
      ⟨pos, List.mem_range'_1.mpr ⟨h_in.1, by omega⟩, rfl⟩
    rw [dif_pos h_LHS_ex, dif_pos h_RHS_ex]
    have h_LHS_eq : h_LHS_ex.choose = pos - base := by
      have hsp := h_LHS_ex.choose_spec
      have h_mem := List.mem_range'_1.mp hsp.1
      omega
    have h_RHS_eq : h_RHS_ex.choose = pos := h_RHS_ex.choose_spec.2
    rw [h_LHS_eq, h_RHS_eq]
  · rw [dif_neg, dif_neg]
    · rintro ⟨i, hi, heq⟩
      have := List.mem_range'_1.mp hi
      omega
    · rintro ⟨k, hk, heq⟩
      have := List.mem_range'_1.mp hk
      change base + k = pos at heq
      omega

/-- Reading position `pos` of a `.set`-foldl that writes every
`i ∈ [s, s+N)` to `f i` returns `f pos` when `pos` is in range. -/
theorem foldl_write {M : Nat} (f : Nat → Bool) (s N : Nat)
    (hN : s + N ≤ M)
    (init : Vector Bool M) (pos : Nat) (hpos : pos < M)
    (hge : s ≤ pos) (hlt : pos < s + N) :
    (List.foldl
      (fun (v : Vector Bool M) (i : {i // i ∈ List.range' s N}) =>
        v.set i.val (f i.val) (mem_range'_lt hN i.property))
      init (List.range' s N).attach)[pos]'hpos = f pos := by
  rw [foldl_set_distinct (List.range' s N) (fun _ => mem_range'_lt hN)
        (List.nodup_range' ..) f init pos hpos]
  simp [List.mem_range'_1.mpr ⟨hge, hlt⟩]

/-- Stability: positions outside `[s, s+N)` are unchanged by the foldl. -/
theorem foldl_write_stable {α} {M : Nat} (f : Nat → α) (s N : Nat)
    (hN : s + N ≤ M)
    (init : Vector α M) (pos : Nat) (hpos : pos < M)
    (h_out : pos < s ∨ s + N ≤ pos) :
    (List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ List.range' s N}) =>
        v.set i.val (f i.val) (mem_range'_lt hN i.property))
      init (List.range' s N).attach)[pos]'hpos = init[pos]'hpos := by
  rw [foldl_set_distinct (List.range' s N) (fun _ => mem_range'_lt hN)
        (List.nodup_range' ..) f init pos hpos]
  have h_notin : pos ∉ List.range' s N := by
    rw [List.mem_range'_1]; omega
  simp [h_notin]

/-! ### Nested stripe foldls

`foldl_outer_stripes_get` characterises a nested attach foldl whose outer
list iterates `a ∈ l` and inner foldl writes the stripe
`[base + a*step, base + a*step + step)`.  Induction proceeds on the outer
*list* (not on `N`), so the body's `List.mem_range'_1` instantiation
never changes — avoiding the motive-not-type-correct trap that bites a
naïve induction on `N`.

`foldl_outer_op_stripes_get` generalises by taking an arbitrary
stripe-writing operation `op a b`, with the inside/outside contract as
hypotheses.  Used to characterise multi-level (3+) nested foldls (e.g.
Pack's triple foldl) by composing one level at a time. -/

/-- Generic outer stripe-OP characterisation.  Given an operation `op a h b`
that writes the stripe `[base + a*step, base + a*step + step)` of `b` to
value `f a (pos - (base + a*step))` (the inside contract) and leaves
positions outside that stripe unchanged (the outside contract), nesting
`op` over a nodup list `l` collapses pointwise as:

The op takes the membership proof `h : a ∈ l` so its body can derive
bounds; this matches the shape of attach-foldl bodies whose nested
operations need `a ∈ l`-derived bound proofs. -/
theorem foldl_outer_op_stripes_get {α} {M : Nat} (l : List Nat)
    (base step : Nat) (_h_step : 0 < step) (h_nd : l.Nodup)
    (f : (a : Nat) → a ∈ l → Nat → α)
    (op : (a : Nat) → a ∈ l → Vector α M → Vector α M)
    (h_inside : ∀ a (ha : a ∈ l), ∀ (b : Vector α M) pos (hpos : pos < M),
                base + a * step ≤ pos → pos < base + a * step + step →
                (op a ha b)[pos]'hpos = f a ha (pos - (base + a * step)))
    (h_outside : ∀ a (ha : a ∈ l), ∀ (b : Vector α M) pos (hpos : pos < M),
                 pos < base + a * step ∨ base + a * step + step ≤ pos →
                 (op a ha b)[pos]'hpos = b[pos]'hpos)
    (init : Vector α M) (pos : Nat) (hpos : pos < M) :
    (l.attach.foldl
      (fun (b : Vector α M) (a : {a // a ∈ l}) => op a.val a.property b)
      init)[pos]'hpos =
    (if h : ∃ a ∈ l, base + a * step ≤ pos ∧ pos < base + a * step + step
     then f h.choose h.choose_spec.1 (pos - (base + h.choose * step))
     else init[pos]'hpos) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_nd_xs : xs.Nodup := h_nd.of_cons
    have hx_not_in : x ∉ xs := (List.nodup_cons.mp h_nd).1
    -- Restricted f / op for the tail
    let f_xs : (a : Nat) → a ∈ xs → Nat → α :=
      fun a ha δ => f a (List.mem_cons.mpr (Or.inr ha)) δ
    let op_xs : (a : Nat) → a ∈ xs → Vector α M → Vector α M :=
      fun a ha b => op a (List.mem_cons.mpr (Or.inr ha)) b
    have h_inside_xs : ∀ a (ha : a ∈ xs), ∀ (b : Vector α M) pos (hpos : pos < M),
                       base + a * step ≤ pos → pos < base + a * step + step →
                       (op_xs a ha b)[pos]'hpos = f_xs a ha (pos - (base + a * step)) :=
      fun a ha => h_inside a (List.mem_cons.mpr (Or.inr ha))
    have h_outside_xs : ∀ a (ha : a ∈ xs), ∀ (b : Vector α M) pos (hpos : pos < M),
                        pos < base + a * step ∨ base + a * step + step ≤ pos →
                        (op_xs a ha b)[pos]'hpos = b[pos]'hpos :=
      fun a ha => h_outside a (List.mem_cons.mpr (Or.inr ha))
    have h_disj : ∀ a a', a ≠ a' →
        ¬ ((base + a * step ≤ pos ∧ pos < base + a * step + step) ∧
            (base + a' * step ≤ pos ∧ pos < base + a' * step + step)) := by
      intro a a' hne ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      rcases Nat.lt_or_ge a a' with h | h
      · have : a * step + step ≤ a' * step := by
          have h' : (a + 1) * step ≤ a' * step := Nat.mul_le_mul_right _ h
          have h2 : (a + 1) * step = a * step + step := Nat.add_one_mul _ _
          omega
        omega
      · have hgt : a' < a := lt_of_le_of_ne h (fun h => hne h.symm)
        have : a' * step + step ≤ a * step := by
          have h' : (a' + 1) * step ≤ a * step := Nat.mul_le_mul_right _ hgt
          have h2 : (a' + 1) * step = a' * step + step := Nat.add_one_mul _ _
          omega
        omega
    set b₁ := op x List.mem_cons_self init with hb₁_def
    show (xs.attach.foldl
            (fun (b : Vector α M) (a : {a // a ∈ xs}) => op_xs a.val a.property b)
            b₁)[pos]'hpos = _
    rw [ih h_nd_xs f_xs op_xs h_inside_xs h_outside_xs b₁]
    by_cases h_x_in : base + x * step ≤ pos ∧ pos < base + x * step + step
    · have hb₁_pos : b₁[pos]'hpos = f x List.mem_cons_self (pos - (base + x * step)) :=
        h_inside x List.mem_cons_self init pos hpos h_x_in.1 h_x_in.2
      have h_ex : ∃ a ∈ x :: xs, base + a * step ≤ pos ∧ pos < base + a * step + step :=
        ⟨x, List.mem_cons_self, h_x_in⟩
      rw [dif_pos h_ex]
      have h_no_xs : ¬ ∃ a ∈ xs, base + a * step ≤ pos ∧ pos < base + a * step + step := by
        rintro ⟨a, ha, hcond⟩
        have hne : a ≠ x := fun h => hx_not_in (h ▸ ha)
        exact h_disj a x hne ⟨hcond, h_x_in⟩
      rw [dif_neg h_no_xs, hb₁_pos]
      have h_choose_eq : h_ex.choose = x := by
        have hsp := h_ex.choose_spec
        rcases List.mem_cons.mp hsp.1 with h | h
        · exact h
        · exfalso; exact h_no_xs ⟨h_ex.choose, h, hsp.2⟩
      have hf_irrel : ∀ (a a' : Nat) (h₁ : a ∈ x :: xs) (h₂ : a' ∈ x :: xs) (d₁ d₂ : Nat),
                       a = a' → d₁ = d₂ → f a h₁ d₁ = f a' h₂ d₂ := by
        intros _ _ _ _ _ _ ha hd; subst ha; subst hd; rfl
      exact hf_irrel x h_ex.choose List.mem_cons_self h_ex.choose_spec.1 _ _
        h_choose_eq.symm (by rw [h_choose_eq])
    · have h_out : pos < base + x * step ∨ base + x * step + step ≤ pos := by
        by_contra h; push Not at h; exact h_x_in h
      have hb₁_pos : b₁[pos]'hpos = init[pos]'hpos :=
        h_outside x List.mem_cons_self init pos hpos h_out
      rw [hb₁_pos]
      by_cases h_xs_in : ∃ a ∈ xs, base + a * step ≤ pos ∧ pos < base + a * step + step
      · rw [dif_pos h_xs_in]
        have h_ex : ∃ a ∈ x :: xs, base + a * step ≤ pos ∧ pos < base + a * step + step :=
          ⟨h_xs_in.choose, List.mem_cons.mpr (Or.inr h_xs_in.choose_spec.1),
           h_xs_in.choose_spec.2⟩
        rw [dif_pos h_ex]
        have h_choose_eq : h_ex.choose = h_xs_in.choose := by
          have hsp_R := h_ex.choose_spec
          have hsp_xs := h_xs_in.choose_spec
          rcases List.mem_cons.mp hsp_R.1 with h | h
          · exfalso
            rw [h] at hsp_R
            exact h_x_in hsp_R.2
          · by_contra hne
            exact h_disj _ _ hne ⟨hsp_R.2, hsp_xs.2⟩
        have hf_irrel : ∀ (a a' : Nat) (h₁ : a ∈ x :: xs) (h₂ : a' ∈ x :: xs) (d₁ d₂ : Nat),
                         a = a' → d₁ = d₂ → f a h₁ d₁ = f a' h₂ d₂ := by
          intros _ _ _ _ _ _ ha hd; subst ha; subst hd; rfl
        change f h_xs_in.choose _ _ = f h_ex.choose _ _
        exact hf_irrel _ _ _ _ _ _ h_choose_eq.symm (by rw [h_choose_eq])
      · rw [dif_neg h_xs_in]
        have h_not_ex : ¬ ∃ a ∈ x :: xs, base + a * step ≤ pos ∧ pos < base + a * step + step := by
          rintro ⟨a, ha, hcond⟩
          rcases List.mem_cons.mp ha with h | h
          · subst h; exact h_x_in hcond
          · exact h_xs_in ⟨a, h, hcond⟩
        rw [dif_neg h_not_ex]


/-- Reading position `pos` after running the outer-stripe nested attach
foldl: equals `f pos` iff some `a ∈ l` covers `pos` in its stripe. -/
theorem foldl_outer_stripes_get {α} {M : Nat} (l : List Nat)
    (base step : Nat) (f : Nat → α)
    (h_bd : ∀ a ∈ l, base + a * step + step ≤ M)
    (init : Vector α M) (pos : Nat) (hpos : pos < M) :
    (l.attach.foldl
      (fun (b : Vector α M) (a : {a // a ∈ l}) =>
        (List.range' (base + a.val * step) step).attach.foldl
          (fun b (i : {i // i ∈ List.range' (base + a.val * step) step}) =>
            b.set i.val (f i.val) (mem_range'_lt (h_bd a.val a.property) i.property))
          b)
      init)[pos]'hpos =
    if ∃ a ∈ l, base + a * step ≤ pos ∧ pos < base + a * step + step
    then f pos else init[pos]'hpos := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_x : base + x * step + step ≤ M := h_bd x List.mem_cons_self
    have h_bd_xs : ∀ a ∈ xs, base + a * step + step ≤ M :=
      fun a ha => h_bd a (List.mem_cons.mpr (Or.inr ha))
    have h_inner_x : ((List.range' (base + x * step) step).attach.foldl
        (fun (b : Vector α M) (i : {i // i ∈ List.range' (base + x * step) step}) =>
          b.set i.val (f i.val) (mem_range'_lt h_x i.property))
        init)[pos]'hpos =
      if base + x * step ≤ pos ∧ pos < base + x * step + step then f pos
      else init[pos]'hpos := by
      rw [foldl_set_distinct (List.range' (base + x * step) step)
            (fun _ => mem_range'_lt h_x) (List.nodup_range' ..) f init pos hpos]
      by_cases h : base + x * step ≤ pos ∧ pos < base + x * step + step
      · rw [if_pos (List.mem_range'_1.mpr h), if_pos h]
      · rw [if_neg (fun hm => h (List.mem_range'_1.mp hm)), if_neg h]
    set init' : Vector α M :=
      (List.range' (base + x * step) step).attach.foldl
        (fun (b : Vector α M) (i : {i // i ∈ List.range' (base + x * step) step}) =>
          b.set i.val (f i.val) (mem_range'_lt h_x i.property))
        init with h_init'
    show (xs.attach.foldl (fun b (a : {a // a ∈ xs}) =>
              (List.range' (base + a.val * step) step).attach.foldl
                (fun b (i : {i // i ∈ List.range' (base + a.val * step) step}) =>
                  b.set i.val (f i.val) (mem_range'_lt (h_bd_xs a.val a.property) i.property))
                b)
            init')[pos]'hpos = _
    rw [ih h_bd_xs init']
    have h_init'_pos : init'[pos]'hpos =
        if base + x * step ≤ pos ∧ pos < base + x * step + step then f pos
        else init[pos]'hpos := by
      rw [h_init']; exact h_inner_x
    by_cases h_x_in : base + x * step ≤ pos ∧ pos < base + x * step + step
    · have h_ex : ∃ a ∈ x :: xs, base + a * step ≤ pos ∧ pos < base + a * step + step :=
        ⟨x, List.mem_cons_self, h_x_in⟩
      rw [if_pos h_ex]
      by_cases h_xs_in : ∃ a ∈ xs, base + a * step ≤ pos ∧ pos < base + a * step + step
      · rw [if_pos h_xs_in]
      · rw [if_neg h_xs_in, h_init'_pos, if_pos h_x_in]
    · rw [h_init'_pos, if_neg h_x_in]
      by_cases h_xs_in : ∃ a ∈ xs, base + a * step ≤ pos ∧ pos < base + a * step + step
      · have h_ex : ∃ a ∈ x :: xs, base + a * step ≤ pos ∧ pos < base + a * step + step :=
          ⟨h_xs_in.choose, List.mem_cons.mpr (Or.inr h_xs_in.choose_spec.1),
           h_xs_in.choose_spec.2⟩
        rw [if_pos h_ex, if_pos h_xs_in]
      · rw [if_neg h_xs_in]
        have h_not_ex : ¬ ∃ a ∈ x :: xs, base + a * step ≤ pos ∧ pos < base + a * step + step := by
          rintro ⟨a, ha, hcond⟩
          rcases List.mem_cons.mp ha with h | h
          · subst h; exact h_x_in hcond
          · exact h_xs_in ⟨a, h, hcond⟩
        rw [if_neg h_not_ex]

/-- Equality form: the nested attach foldl over `[0, N)` × stripe(a, step)
collapses to a single attach foldl over `[base, base + N*step)`.

This is the strict-mode analogue of the legacy set!-form `foldl_of_foldl`. -/
theorem foldl_of_foldl {α} {M : Nat} (f : Nat → α) (base step N : Nat)
    (h_bound : base + N * step ≤ M)
    (init : Vector α M) :
    (List.range' 0 N).attach.foldl
      (fun (b : Vector α M) (a : {a // a ∈ List.range' 0 N}) =>
        (List.range' (base + a.val * step) step).attach.foldl
          (fun b (i : {i // i ∈ List.range' (base + a.val * step) step}) =>
            b.set i.val (f i.val)
              (mem_range'_lt (by
                have ha := List.mem_range'_1.mp a.property
                have h1 : (a.val + 1) * step ≤ N * step :=
                  Nat.mul_le_mul_right _ (by omega)
                have h2 : (a.val + 1) * step = a.val * step + step :=
                  Nat.add_one_mul _ _
                omega) i.property))
          b)
      init =
    (List.range' base (N * step)).attach.foldl
      (fun b (i : {i // i ∈ List.range' base (N * step)}) =>
        b.set i.val (f i.val) (mem_range'_lt h_bound i.property))
      init := by
  apply Vector.ext
  intro pos hpos
  rw [foldl_outer_stripes_get (List.range' 0 N) base step f
        (fun a ha => by
          have hma := List.mem_range'_1.mp ha
          have h1 : (a + 1) * step ≤ N * step :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : (a + 1) * step = a * step + step := Nat.add_one_mul _ _
          omega) init pos hpos]
  rw [foldl_set_distinct (List.range' base (N * step))
        (fun _ => mem_range'_lt h_bound) (List.nodup_range' ..) f init pos hpos]
  by_cases h_in : base ≤ pos ∧ pos < base + N * step
  · rw [if_pos]; rw [if_pos (List.mem_range'_1.mpr h_in)]
    obtain ⟨h_lo, h_hi⟩ := h_in
    by_cases h_step : step = 0
    · subst h_step
      simp only [Nat.mul_zero, Nat.add_zero] at h_hi
      omega
    · have h_step_pos : 0 < step := Nat.pos_of_ne_zero h_step
      refine ⟨(pos - base) / step, ?_, ?_, ?_⟩
      · refine List.mem_range'_1.mpr ⟨Nat.zero_le _, ?_⟩
        show (pos - base) / step < 0 + N
        have h_pb : pos - base < N * step := by omega
        have : (pos - base) / step < N := by
          apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact h_pb
        omega
      · have := Nat.div_mul_le_self (pos - base) step; omega
      · have h1 : pos - base < (pos - base) / step * step + step :=
          Nat.lt_div_mul_add h_step_pos
        omega
  · rw [if_neg, if_neg]
    · intro hm
      have := List.mem_range'_1.mp hm; exact h_in (by omega)
    · rintro ⟨a, ha, hcond⟩
      have hma := List.mem_range'_1.mp ha
      have h_a_lt : a < N := by omega
      have h1 : (a + 1) * step ≤ N * step :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (a + 1) * step = a * step + step := Nat.add_one_mul _ _
      omega

/-! ### Body congruence -/

/-- Replace the value function in a `.set`-foldl when functions agree
on every element of the list. -/
theorem foldl_set_congr {α : Type*} {M : Nat} (f g : Nat → α) (l : List Nat)
    (h_bd : ∀ i ∈ l, i < M)
    (init : Vector α M) (h : ∀ i ∈ l, f i = g i) :
    List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (f i.val) (h_bd i.val i.property))
      init l.attach =
    List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (g i.val) (h_bd i.val i.property))
      init l.attach := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.attach_cons, List.foldl_cons, List.foldl_cons, List.foldl_map,
        List.foldl_map]
    have h_x : x ∈ x :: xs := List.mem_cons.mpr (Or.inl rfl)
    have h_bd_xs : ∀ i ∈ xs, i < M :=
      fun i hi => h_bd i (List.mem_cons.mpr (Or.inr hi))
    have h_xs : ∀ i ∈ xs, f i = g i :=
      fun i hi => h i (List.mem_cons.mpr (Or.inr hi))
    rw [h x h_x]
    show List.foldl
          (fun (v : Vector α M) (y : {y // y ∈ xs}) =>
            v.set y.val (f y.val) (h_bd_xs y.val y.property))
          (init.set x (g x) (h_bd x h_x)) xs.attach =
        List.foldl
          (fun (v : Vector α M) (y : {y // y ∈ xs}) =>
            v.set y.val (g y.val) (h_bd_xs y.val y.property))
          (init.set x (g x) (h_bd x h_x)) xs.attach
    exact ih h_bd_xs _ h_xs

/-- Generic body congruence: if two foldl bodies agree pointwise, the
folds agree. -/
theorem foldl_body_congr {α β : Type*} (f g : β → α → β) (l : List α)
    (init : β) (h : ∀ x ∈ l, ∀ b, f b x = g b x) :
    List.foldl f init l = List.foldl g init l := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons.mpr (Or.inl rfl)) init]
    exact ih _ (fun x hx b => h x (List.mem_cons.mpr (Or.inr hx)) b)

/-! ### Set-fold with locally-dependent body

For folds whose body reads only the cell it's about to overwrite
(e.g., `fun v i => v.set i (g (v[i]'h) i)`), the result at any `pos`
in the index list is `g (init[pos]) pos` — no prior iteration touched it
because the indices are distinct. -/

/-- Stability for the dependent set-fold: cells outside the index list are
unchanged.  No `Nodup` requirement. -/
theorem foldl_set_local_stable {α} {M : Nat} (l : List Nat)
    (h_bd : ∀ i ∈ l, i < M)
    (f : Nat → α → α)
    (init : Vector α M)
    (pos : Nat) (hpos : pos < M)
    (h_notin : pos ∉ l) :
    (List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (f i.val (v[i.val]'(h_bd i.val i.property)))
          (h_bd i.val i.property))
      init l.attach)[pos]'hpos = init[pos]'hpos := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    -- Don't use foldl_map (which changes the binder).  Instead manually
    -- unfold (x :: xs).attach via cases on the cons construction.
    have h_x := h_bd x (List.mem_cons.mpr (Or.inl rfl))
    have h_bd_xs := fun i hi => h_bd i (List.mem_cons.mpr (Or.inr hi))
    have hx_ne_pos : x ≠ pos := fun heq => h_notin (heq ▸ List.mem_cons_self)
    have h_pos_notin_xs : pos ∉ xs := fun h => h_notin (List.mem_cons_of_mem _ h)
    -- The dependent body only uses i.val (and a proof of i.val < M).  Replace
    -- the (x :: xs).attach fold with an xs.attach fold by first peeling x:
    have h_unfold :
        ∀ (V : Vector α M),
          (List.foldl
            (fun (v : Vector α M) (i : {i // i ∈ x :: xs}) =>
              v.set i.val (f i.val (v[i.val]'(h_bd i.val i.property)))
                (h_bd i.val i.property))
            V (x :: xs).attach)[pos]'hpos =
          (List.foldl
            (fun (v : Vector α M) (i : {i // i ∈ xs}) =>
              v.set i.val (f i.val (v[i.val]'(h_bd_xs i.val i.property)))
                (h_bd_xs i.val i.property))
            (V.set x (f x (V[x]'h_x)) h_x) xs.attach)[pos]'hpos := by
      intro V
      rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    rw [h_unfold]
    have ih' := ih h_bd_xs (init.set x (f x (init[x]'h_x)) h_x) h_pos_notin_xs
    convert ih' using 1
    rw [Vector.getElem_set h_x hpos, if_neg hx_ne_pos]


/-- Locality for set-folds with body depending on the cell being
overwritten. -/
theorem foldl_set_local_distinct {α} {M : Nat} (l : List Nat)
    (h_bd : ∀ i ∈ l, i < M) (h_nd : l.Nodup)
    (f : Nat → α → α)
    (init : Vector α M)
    (pos : Nat) (hpos : pos < M)
    (h_in : pos ∈ l) :
    (List.foldl
      (fun (v : Vector α M) (i : {i // i ∈ l}) =>
        v.set i.val (f i.val (v[i.val]'(h_bd i.val i.property)))
          (h_bd i.val i.property))
      init l.attach)[pos]'hpos = f pos (init[pos]'hpos) := by
  induction l generalizing init with
  | nil => simp at h_in
  | cons x xs ih =>
    have h_x := h_bd x (List.mem_cons.mpr (Or.inl rfl))
    have h_bd_xs := fun i hi => h_bd i (List.mem_cons.mpr (Or.inr hi))
    have h_nd_xs := h_nd.of_cons
    have hx_not_in := (List.nodup_cons.mp h_nd).1
    have h_unfold :
        ∀ (V : Vector α M),
          (List.foldl
            (fun (v : Vector α M) (i : {i // i ∈ x :: xs}) =>
              v.set i.val (f i.val (v[i.val]'(h_bd i.val i.property)))
                (h_bd i.val i.property))
            V (x :: xs).attach)[pos]'hpos =
          (List.foldl
            (fun (v : Vector α M) (i : {i // i ∈ xs}) =>
              v.set i.val (f i.val (v[i.val]'(h_bd_xs i.val i.property)))
                (h_bd_xs i.val i.property))
            (V.set x (f x (V[x]'h_x)) h_x) xs.attach)[pos]'hpos := by
      intro V
      rw [List.attach_cons, List.foldl_cons, List.foldl_map]
    rw [h_unfold init]
    rcases List.mem_cons.mp h_in with rfl | h_pos_in
    · -- pos = x: foldl over xs leaves cell pos untouched (pos ∉ xs).
      have h_pos_notin_xs : pos ∉ xs := hx_not_in
      have h_stable := foldl_set_local_stable (M := M) (l := xs) h_bd_xs f
                        (init.set pos (f pos (init[pos]'h_x)) h_x)
                        pos hpos h_pos_notin_xs
      rw [h_stable, Vector.getElem_set h_x hpos, if_pos rfl]
    · -- pos ∈ xs: recurse via ih starting from `init.set x (...)`.
      have h_pos_ne_x : pos ≠ x := fun heq => hx_not_in (heq ▸ h_pos_in)
      have h_ih := ih h_bd_xs h_nd_xs (init.set x (f x (init[x]'h_x)) h_x) h_pos_in
      rw [h_ih, Vector.getElem_set h_x hpos, if_neg (Ne.symm h_pos_ne_x)]


/-! ### Set-row collapse: nested fold writing back to same row -/

/-- A fold whose body always overwrites cell `i` (where the new value is a
function of the current cell) collapses to a single `set` of `i` to the
result of folding the row-projection. -/
theorem foldl_set_row_collapse {α} {n : Nat} {β : Type*}
    (l : List β) (M : Vector α n) (i : Nat) (h_i : i < n)
    (F : α → β → α) :
    l.foldl (fun b x => Vector.set b i (F (b[i]'h_i) x) h_i) M
    = Vector.set M i (l.foldl F (M[i]'h_i)) h_i := by
  induction l generalizing M with
  | nil =>
    apply Vector.ext; intro j hj
    rw [Vector.getElem_set h_i hj]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | cons a ts ih =>
    simp only [List.foldl_cons]
    rw [ih (Vector.set M i (F (M[i]'h_i) a) h_i)]
    rw [Vector.getElem_set_self h_i]
    apply Vector.ext; intro j hj
    rw [Vector.getElem_set h_i hj, Vector.getElem_set h_i hj]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Vector.getElem_set h_i hj]

/-! ### Outer attach-foldl over a list of row-indices

`matrix_row_attach_foldl_get` / `matrix_row_attach_foldl_stable` are the
matrix-of-vectors analogues of `foldl_write` / `foldl_write_stable`.

They apply when the outer body has the canonical row-update shape
`fun M x => M.set x.val (g x.val (M[x.val]'…)) …` — exactly what an
`Encode` / `Unpack` outer loop collapses to after applying
`foldl_set_row_collapse` on its middle foldl, OR what a `MatrixQ.update`
nested-set body looks like after `MatrixQ_update_eq_set_set` unfolding.

The lemmas are first-order in `g` (no HO unification of an accumulator
body), which avoids the `isDefEq` heartbeat blow-up that the generic
`foldl_set_row_collapse` triggers when used on `Encode`-style triple
`Id.run do` loops.  This is the structural fix referenced in
`Properties/FrodoKEM/AGENT.md` §10. -/

/-- `matrix_row_attach_foldl_stable`: if `i ∉ lst`, an outer
row-update foldl leaves row `i` of `M` unchanged. -/
theorem matrix_row_attach_foldl_stable
    {n1 ncol : ℕ} {α : Type*}
    (lst : List ℕ) (h_lst : ∀ y ∈ lst, y < n1)
    (M : Vector (Vector α ncol) n1)
    (g : ℕ → Vector α ncol → Vector α ncol)
    (i : ℕ) (h_i : i < n1) (h_notin : i ∉ lst) :
    ((lst.attach.foldl
      (fun (M : Vector (Vector α ncol) n1) (x : {x // x ∈ lst}) =>
        Vector.set M x.val (g x.val ((M[x.val]'(h_lst _ x.property))))
          (h_lst _ x.property)) M)[i]'h_i) = M[i]'h_i := by
  induction lst generalizing M with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_ne : head ≠ i := fun h => h_notin (h ▸ List.mem_cons_self ..)
    have h_notin_tail : i ∉ tail := fun h => h_notin (List.mem_cons_of_mem _ h)
    have h_lst_tail : ∀ y ∈ tail, y < n1 :=
      fun y hy => h_lst y (List.mem_cons_of_mem _ hy)
    rw [ih h_lst_tail _ h_notin_tail]
    exact Vector.getElem_set_ne (i := head) (j := i)
      (h_lst _ (List.mem_cons_self ..)) h_i h_ne

/-- `matrix_row_attach_foldl_get`: at position `i ∈ lst` with `lst.Nodup`,
the outer row-update foldl returns `g i (M[i]'h_i)`. -/
theorem matrix_row_attach_foldl_get
    {n1 ncol : ℕ} {α : Type*}
    (lst : List ℕ) (h_lst : ∀ y ∈ lst, y < n1) (h_dist : lst.Nodup)
    (M : Vector (Vector α ncol) n1)
    (g : ℕ → Vector α ncol → Vector α ncol)
    (i : ℕ) (h_i : i < n1) (h_in : i ∈ lst) :
    ((lst.attach.foldl
      (fun (M : Vector (Vector α ncol) n1) (x : {x // x ∈ lst}) =>
        Vector.set M x.val (g x.val ((M[x.val]'(h_lst _ x.property))))
          (h_lst _ x.property)) M)[i]'h_i) = g i (M[i]'h_i) := by
  induction lst generalizing M with
  | nil => simp at h_in
  | cons head tail ih =>
    simp only [List.nodup_cons] at h_dist
    obtain ⟨h_head_notin, h_tail_dist⟩ := h_dist
    simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
    have h_lst_tail : ∀ y ∈ tail, y < n1 :=
      fun y hy => h_lst y (List.mem_cons_of_mem _ hy)
    rw [List.mem_cons] at h_in
    rcases h_in with h_i_head | h_i_tail
    · subst h_i_head
      have h_notin_tail : i ∉ tail := h_head_notin
      rw [matrix_row_attach_foldl_stable tail h_lst_tail _ g i h_i h_notin_tail]
      apply Vector.getElem_set_self
    · have h_ne : head ≠ i := fun h => h_head_notin (h ▸ h_i_tail)
      rw [ih h_lst_tail h_tail_dist _ h_i_tail]
      congr 1
      exact Vector.getElem_set_ne (i := head) (j := i)
        (h_lst _ (List.mem_cons_self ..)) h_i h_ne

/-- Subtype-indexed variant: g receives the SUBTYPE element `x : {a // a ∈ lst}`
itself (carrying the membership proof), so the lambda body can use
`h_lst _ x.property` and similar to discharge bound obligations without
needing to be defined for arbitrary `ℕ`.

This is the "safety hypothesis" version: instead of guessing bounds for
free `ℕ` inputs, the bound proof is threaded through the Subtype. -/
theorem matrix_row_attach_foldl_get_sub
    {n1 ncol : ℕ} {α : Type*}
    (lst : List ℕ) (h_lst : ∀ y ∈ lst, y < n1) (h_dist : lst.Nodup)
    (M : Vector (Vector α ncol) n1)
    (g : {a // a ∈ lst} → Vector α ncol → Vector α ncol)
    (i : ℕ) (h_i : i < n1) (h_in : i ∈ lst) :
    ((lst.attach.foldl
      (fun (M : Vector (Vector α ncol) n1) (x : {x // x ∈ lst}) =>
        Vector.set M x.val (g x ((M[x.val]'(h_lst _ x.property))))
          (h_lst _ x.property)) M)[i]'h_i) = g ⟨i, h_in⟩ (M[i]'h_i) := by
  classical
  let g_total : ℕ → Vector α ncol → Vector α ncol := fun n_val row =>
    if h : n_val ∈ lst then g ⟨n_val, h⟩ row else g ⟨i, h_in⟩ row
  have h_body_eq :
      (fun (M : Vector (Vector α ncol) n1) (x : {x // x ∈ lst}) =>
        Vector.set M x.val (g x ((M[x.val]'(h_lst _ x.property))))
          (h_lst _ x.property))
      = (fun (M : Vector (Vector α ncol) n1) (x : {x // x ∈ lst}) =>
        Vector.set M x.val (g_total x.val ((M[x.val]'(h_lst _ x.property))))
          (h_lst _ x.property)) := by
    funext M x
    congr 1
    simp [g_total, x.property]
  rw [h_body_eq, matrix_row_attach_foldl_get lst h_lst h_dist M g_total i h_i h_in]
  simp [g_total, h_in]


/-! ### Triple-attach strip (unchanged from original) -/

theorem triple_foldl_attach_strip {α : Type*}
    (n1 n2 D : ℕ)
    (init : α)
    (body : α → ℕ → ℕ → ℕ → α) :
    List.foldl
      (fun (b : α) (x : { x // x ∈ List.range' 0 n1 }) =>
        List.foldl
          (fun b (x_1 : { x_1 // x_1 ∈ List.range' 0 n2 }) =>
            List.foldl
              (fun b (x_2 : { x_2 // x_2 ∈ List.range' 0 D }) =>
                body b (x : ℕ) (x_1 : ℕ) (x_2 : ℕ))
              b (List.range' 0 D).attach)
          b (List.range' 0 n2).attach)
      init (List.range' 0 n1).attach =
    List.foldl
      (fun b x =>
        List.foldl
          (fun b x_1 =>
            List.foldl
              (fun b x_2 => body b x x_1 x_2)
              b (List.range' 0 D))
          b (List.range' 0 n2))
      init (List.range' 0 n1) := by
  rw [show
    (fun (b : α) (x : { x // x ∈ List.range' 0 n1 }) =>
        List.foldl
          (fun b (x_1 : { x_1 // x_1 ∈ List.range' 0 n2 }) =>
            List.foldl
              (fun b (x_2 : { x_2 // x_2 ∈ List.range' 0 D }) =>
                body b (x : ℕ) (x_1 : ℕ) (x_2 : ℕ))
              b (List.range' 0 D).attach)
          b (List.range' 0 n2).attach) =
    fun (b : α) (x : { x // x ∈ List.range' 0 n1 }) =>
        List.foldl
          (fun b x_1 =>
            List.foldl
              (fun b x_2 => body b (x : ℕ) x_1 x_2)
              b (List.range' 0 D))
          b (List.range' 0 n2) from ?_]
  · exact List.foldl_attach
      (f := fun b x =>
        List.foldl
          (fun b x_1 =>
            List.foldl (fun b x_2 => body b x x_1 x_2) b (List.range' 0 D))
          b (List.range' 0 n2))
  · funext b x
    rw [show
      (fun (b : α) (x_1 : { x_1 // x_1 ∈ List.range' 0 n2 }) =>
        List.foldl
          (fun b (x_2 : { x_2 // x_2 ∈ List.range' 0 D }) =>
            body b (x : ℕ) (x_1 : ℕ) (x_2 : ℕ))
          b (List.range' 0 D).attach) =
      fun (b : α) (x_1 : { x_1 // x_1 ∈ List.range' 0 n2 }) =>
        List.foldl
          (fun b x_2 => body b (x : ℕ) (x_1 : ℕ) x_2)
          b (List.range' 0 D) from ?_]
    · exact List.foldl_attach
        (f := fun b x_1 =>
          List.foldl (fun b x_2 => body b (x : ℕ) x_1 x_2) b (List.range' 0 D))
    · funext b x_1
      exact List.foldl_attach
        (f := fun b x_2 => body b (x : ℕ) (x_1 : ℕ) x_2)

/-! ### Additive foldl as Finset sum -/

theorem foldl_add_eq_sum {α} [AddCommMonoid α] (f : Nat → α) (n : Nat) :
    List.foldl (fun (acc : α) (k : Nat) => acc + f k) 0 (List.range' 0 n) =
    ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Nat.zero_add]
    rw [ih, ← Finset.sum_range (fun i => f i), ← Finset.sum_range (fun i => f i)]
    exact (Finset.sum_range_succ (fun i => f i) n).symm

/-- Bridge from an additive `.attach` foldl over `List.range' 0 n` with a
bound-dependent body to a `Finset.sum` over `Fin n`.  The body's bound
proof depends on `x.property`, which after stripping is replaced by
`k.isLt`; the two proofs are interchangeable via proof irrelevance
because the body is wrapped in a `dif h : k < n` guard during the
stripping step. -/
theorem foldl_attach_bdep_eq_sum {α} [AddCommMonoid α] {n : ℕ}
    (f : (k : ℕ) → k < n → α) :
    ((List.range' 0 n).attach.foldl
      (fun (acc : α) (x : {a // a ∈ List.range' 0 n}) =>
        acc + f x.val
          (by have := List.mem_range'_1.mp x.property; grind)) 0 : α)
    = ∑ k : Fin n, f k.val k.isLt := by
  rw [show ((List.range' 0 n).attach.foldl
      (fun (acc : α) (x : {a // a ∈ List.range' 0 n}) =>
        acc + f x.val
          (by have := List.mem_range'_1.mp x.property; grind)) 0 : α)
    = ((List.range' 0 n).attach.foldl
      (fun (acc : α) (x : {a // a ∈ List.range' 0 n}) =>
        acc + (if h : x.val < n then f x.val h else 0)) 0 : α) from by
    apply foldl_body_congr
    intro x _ b
    have h : x.val < n := by
      have := List.mem_range'_1.mp x.property; grind
    simp [h]]
  rw [List.foldl_attach (l := List.range' 0 n)
    (f := fun acc k => acc + (if h : k < n then f k h else 0))]
  rw [foldl_add_eq_sum]
  congr 1; ext k
  simp [k.isLt]

end Properties.FrodoKEM.FoldlHelpers
