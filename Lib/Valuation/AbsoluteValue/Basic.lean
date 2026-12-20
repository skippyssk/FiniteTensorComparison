/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.Valuation.Congruence

@[expose] public section

/-!
# Nonarchimedean absolute values

This file translates between Mathlib's two descriptions of a nonarchimedean size on a field `K`: an
absolute value `v` with `v (a + b) ≤ max (v a) (v b)`, and a *real valuation*, that is, a
multiplicative valuation with values in `ℝ≥0`.

Such a `v` is a real valuation (`AbsoluteValue.toValuation`), and conversely
(`Valuation.toAbsoluteValue`). Its closed unit ball is a valuation ring
(`AbsoluteValue.valuationSubring`), whose valuation orders the elements as `v` does. A valuation
with archimedean values is equivalent to a real one (`Valuation.exists_isEquiv_real`), and
equivalent real valuations are positive powers of each other (`Valuation.IsEquiv.exists_rpow_eq`).
Balls about zero are closed under sums and differences. The exponent `AbsoluteValue.arch`, zero or
one, states the triangle inequality for archimedean and nonarchimedean absolute values at once.
These facts are used throughout for the places of number fields, for heights and for normed
lattices.
-/

namespace AbsoluteValue

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

open Real in
/-- In an algebraically closed field each `c` has a power `d` with a given rational exponent `r`:
all absolute values of `d` are those of `c`, raised to the power `r` (with `0 ^ r = 0` for
`r < 0`). -/
theorem _root_.IsAlgClosed.exists_apply_eq_rpow [IsAlgClosed K] (c : K) (r : ℚ) :
    ∃ d, ∀ v : AbsoluteValue K ℝ, v d = v c ^ (r : ℝ) :=
  -- For `r = m / n` take an `n`-th root of `c ^ m`.
  (IsAlgClosed.exists_pow_nat_eq (c ^ r.num) r.den_pos).imp fun d root v ↦ by
    simpa [Rat.cast_def, div_eq_mul_inv, rpow_intCast_mul, pow_rpow_inv_natCast] using
      congr(v $root ^ (r.den : ℝ)⁻¹)

/-! ### The triangle inequality -/

section Triangle

variable (w : AbsoluteValue K ℝ)

open Classical in
/-- The number `1` if `w` is archimedean, and `0` if not: the exponent with which constants enter
the triangle inequality, as in `|x + y| ≤ 2 ^ w.arch * max |x| |y|`. -/
noncomputable def arch : ℕ := if IsNonarchimedean w then 0 else 1

variable {w} in
/-- An absolute value with `|2| = 2` is archimedean. -/
theorem arch_eq_one (two : w 2 = 2) : w.arch = 1 :=
  ite_eq_right fun le ↦ by simpa [one_add_one_eq_two, two] using le 1 1

/-- If `|x| ≤ a ^ arch * B` and `|y| ≤ b ^ arch * B`, then `|x + y| ≤ (a + b) ^ arch * B`: the
constants add up if `w` is archimedean and play no role if not. -/
theorem add_le_add_pow_mul {x y : K} {a b B : ℝ} (hx : w x ≤ a ^ w.arch * B)
    (hy : w y ≤ b ^ w.arch * B) : w (x + y) ≤ (a + b) ^ w.arch * B := by
  unfold arch at *
  split_ifs at * with nonarchimedean
  · exact (nonarchimedean x y).trans (max_le hx hy)
  · linarith [w.add_le x y]

/-- The triangle inequality: `|x + y| ≤ max |x| |y|` if `w` is nonarchimedean, and twice that bound
if not. -/
theorem add_le_two_pow_arch_mul_max (x y : K) : w (x + y) ≤ 2 ^ w.arch * max (w x) (w y) := by
  rw [← one_add_one_eq_two]
  exact w.add_le_add_pow_mul (by simp) (by simp)

/-- If `|x|` and `|y|` are at most `B`, then so is `|x - y|`, up to the factor `2` if `w` is
archimedean. -/
theorem sub_le_two_pow_arch_mul {x y : K} {B : ℝ} (hx : w x ≤ B) (hy : w y ≤ B) :
    w (x - y) ≤ 2 ^ w.arch * B := by
  grw [sub_eq_add_neg, w.add_le_two_pow_arch_mul_max, w.map_neg, max_le hx hy]

/-- The **triangle inequality** for a finite sum: a sum of `n` terms of absolute value at most `B`
has absolute value at most `n ^ arch * B`. -/
theorem sum_le_card_pow_arch_mul {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ∈ s, w (x i) ≤ B) : w (∑ i ∈ s, x i) ≤ s.card ^ w.arch * B := by
  induction s using Finset.cons_induction with
  | empty => simpa using mul_nonneg (pow_nonneg le_rfl _) hB
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hx
    simpa [add_comm] using w.add_le_add_pow_mul (a := 1) (by simpa using hx.1) (ih hx.2)

/-- A natural number `n = 1 + ⋯ + 1` has absolute value at most `n` if `w` is archimedean, and at
most `1` if not. -/
theorem natCast_le_pow_arch (n : ℕ) : w n ≤ n ^ w.arch := by
  simpa using w.sum_le_card_pow_arch_mul (s := .range n) (x := 1) zero_le_one

/-- An integer `n` has absolute value at most `|n|` if `w` is archimedean, and at most `1` if
not. -/
theorem intCast_le_pow_arch (n : ℤ) : w n ≤ |(n : ℝ)| ^ w.arch := by
  grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch, Nat.cast_natAbs, Int.cast_abs]

end Triangle

/-! ### The valuation and the valuation ring -/

/-- A nonarchimedean absolute value as a valuation with values in `ℝ≥0`. -/
def toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) : Valuation R NNReal where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq v.map_zero
  map_one' := NNReal.eq v.map_one
  map_mul' a b := NNReal.eq (v.map_mul a b)
  map_add_le_max' := hv

@[simp] theorem coe_toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) (a : R) : (v.toValuation hv a : ℝ) = v a := rfl

/-- A real valuation of a field as an absolute value. It is nonarchimedean by `V.map_add`. -/
def _root_.Valuation.toAbsoluteValue (V : Valuation K NNReal) : AbsoluteValue K ℝ where
  toFun a := V a
  map_mul' a b := by simp
  nonneg' a := (V a).coe_nonneg
  eq_zero' a := by simp
  add_le' a b := IsNonarchimedean.add_le (fun a ↦ (V a).coe_nonneg) V.map_add

/-- A valuation with values in an archimedean ordered group is equivalent to a real one. This is a
consequence of **Hölder's theorem**, which embeds such a group in `ℝ`. -/
theorem _root_.Valuation.exists_isEquiv_real {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] (V : Valuation K Γ) : ∃ W : Valuation K NNReal, W.IsEquiv V := by
  let := ValuativeRel.ofValuation V
  have := Valuation.Compatible.ofValuation V
  obtain ⟨⟨f, mono⟩⟩ := ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean V
  exact ⟨(ValuativeRel.valuation K).map ⟨f, mono.monotone⟩,
    (Valuation.isEquiv_map_self_of_strictMono _ mono.injective).trans (ValuativeRel.isEquiv _ V)⟩

/-- The real valuation `a ↦ V a ^ c`, for a real valuation `V` and `c > 0`. -/
noncomputable def _root_.Valuation.rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    Valuation K NNReal :=
  V.map { NNReal.rpowMonoidHom c with
    map_zero' := NNReal.zero_rpow hc.ne'
    monotone' := NNReal.monotone_rpow_of_nonneg hc.le }

/-- A real valuation is equivalent to its positive powers. -/
theorem _root_.Valuation.isEquiv_rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    V.IsEquiv (V.rpow hc) :=
  fun _ _ ↦ (NNReal.rpow_le_rpow_iff hc).symm

/-- If two real valuations of a field are equivalent, then one is a positive power of the other. -/
theorem _root_.Valuation.IsEquiv.exists_rpow_eq {V W : Valuation K NNReal} (equiv : W.IsEquiv V) :
    ∃ (c : ℝ) (hc : 0 < c), W.rpow hc = V := by
  have equiv' : W.toAbsoluteValue.IsEquiv V.toAbsoluteValue := equiv
  obtain ⟨c, hc, power⟩ := isEquiv_iff_exists_rpow_eq.1 equiv'
  exact ⟨c, hc, Valuation.ext fun a ↦ NNReal.eq (congrFun power a)⟩

/-- The valuation ring of a nonarchimedean absolute value: its closed unit ball. -/
noncomputable def valuationSubring : ValuationSubring K := (v.toValuation hv).valuationSubring

/-- The valuation of the valuation ring of `v` is equivalent to `v`. -/
theorem isEquiv_toValuation : (v.valuationSubring hv).valuation.IsEquiv (v.toValuation hv) :=
  (v.toValuation hv).isEquiv_valuation_valuationSubring.symm

variable {v hv}

@[simp] theorem mem_valuationSubring {a : K} : a ∈ v.valuationSubring hv ↔ v a ≤ 1 := .rfl

/-- The valuation of the valuation ring of `v` orders the elements of `K` as `v` does. -/
theorem valuation_le_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a ≤ (v.valuationSubring hv).valuation b ↔ v a ≤ v b :=
  v.isEquiv_toValuation hv a b

theorem valuation_eq_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a = (v.valuationSubring hv).valuation b ↔ v a = v b :=
  (v.isEquiv_toValuation hv).eq_iff.trans NNReal.eq_iff

theorem valuation_lt_one_iff {a : K} : (v.valuationSubring hv).valuation a < 1 ↔ v a < 1 :=
  (v.isEquiv_toValuation hv).lt_one_iff_lt_one

theorem valuation_eq_one_iff {a : K} : (v.valuationSubring hv).valuation a = 1 ↔ v a = 1 :=
  (v.isEquiv_toValuation hv).eq_one_iff_eq_one.trans NNReal.eq_iff

/-- The units of the valuation ring are the elements of absolute value one. -/
theorem isUnit_iff_eq_one {a : v.valuationSubring hv} : IsUnit a ↔ v a = 1 :=
  ((v.valuationSubring hv).valuation_eq_one_iff a).trans valuation_eq_one_iff

/-! ### Consequences of the ultrametric inequality -/

/-- If the natural number `m` divides `n`, then `v n ≤ v m` for a nonarchimedean `v`. -/
theorem _root_.IsNonarchimedean.abs_natCast_le_of_dvd (hv : IsNonarchimedean v) {m n : ℕ}
    (dvd : m ∣ n) : v n ≤ v m :=
  (v.toValuation hv).map_natCast_le_of_dvd dvd

/-- A sum of two elements of an open ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_add_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a + b) < B :=
  (hv a b).trans_lt (max_lt ha hb)

/-- A sum of two elements of a closed ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_add_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a + b) ≤ B :=
  (hv a b).trans (max_le ha hb)

/-- A difference of two elements of a closed ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_sub_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_le ha (by rwa [v.map_neg])

/-- A difference of two elements of an open ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_sub_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a - b) < B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_lt ha (by rwa [v.map_neg])

/-- A finite sum of elements of a closed ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_sum_le_of_forall_le (hv : IsNonarchimedean v) {ι : Type*}
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun _ _ ↦ hv.abs_add_le) (by simpa) hf

end AbsoluteValue
