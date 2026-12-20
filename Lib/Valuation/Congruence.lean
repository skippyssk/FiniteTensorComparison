/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.CommAlg.Generators

@[expose] public section

/-!
# Congruences for a valuation

This file has the elementary estimates that take the place of calculation modulo an ideal.
Throughout, `v` is a multiplicative valuation on a commutative ring or a field, written `|x|`. An
element is *integral* if `|x| ≤ 1` and a *unit* if `|x| = 1`.

Congruences can be multiplied (`map_mul_sub_mul_lt`), and the units congruent to one form a group
(`higherUnits`). For close `x`, `y` the linear term gives `|xⁿ - yⁿ|` (`map_pow_sub_pow`). Hence an
`n`-th root of unity `ξ ≠ 1` satisfies `|n| ≤ |ξ - 1|`, so if `n` is a unit, the
`n`-th roots of unity have distinct residues (`eq_of_pow_eq_one_of_map_sub_lt_one`), and a
multiplicative map that acts as `x ↦ x ^ q` on residues and exactly so on a unit `t ^ n` does the
same on `t` (`apply_eq_pow_of_pow`). The values of integers and of factorials are also estimated.
The results are used for extensions of places, inertia groups and ray class groups; they apply to
valuation rings through `O.valuation`, and to ultrametric norms and absolute values through
`NormedField.valuation` and `toValuation`.
Two facts that do not use the ultrametric inequality come first, for valuations and absolute values
at once.
-/

/-! ### Facts common to valuations and absolute values -/

instance {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] :
    NonnegHomClass (Valuation R Γ) R Γ := ⟨fun _ _ ↦ zero_le⟩

section Size

variable {F K Γ ι : Type*} [Field K] [GroupWithZero Γ] [LinearOrder Γ] [FunLike F K Γ]
  [MonoidWithZeroHomClass F K Γ] [NonnegHomClass F K Γ] (v : F)

/-- A non-zero finite family has a non-zero member of largest size, for a valuation or an absolute
value `v`. -/
theorem exists_ne_zero_forall_map_le [Finite ι] {c : ι → K} (hc : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ i, v (c i) ≤ v (c j) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, largest⟩ := Finite.exists_max fun i ↦ v (c i)
  have pos : 0 < v (c i) := (apply_nonneg v _).lt_of_ne' ((map_ne_zero v).2 hi)
  exact ⟨j, (map_ne_zero v).1 (pos.trans_le (largest i)).ne', largest⟩

/-- A root of unity has size one, for a valuation or an absolute value `v`. -/
theorem map_eq_one_of_pow_eq_one [ZeroLEOneClass Γ] [PosMulStrictMono Γ] {n : ℕ} (hn : n ≠ 0)
    {x : K} (hx : x ^ n = 1) : v x = 1 :=
  (pow_eq_one_iff_of_nonneg (apply_nonneg v x) hn).1 (by rw [← map_pow, hx, map_one])

end Size

namespace Valuation

section Elements

variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}

/-! ### Values of rational integers -/

/-- Rational integers have value at most one. -/
theorem map_intCast_le_one (n : ℤ) : v n ≤ 1 := intCast_mem v.integer n

/-- Algebraic integers have value at most one. -/
theorem le_one_of_isIntegral {x : R} (hx : IsIntegral ℤ x) : v x ≤ 1 :=
  (integer.integers v).mem_of_integral hx.tower_top

/-- If `m` divides `n`, then `|n| ≤ |m|`. -/
theorem map_natCast_le_of_dvd {m n : ℕ} (dvd : m ∣ n) : v n ≤ v m := by
  simpa using (integer.integers v).le_of_dvd (Nat.cast_dvd_cast dvd)

/-- A divisor of a natural number of value one has value one. -/
theorem map_natCast_eq_one_of_dvd {m n : ℕ} (dvd : m ∣ n) (unit : v n = 1) : v m = 1 :=
  le_antisymm (natCast_mem v.integer m) (unit.ge.trans (v.map_natCast_le_of_dvd dvd))

/-- If the integers `a` and `b` are coprime and `|a| < 1`, then `|b| = 1`. -/
theorem map_intCast_eq_one_of_isCoprime {a b : ℤ} (coprime : IsCoprime a b) (lt : v a < 1) :
    v b = 1 := by
  -- The two generate the unit ideal, so one of them has value one.
  simpa [lt.ne] using
    v.exists_eq_one_of_mem_span v.map_intCast_le_one (Ideal.mem_span_pair.2 coprime) (by simp)

/-- In residue characteristic `p`, a natural number has value one if and only if `p` does not divide
it. -/
theorem map_natCast_eq_one_iff {p : ℕ} (prime : p.Prime) (lt : v p < 1) {n : ℕ} :
    v n = 1 ↔ ¬ p ∣ n :=
  ⟨fun unit dvd ↦ lt.ne (v.map_natCast_eq_one_of_dvd dvd unit), fun not_dvd ↦ mod_cast
    v.map_intCast_eq_one_of_isCoprime (prime.coprime_iff_not_dvd.2 not_dvd).isCoprime (mod_cast lt)⟩

/-- In residue characteristic `p`, a natural number `m` that is not divisible by `p ^ (k + 1)` has
at most `k` factors `p`, so `|p| ^ k ≤ |m|`. -/
theorem pow_le_map_natCast {p k m : ℕ} (prime : p.Prime) (lt : v p < 1)
    (not_dvd : ¬ p ^ (k + 1) ∣ m) : v p ^ k ≤ v m := by
  obtain ⟨e, s, coprime, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m)
    (fun zero ↦ not_dvd (by simp [zero])) p prime.ne_one
  have e_le : e ≤ k := not_lt.1 fun lt ↦ not_dvd ((pow_dvd_pow p lt).mul_right s)
  simpa [(v.map_natCast_eq_one_iff prime lt).2 coprime] using
    pow_le_pow_right_of_le_one' lt.le e_le

/-- If the natural number `m` is not a unit at `v`, then `|m| ^ n ≤ |n!|`. -/
theorem pow_le_map_factorial {m : ℕ} (hm : v m ≠ 1) (n : ℕ) : v m ^ n ≤ v n.factorial := by
  induction m using induction_on_primes with
  | zero => cases n <;> simp
  | one => simp at hm
  | prime_mul l m hl ih =>
    obtain unit | lt := (show v l ≤ 1 from natCast_mem v.integer l).eq_or_lt
    · -- If `l` is a unit, then `v (l * m) = v m`.
      simp_all
    -- Otherwise use that `l` occurs at most `n` times in `n!`.
    have few : n.factorial.factorization l < n + 1 :=
      Nat.lt_succ_of_le ((Nat.factorization_factorial_le_div_pred hl n).trans (Nat.div_le_self ..))
    grw [v.map_natCast_le_of_dvd (dvd_mul_right l m), v.pow_le_map_natCast hl lt
      (mt (hl.pow_dvd_iff_le_factorization n.factorial_ne_zero).1 few.not_ge)]

/-! ### Products and powers of congruences -/

/-- Congruences can be multiplied: modulo the maximal ideal, if `x' ≡ x` and `y' ≡ y`, where `x` and
`y` are integral, then `x' y' ≡ x y`. -/
theorem map_mul_sub_mul_lt {x x' y y' : R} (hx : v (x' - x) < 1) (hy : v (y' - y) < 1)
    (x_le : v x ≤ 1) (y_le : v y ≤ 1) : v (x' * y' - x * y) < 1 := by
  have y'_le : v y' ≤ 1 := by simpa using v.map_add_le hy.le y_le
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  exact v.map_add_lt (by grw [map_mul, y'_le, mul_one, hx]) (by grw [map_mul, x_le, one_mul, hy])

/-- If the `y i` are integral and `|x i - y i| < 1` for all `i`, then the difference of the two
products has value less than one. -/
theorem map_prod_sub_prod_lt {s : Finset ι} {x y : ι → R}
    (close : ∀ i ∈ s, v (x i - y i) < 1 ∧ v (y i) ≤ 1) :
    v (∏ i ∈ s, x i - ∏ i ∈ s, y i) < 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    obtain ⟨⟨lt, le⟩, rest⟩ := (Finset.forall_mem_cons ..).1 close
    simpa using v.map_mul_sub_mul_lt lt (ih rest) le (prod_mem (S := v.integer) (rest · · |>.2))

/-- If `b` is integral and `|a - b| < 1`, then `|aⁿ - bⁿ| < 1`. -/
theorem map_pow_sub_pow_lt {a b : R} (lt : v (a - b) < 1) (le : v b ≤ 1) (n : ℕ) :
    v (a ^ n - b ^ n) < 1 := by
  simpa using v.map_prod_sub_prod_lt (s := .range n) fun _ _ ↦ ⟨lt, le⟩

/-- Let `A` map into the integral elements. If `|z i - a i| < 1` for a point `a` over `A`, then
`|P(z) - P(a)| < 1` for every polynomial `P` over `A`. -/
theorem map_aeval_sub_eval_lt_one {A : Type*} [CommRing A] [Algebra A R]
    (integral : ∀ a, v (algebraMap A R a) ≤ 1) {z : ι → R} {a : ι → A}
    (close : ∀ i, v (z i - algebraMap A R (a i)) < 1) (P : MvPolynomial ι A) :
    v (P.aeval z - algebraMap A R (P.eval a)) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simpa [add_sub_add_comm] using v.map_add_lt hP hQ
  | mul_X P i hP => simpa using v.map_mul_sub_mul_lt hP (close i) (integral _) (integral _)

/-- Congruences can be divided: modulo the maximal ideal, if `x b ≡ y c` and `b ≡ c`, where `y` is
integral and `c` is a unit, then `x ≡ y`. -/
theorem map_sub_lt_one_of_map_mul_sub_mul_lt_one {x y b c : R} (hy : v y ≤ 1) (hc : v c = 1)
    (hbc : v (b - c) < 1) (hxy : v (x * b - y * c) < 1) : v (x - y) < 1 := by
  have hb : v b = 1 := (v.map_eq_of_sub_lt (hbc.trans_eq hc.symm)).trans hc
  calc v (x - y) = v ((x - y) * b) := by simp [hb]
    _ = v (x * b - y * c - y * (b - c)) := by ring_nf
    _ < 1 := v.map_sub_lt hxy (by simpa using Right.mul_lt_one_of_le_of_lt hy hbc)

/-- The higher unit group of level `r`: the elements `u` with `|u| = 1` and `|u - 1| ≤ r`. -/
def higherUnits (v : Valuation K Γ) (r : Γ) : Subgroup Kˣ where
  carrier := {u | v u = 1 ∧ v (u - 1) ≤ r}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    calc v (↑(a * b) - 1) = v (a * (b - 1) + (a - 1)) := by simp [mul_sub]
      _ ≤ r := v.map_add_le (by simpa [ha.1] using hb.2) ha.2
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_⟩
    calc v (↑a⁻¹ - 1) = v ((1 - a) / a) := by simp [sub_div]
      _ ≤ r := by simpa [ha.1, v.map_sub_swap 1] using ha.2

/-- For `r < 1` the condition `|u - 1| ≤ r` alone defines the higher unit group. -/
theorem mem_higherUnits (v : Valuation K Γ) (lt : r < 1) {u : Kˣ} :
    u ∈ v.higherUnits r ↔ v (u - 1) ≤ r :=
  and_iff_right_of_imp fun close ↦ by simpa using v.map_one_add_of_lt (close.trans_lt lt)

/-- The higher unit group of level `r = 1` is the group of all units. The level is a radius, not
the exponent `n` of the classical `U⁽ⁿ⁾`. -/
theorem mem_higherUnits_one (v : Valuation K Γ) {u : Kˣ} : u ∈ v.higherUnits 1 ↔ v u = 1 :=
  and_iff_left_of_imp fun unit ↦ v.map_sub_le unit.le v.map_one.le

/-- Let `w ∘ f` and `v` order the elements of `K` in the same way. Then `f u` is a unit congruent
to one modulo the natural number `c` at `w` if and only if `u` is so at `v`. -/
theorem map_mem_higherUnits_iff {L Γ' : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ']
    {f : K →+* L} {w : Valuation L Γ'} {v : Valuation K Γ}
    (equiv : ∀ x y, w (f x) ≤ w (f y) ↔ v x ≤ v y) {u : Kˣ} {c : ℕ} :
    u.map f ∈ w.higherUnits (w c) ↔ u ∈ v.higherUnits (v c) :=
  and_congr (IsEquiv.eq_one_iff_eq_one (v₁ := w.comap f) equiv) (by simpa using equiv (u - 1) c)

/-! ### Roots of unity -/

/-- If `|x - y| < |n| |y|`, then `xⁿ - yⁿ` has the value of its linear term `n yⁿ⁻¹ (x - y)`. -/
theorem map_pow_sub_pow (v : Valuation K Γ) {n : ℕ} {x y : K} (lt : v (x - y) < v n * v y) :
    v (x ^ n - y ^ n) = v n * v y ^ (n - 1) * v (x - y) := by
  -- Write `x = y (1 + t)` with `|t| < |n|`. Then `(1 + t)ⁿ - 1 = t (n + t c)` with `c` integral.
  have hy : y ≠ 0 := fun zero ↦ by simp [zero] at lt
  obtain ⟨t, rfl⟩ : ∃ t, x = y * (1 + t) := ⟨x / y - 1, by field⟩
  replace lt : v t < v n := by simpa [mul_add, mul_comm, v.pos_iff.2 hy] using lt
  lift t to v.integer using lt.le.trans (natCast_mem v.integer n)
  obtain ⟨c, eq⟩ := sq_dvd_add_pow_sub_sub t 1 n
  have factor : (1 + t : K) ^ n - 1 = (n + t * c) * t := by
    norm_cast
    linear_combination eq
  have leading : v (n + t * c) = v n :=
    v.map_add_eq_of_lt_left (by simpa using mul_lt_of_lt_of_le_one lt c.2)
  have pos : n ≠ 0 := fun zero ↦ by simp [zero] at lt
  rw [mul_pow, ← mul_sub_one, ← mul_sub_one, factor, ← pow_sub_one_mul pos y]
  simp [leading, mul_assoc, mul_left_comm]

/-- Distinct `n`-th roots `x`, `y` of one number satisfy `|n| |y| ≤ |x - y|`. -/
theorem map_natCast_mul_le_map_sub (v : Valuation K Γ) {n : ℕ} {x y : K} (pow_eq : x ^ n = y ^ n)
    (ne : x ≠ y) : v n * v y ≤ v (x - y) := by
  -- Otherwise `xⁿ - yⁿ = 0` has the value of its linear term, which is not zero.
  by_contra! lt
  simpa [pow_eq, sub_eq_zero, ne, (mul_ne_zero_iff.1 lt.ne_zero)] using v.map_pow_sub_pow lt

/-- If `|n| = 1 ≤ |y|`, `xⁿ = yⁿ` and `|x - y| < 1`, then `x = y`. -/
theorem eq_of_pow_eq_pow_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {x y : K}
    (hy : 1 ≤ v y) (pow_eq : x ^ n = y ^ n) (close : v (x - y) < 1) : x = y := by
  by_contra ne
  have far : v y ≤ v (x - y) := by simpa [unit] using v.map_natCast_mul_le_map_sub pow_eq ne
  exact close.not_ge (hy.trans far)

/-- Let a multiplicative map `σ` act as `x ↦ x ^ q` modulo the maximal ideal, and let `|n| = 1`. If
`t ^ n` is a unit and `σ` raises it to the power `q` exactly, then it does the same with `t`. -/
theorem apply_eq_pow_of_pow (v : Valuation K Γ) {F : Type*} [FunLike F K K] [MonoidHomClass F K K]
    {σ : F} {q n : ℕ} {t : K} (acts : ∀ x, v x ≤ 1 → v (σ x - x ^ q) < 1)
    (tame : v n = 1) (unit : v (t ^ n) = 1) (on_pow : σ (t ^ n) = (t ^ n) ^ q) :
    σ t = t ^ q := by
  -- Both sides are `n`-th roots of the same unit, and they are congruent.
  rw [map_pow, pow_eq_one_iff_left fun zero ↦ by simp [zero] at tame] at unit
  have same_pow : σ t ^ n = (t ^ q) ^ n := by rw [← map_pow, on_pow, pow_right_comm]
  exact v.eq_of_pow_eq_pow_of_map_sub_lt_one tame (by simp [unit]) same_pow (acts t unit.le)

/-- If `|n| = 1`, then two `n`-th roots of unity with `|ξ - ζ| < 1` are equal. -/
theorem eq_of_pow_eq_one_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {ξ ζ : K}
    (hξ : ξ ^ n = 1) (hζ : ζ ^ n = 1) (close : v (ξ - ζ) < 1) : ξ = ζ :=
  have hn : n ≠ 0 := fun zero ↦ by simp [zero] at unit
  v.eq_of_pow_eq_pow_of_map_sub_lt_one unit (map_eq_one_of_pow_eq_one v hn hζ).ge
    (by rw [hξ, hζ]) close

open Finset Polynomial in
/-- An approximate root of unity is close to a true one. If `ζ` is a primitive `n`-th root of unity
and the unit `x` has `|xⁿ - 1| ≤ r |n|`, then `|x - ζⁱ| ≤ r` for some `i < n`. -/
theorem exists_map_sub_pow_le_of_isPrimitiveRoot (v : Valuation K Γ) {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {x : K} (unit : v x = 1) (close : v (x ^ n - 1) ≤ r * v n) :
    ∃ i : Fin n, v (x - ζ ^ i.1) ≤ r := by
  -- Differentiate `Xⁿ - 1 = ∏ (X - ζʲ)` at `x`: the products `G i` of all factors but one add up
  -- to `n xⁿ⁻¹`. So the largest of them has value at least `|n|`.
  have factors := X_pow_sub_C_eq_prod hζ (NeZero.pos n) (one_pow n)
  let G (i : ℕ) := ∏ j ∈ (range n).erase i, (x - ζ ^ j)
  have total : n * x ^ (n - 1) = ∑ i ∈ range n, G i := by
    simpa [derivative_prod_finset, derivative_X_pow, eval_finsetSum, eval_prod, -map_pow] using
      congr(eval x (derivative $factors))
  obtain ⟨i, lt, largest⟩ := (range n).exists_max_image (v <| G ·) (by simp [NeZero.ne])
  refine ⟨⟨i, mem_range.1 lt⟩, le_of_mul_le_mul_right (close.trans' ?_) (v.pos_iff.2 hζ.neZero'.ne)⟩
  calc v (x - ζ ^ i) * v n = v (x - ζ ^ i) * v (∑ i ∈ range n, G i) := by simp [← total, unit]
    _ ≤ v (x - ζ ^ i) * v (G i) := by grw [v.map_sum_le largest]
    _ = v (∏ j ∈ range n, (x - ζ ^ j)) := by rw [← map_mul, mul_prod_erase _ (x - ζ ^ ·) lt]
    _ = v (x ^ n - 1) := by simpa [eval_prod] using congr(v (eval x $factors.symm))

end Elements

end Valuation

/-! ### Valuation rings -/

/-- In a valued field, `|a| ≤ |b|` if and only if `a` is an integral multiple of `b`. -/
theorem Valuation.le_iff_exists_mul_eq {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {a b : K} : v a ≤ v b ↔ ∃ c, v c ≤ 1 ∧ c * b = a := by
  simpa [ValuationSubring.valuation_le_iff] using v.isEquiv_valuation_valuationSubring a b

/-- For `n ≠ 0`, a valuation ring contains `x ^ n` if and only if it contains `x`. -/
theorem ValuationSubring.pow_mem_iff {K : Type*} [Field K] (O : ValuationSubring K) {x : K} {n : ℕ}
    (hn : n ≠ 0) : x ^ n ∈ O ↔ x ∈ O := by
  simp only [← O.valuation_le_one_iff, map_pow, pow_le_one_iff hn]

/-- In a valuation ring, `a` divides `b` if and only if `|b| ≤ |a|`. -/
theorem ValuationSubring.dvd_iff_valuation_le {K : Type*} [Field K] (O : ValuationSubring K)
    {a b : O} : a ∣ b ↔ O.valuation b ≤ O.valuation a := by
  simp [O.valuation_le_iff, dvd_iff_exists_eq_mul_left, Subtype.ext_iff, eq_comm]

/-- The product of an element of `O` and an element of value less than one has value less than
one. -/
theorem ValuationSubring.valuation_mul_lt_one {K : Type*} [Field K] {O : ValuationSubring K}
    {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact Right.mul_lt_one_of_le_of_lt ((O.valuation_le_one_iff x).2 hx) hy
