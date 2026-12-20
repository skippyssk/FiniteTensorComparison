/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Mathlib

@[expose] public section

/-!
# Powers against exponentials and logarithms

This file has the elementary inequalities by which an exponential outgrows every power, and a
logarithm is negligible, with explicit constants. They follow from `x ≤ 2 ^ x` and `log x ≤ x`,
applied to a fraction or a root of the argument. They serve to pass between polynomial and
exponential bounds, in the rules for growth scales (`Lib.Growth.Scale`) and in the effective
theorems. For example, a bound for `M` in which `log M` appears can be solved for `M`
(`Nat.le_of_le_mul_log_pow`), and the logarithm of a power of `x` is at most `x / a` plus a
constant (`Real.mul_log_le_div_add`).
-/

/-- A power `x ^ k` is at most `2 ^ (x * k)`, since `x ≤ 2 ^ x`. -/
theorem Nat.pow_le_two_pow_mul (x k : ℕ) : x ^ k ≤ 2 ^ (x * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

/-- If `2 x ≤ n`, then `exp x ≤ 2 ^ n`. This turns exponentials into powers of two. -/
theorem Real.exp_le_two_pow {x : ℝ} {n : ℕ} (le : 2 * x ≤ n) : exp x ≤ 2 ^ n :=
  have half_le : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc exp x ≤ exp (n * (1 / 2)) := exp_le_exp.2 (by linarith)
    _ ≤ exp (n * log 2) := by grw [half_le]
    _ = 2 ^ n := by rw [exp_nat_mul, exp_log two_pos]

/-- A power `c ^ m` of a number `c ≥ 0` is at most `exp (m c)`, as `c ≤ exp c`. -/
theorem Real.pow_le_exp_mul {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : c ^ m ≤ exp (m * c) :=
  (pow_le_pow_left₀ hc (by linarith [add_one_le_exp c]) m).trans_eq (exp_nat_mul ..).symm

/-- The natural logarithm of two is at most one. -/
theorem Real.log_two_le_one : log 2 ≤ 1 := by linarith [log_two_lt_d9]

/-- The logarithm is monotone on natural numbers. This includes zero, as `log 0 = 0`. -/
theorem Real.log_natCast_le_log_natCast {a b : ℕ} (le : a ≤ b) : log a ≤ log b := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simpa using log_natCast_nonneg b
  · gcongr

/-- The `k`-th power of `n + 1` is at most `k ^ k` times `2 ^ n`. -/
theorem Nat.add_one_pow_le_pow_self_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  obtain rfl | pos := k.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) k
    _ ≤ (k * 2 ^ (n / k)) ^ k := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = k ^ k * 2 ^ (n / k * k) := by ring
    _ ≤ k ^ k * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (n.div_mul_le_self k))

/-- The bound `n ^ 2 ≤ 2 ^ (n + 1)` is the case `k = 2` of the last one. -/
theorem Nat.sq_le_two_pow_succ : ∀ n : ℕ, n ^ 2 ≤ 2 ^ (n + 1)
  | 0 => by simp
  | n + 1 => (n.add_one_pow_le_pow_self_mul_two_pow 2).trans_eq (by ring)

/-- A number `M` that is at most `(B (log₂ M + 1)) ^ d`, with the logarithm rounded down, is at most
`(2 d B) ^ (2 d)`. This solves an implicit bound for `M` in which `log M` appears on the right. -/
theorem Nat.le_of_le_mul_log_pow {M B d : ℕ} (le : M ≤ (B * (Nat.log 2 M + 1)) ^ d) :
    M ≤ (2 * d * B) ^ (2 * d) := by
  rcases M.eq_zero_or_pos with rfl | M_pos
  · exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_right ?_ M_pos
  calc M * M ≤ (B * (Nat.log 2 M + 1)) ^ d * (B * (Nat.log 2 M + 1)) ^ d := Nat.mul_le_mul le le
    _ = B ^ (2 * d) * (Nat.log 2 M + 1) ^ (2 * d) := by rw [← pow_add, ← two_mul, mul_pow]
    _ ≤ B ^ (2 * d) * ((2 * d) ^ (2 * d) * M) := by
      grw [Nat.add_one_pow_le_pow_self_mul_two_pow, Nat.pow_log_le_self 2 M_pos.ne']
    _ = (2 * d * B) ^ (2 * d) * M := by ring

/-- **Logarithms are negligible.** For `x, c ≥ 0` and `a > 0`, we have
`c log x ≤ x / a + a c ^ 2`. -/
theorem Real.mul_log_le_div_add {x c a : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 < a) :
    c * log x ≤ x / a + a * c ^ 2 :=
  calc c * log x = 2 * c * log √x := by linear_combination -2 * c * log_sqrt hx
    _ ≤ 2 * c * √x := by grw [log_le_self (sqrt_nonneg x)]
    _ ≤ a * c ^ 2 + a⁻¹ * √x ^ 2 := two_mul_le_add_mul_sq ha
    _ = x / a + a * c ^ 2 := by rw [sq_sqrt hx, inv_mul_eq_div, add_comm]
