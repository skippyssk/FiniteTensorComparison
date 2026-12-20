/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Mathlib

@[expose] public section

/-!
# The tensor power trick

This file removes error terms from inequalities between real numbers. One applies an inequality to
the `n`-th power of an object, so that the main terms are multiplied by `n` while the error grows
more slowly, then divides by `n` and lets `n` tend to infinity. Precisely, if
`n a ≤ n b + o(n)` for arbitrarily large `n`, then `a ≤ b`
(`le_of_frequently_mul_le_add_of_isLittleO`). The error may be constant
(`le_of_frequently_mul_le_add`) or logarithmic (`le_of_frequently_nat_mul_le_add_log`). There are
variants for `n`-th powers (`le_of_forall_pow_le_pow_mul_exp`) and for quadratic polynomials
(`le_of_eventually_mul_sq_le`), characterisations of the logarithm
(`mul_log_eq_mul_log_of_pow_le_pow`) and of linear functions (`Real.eq_mul_of_superadditive`), and a
test for `a ≤ b` by the exponentials above `b` (`Real.le_of_forall_lt_exp`,
`Real.le_mul_exp_of_forall_lt_exp`).
An error that depends continuously on a small parameter is removed by `le_apply_zero`, and one whose
bounds can be halved by `Real.le_of_forall_le_half`.
These facts are used throughout, for instance for translation numbers
(`Lib.Combinatorics.TranslationNumber`) and for slopes of families of curves
(`New.Curves.CanonicalClass.FunctionField.KappaBound`).
-/

open Asymptotics Filter

/-- If `f` is continuous and `a ≤ f ε` for all `ε > 0`, then `a ≤ f 0`. -/
theorem le_apply_zero {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIciTopology α] {a : α}
    {f : ℝ → α} (le : ∀ ε > 0, a ≤ f ε) (hf : Continuous f := by fun_prop) : a ≤ f 0 :=
  ge_of_tendsto hf.continuousWithinAt (eventually_nhdsWithin_of_forall (s := .Ioi 0) le)

open Set in
/-- Let a function be bounded above on a set `K`. If each upper bound `M ≥ δ` on `K` can be improved
to the mean of `δ` and `M`, then the function is at most `δ` on `K`. -/
theorem Real.le_of_forall_le_half {α : Type*} {N : α → ℝ} {K : Set α} {δ : ℝ}
    (bounded : ∃ C, ∀ x ∈ K, N x ≤ C)
    (halves : ∀ M ≥ δ, (∀ x ∈ K, N x ≤ M) → ∀ x ∈ K, N x ≤ (δ + M) / 2) : ∀ x ∈ K, N x ≤ δ := by
  -- Otherwise the supremum `M` exceeds `δ` and is at most `(δ + M) / 2`.
  intro x hx
  by_contra! lt
  obtain ⟨M, bound, least⟩ := Real.exists_isLUB ⟨_, mem_image_of_mem N hx⟩
    (bounded.imp fun _ ↦ forall_mem_image.2)
  have M_gt : δ < M := lt.trans_le (bound ⟨x, hx, rfl⟩)
  have half : M ≤ (δ + M) / 2 :=
    least (forall_mem_image.2 (halves M M_gt.le (forall_mem_image.1 bound)))
  linarith

/-- A multiple of `log x` is at most `x` for large `x`. -/
theorem Real.eventually_mul_log_le_self (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x := by
  filter_upwards [(isLittleO_log_id_atTop.const_mul_left C).eventuallyLE,
    eventually_ge_atTop 0] with x le nonneg
  exact (le_abs_self _).trans (le.trans_eq (abs_of_nonneg nonneg))

section

variable {ι : Type*} {l : Filter ι} {r e : ι → ℝ} {a b c : ℝ} (hr : Tendsto r l atTop)
include hr

/-- **The tensor power trick.** Let `r i` tend to infinity along a filter, and let the error `e i`
be `o(r i)`. If `r i * a ≤ r i * b + e i` holds frequently, then `a ≤ b`. -/
theorem le_of_frequently_mul_le_add_of_isLittleO (he : e =o[l] r)
    (h : ∃ᶠ i in l, r i * a ≤ r i * b + e i) : a ≤ b := by
  -- Divide by `r i`. The quotient `e i / r i` tends to zero.
  have divided : ∃ᶠ i in l, a - b ≤ e i / r i :=
    h.mp ((hr.eventually_gt_atTop 0).mono fun i pos le => (le_div_iff₀ pos).2 (by linarith))
  exact sub_nonpos.1 (ge_of_tendsto_of_frequently he.tendsto_div_nhds_zero divided)

/-- If `r i` tends to infinity along a filter and `r i * a ≤ r i * b + c` holds frequently, then
`a ≤ b`. -/
theorem le_of_frequently_mul_le_add (h : ∃ᶠ i in l, r i * a ≤ r i * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add_of_isLittleO hr ((isLittleO_const_id_atTop c).comp_tendsto hr) h

end

/-- If `n a ≤ n b + c` for all natural numbers `n`, then `a ≤ b`. -/
theorem le_of_forall_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add tendsto_natCast_atTop_atTop (.of_forall h)

/-- If `n a ≤ n b + c + d log (n + 1)` for infinitely many natural numbers `n`, then `a ≤ b`. -/
theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  -- Multiply `a` and `b` by `x = n + 1`. The error is a constant plus `d log x`, which is `o(x)`.
  have shift : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have error : (fun x => a - b + c + d * Real.log x) =o[atTop] id :=
    (isLittleO_const_id_atTop _).add (Real.isLittleO_log_id_atTop.const_mul_left d)
  refine le_of_frequently_mul_le_add_of_isLittleO shift (error.comp_tendsto shift)
    (h.mono fun n le => ?_)
  simp only [Function.comp]
  linarith

/-- Let `M ≥ 1` and `N ≥ 2`. If the multiples `k a` and `j b` compare as the powers `M ^ k` and
`N ^ j` do, then `a : b = log M : log N`. So a monotone function of positive integers that turns
powers into multiples is a multiple of the logarithm. -/
theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (le : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (ge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  -- Enclose `M ^ k` between consecutive powers of `N`.
  have nonneg : 0 ≤ b := by simpa using le 0 1 (by simpa using hN.le)
  choose j lower upper using fun k => exists_nat_pow_near (Nat.one_le_pow k M hM) hN
  have log_ge (k : ℕ) : j k * Real.log N ≤ k * Real.log M := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (lower k))
  have log_le (k : ℕ) : k * Real.log M ≤ (j k + 1) * Real.log N := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (upper k).le)
  have value_le (k : ℕ) : k * a ≤ (j k + 1) * b := mod_cast le k _ (upper k).le
  -- So `k` times the two sides differ by at most `b log N`.
  apply le_antisymm <;> refine le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k => ?_
  · linear_combination Real.log N * value_le k + b * log_ge k
  · linear_combination Real.log N * ge _ k (lower k) + b * log_le k

open NNReal in
/-- Let `g ≥ 0` be superadditive on `[0, ∞)`, and let `g (r v) ≤ r g v` for arbitrarily large `r`.
Then `g` is linear. -/
theorem Real.eq_mul_of_superadditive {g : ℝ≥0 → ℝ} (nonneg : ∀ v, 0 ≤ g v)
    (le : ∀ s t, g s + g t ≤ g (s + t))
    (scaling : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v) (v : ℝ≥0) : g v = v * g 1 := by
  -- As in Fekete's lemma, fit many copies of one number into a large multiple of another.
  have multiples (d u : ℝ≥0) (n : ℕ) : n * g d ≤ g (n * d + u) := by
    induction n with
    | zero => simp [nonneg]
    | succ n ih =>
      simp only [n.cast_succ, add_one_mul, add_right_comm _ d]
      grw [← le, ← ih]
  -- The number `r a d` holds `n > r a - 1` multiples of `d`. Divide by `r`.
  have compare (a d : ℝ≥0) : a * g d ≤ g (a * d) := by
    refine le_of_frequently_mul_le_add (c := g d) (tendsto_coe_atTop.2 tendsto_id)
      (scaling.mono fun r scale => show r * (a * g d) ≤ r * g (a * d) + g d from ?_)
    let n := ⌊r * a⌋₊
    obtain ⟨u, eq⟩ : ∃ u, r * a = n + u := exists_add_of_le (Nat.floor_le zero_le)
    have lt : (r * a : ℝ) < n + 1 := mod_cast Nat.lt_floor_add_one (r * a)
    have fits : n * g d ≤ r * g (a * d) := by grw [← scale, ← mul_assoc, eq, add_mul, ← multiples]
    have near : r * a * g d ≤ (n + 1) * g d := mul_le_mul_of_nonneg_right lt.le (nonneg d)
    linear_combination near + fits
  -- Compare `v` with `1`, and `1` with `v`.
  refine le_antisymm ?_ (by simpa using compare v 1)
  obtain rfl | pos := eq_zero_or_pos v
  · simpa using le 0 0
  · simpa [pos.ne', inv_mul_le_iff₀, pos] using compare v⁻¹ v

/-- If `a n² ≤ b n² + c n + d` for all large natural numbers `n`, then `a ≤ b`. -/
theorem le_of_eventually_mul_sq_le {a b : ℝ} (c d : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, a * n ^ 2 ≤ b * n ^ 2 + c * n + d) : a ≤ b := by
  refine le_of_frequently_mul_le_add (c := c + |d|) tendsto_natCast_atTop_atTop
    (Eventually.frequently ?_)
  filter_upwards [h, (eventually_ge_atTop (1 : ℝ)).natCast_atTop] with n le one_le
  nlinarith [le_abs_self d, abs_nonneg d]

/-- If `y ≥ 0` and `x ^ n ≤ y ^ n * exp c * (n + 1) ^ d` for all natural numbers `n > 0`, then
`x ≤ y`: a polynomial factor disappears on taking `n`-th roots. -/
theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have y_pos : 0 < y := hy.lt_of_ne fun zero => hx.not_ge (by simpa [← zero] using h 1)
  rw [← Real.log_le_log_iff hx y_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d)
    ((eventually_gt_atTop 0).frequently.mono fun n pos => ?_)
  simpa [Real.log_mul, y_pos.ne', add_assoc] using Real.log_le_log (by positivity) (h n pos)

/-- To prove `a ≤ b` for `b ≥ 0`, it suffices to bound `a` by the exponentials above `b`. -/
theorem Real.le_of_forall_lt_exp {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, b < exp x → a ≤ exp x) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun y lt => by
    simpa only [exp_log (hb.trans_lt lt), lt, forall_const] using h (log y)

/-- To prove `a ≤ b * exp c` for `b ≥ 0`, it suffices to bound `a` by `exp (c + x)` for the
exponentials `exp x` above `b`. -/
theorem Real.le_mul_exp_of_forall_lt_exp {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, b < exp x → a ≤ exp (c + x)) : a ≤ b * exp c :=
  (div_le_iff₀ (exp_pos c)).1 <| le_of_forall_lt_exp hb fun x lt => by
    simpa [div_le_iff₀' (exp_pos c), exp_add] using h x lt
