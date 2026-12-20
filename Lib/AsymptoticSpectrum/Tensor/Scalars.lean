/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.NumberField.House.Bounds
public import Lib.Valuation.AbsoluteValue.Basic

@[expose] public section

/-!
# Scalars for tensors

The tensors of steps 1 and 2 (Seed, Geodesic functional) have algebraic integers as entries, and
step 2 also extends them to non-archimedean valued rings. This file defines one class for both kinds
of scalars, so that tensors are compared in one way over both. A `ValuedSeminormedRing` is a
ring with two sizes, a non-archimedean absolute value `abv` and a ring seminorm `‖·‖`. An array `S`
is compared with arrays `R j` by inequalities `abv (φ S) ≤ C * ‖φ‖ ^ δ * max (abv (φ (R j)))` for
all linear forms `φ`, where `‖φ‖ ≥ 1` bounds the sum of the seminorms of the coefficients
(`ImagesInHull` in `New.Seed.Tensor.Hull`).

* On the ring of integers `𝓞 K` of a number field, `abv` is trivial, so it only tells zero from
  nonzero (`forall_abv_lt_exp_iff`). The seminorm is the house, the largest absolute value of a
  conjugate; it gives the archimedean term of Liouville's inequality in step 2.
* On a valued ring, `abv` is the given valuation, which may vanish on a prime ideal. The seminorm
  is zero, so all linear forms are treated alike in a comparison.
-/

namespace Tensor

/-- A seminormed ring with a valuation, written as a non-archimedean absolute value. The two sizes
are unrelated. The two examples are a valued ring with the zero seminorm, and a ring of algebraic
integers with the trivial absolute value and the house as norm. The seminorm measures the linear
forms by which tensors are compared. -/
class ValuedSeminormedRing (K : Type) extends SeminormedCommRing K where
  /-- The non-archimedean absolute value of the scalars. -/
  abv (K) : Valuation K NNReal
  /-- The seminorm of `1` is at most one; it is zero on a valued ring. -/
  norm_one_le : ‖(1 : K)‖ ≤ 1

export ValuedSeminormedRing (abv)

/-- By the ultrametric inequality, integers have absolute value at most one. -/
@[simp] theorem abv_intCast_le_one {K : Type} [ValuedSeminormedRing K] (n : ℤ) :
    abv K n ≤ 1 :=
  intCast_mem (abv K).integer n

open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical House in
/-- The ring of integers of a number field carries the trivial absolute value. The norm is the
house, the largest absolute value of a conjugate. -/
noncomputable scoped instance : ValuedSeminormedRing (𝓞 K) where
  __ := House.normedCommRing
  abv := 1
  norm_one_le := norm_one.le

/-- For the trivial absolute value a comparison of sizes is a test of vanishing. The inequality
`|s| exp (-x) ≤ max |z j| exp (-y j)`, written with a real threshold `t`, holds if and only if `s`
vanishes whenever the `z j` with `y j ≤ x` do. -/
theorem forall_abv_lt_exp_iff {J : Type} {z : J → 𝓞 K} {y : J → ℝ} {s : 𝓞 K} {x : ℝ} :
    (∀ t, (∀ j, abv (𝓞 K) (z j) < Real.exp (y j + t)) → abv (𝓞 K) s < Real.exp (x + t)) ↔
      ((∀ j, y j ≤ x → z j = 0) → s = 0) := by
  -- A bound that is at most one says that a number vanishes, and a larger bound says nothing.
  classical
  have lt_iff (a : 𝓞 K) (t : ℝ) : abv (𝓞 K) a < Real.exp t ↔ (t ≤ 0 → a = 0) := by
    by_cases ha : a = 0 <;> simp [abv, Valuation.one_apply_of_ne_zero, Real.exp_pos, ha]
  simp only [lt_iff]
  exact ⟨fun bound => by simpa using bound (-x),
    fun vanishes t small le => vanishes fun j cheap => small j (by linarith)⟩

end Tensor
