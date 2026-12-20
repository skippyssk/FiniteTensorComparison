/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.Analysis.TensorPowerTrick
public import Lib.Growth.Logarithm
public import New.Seed.Tensor.Hull

@[expose] public section

/-!
# Asymptotic restriction of tensors with log bounds

This file defines *asymptotic restriction* `≼`, read "lies below", on which steps 1 and 2 rest:
functionals (`Tensor.Functional`) are the multiplicative functions of tensors that are monotone for
it. An *image* of a tensor results from applying 0-1 matrices to its legs, and images are compared
after any merging of legs, the same on both sides. The relation is that of `Hull` for `k`-th powers,
with a loss `o(k)`. The stages in the head of `Hull` become the following.

* *Field, trivial absolute value, seminorm zero.* `S ≼ T` says that each image of the Kronecker
  power `Sᵏ` lies in the span of `exp o(k)` images of `Tᵏ`. For matrices this gives
  `(rank S)ᵏ ≤ exp o(k) (rank T)ᵏ`, so `rank S ≤ rank T`.
* *Alternatives and log bounds.* The powers of an entrywise sum of `S` and `T` expand into mixed
  products. So the right side is a set `B` of pairs `(T, y)`, whose members are multiplied `k` at a
  time, and the left side is a pair `(S, x)`. In the span only products whose *log bounds* `y` have
  a sum at most `k x + o(k)` may be used. So `≼` is not an order but an implication: `F T ≤ exp y`
  for all `(T, y) ∈ B` gives `F S ≤ exp x`.
* *Mass and absolute values.* "In the span" becomes
  `|φ S'| / exp (k x) ≤ exp o(k) * ‖φ‖ ^ ε * max |φ R| / exp y` for each `ε > 0` and all linear
  forms `φ` of mass at most `‖φ‖ ≥ 1`, where `S'` is the image of `Sᵏ` and the `R` are those of the
  products. Forms of mass `exp O(k)` are tested fully, much larger ones hardly at all. Liouville's
  argument proves no more, as the archimedean term of the product formula grows with `φ`; it first
  gives a fixed exponent `δ` in place of `ε` (`Geodesic.ValuedPoints.AdelicLogBounds`).

In Lean, `ImagesInHull` is the inequality for one `k`, and `IsAsympRestriction δ B C` the asymptotic
form for two sets and the exponent `δ`. The notation `p ≼ C` is its case `δ = 0`, `B = {p}`. Pairs
are written additively: `p + u` is the Kronecker product, with log bounds added, `m • p` a power,
`0` the scalar `1` with the log bound `0`, and `k • B` the set of products of `k` members of `B`.
Main results: the five laws on which the duality of `Duality` rests.

1. If `S ≤ T` (images of `S` are images of `T`) and `y ≤ x`, then `(S, x) ≼ {(T, y)}`
(`isAsympRestriction_of_le`).
2. If `p ≼ C` and `q ≼ C'` for all `q ∈ C`, then `p ≼ C'` (`IsAsympRestriction.trans`).
3. If `p ≼ B`, then `p + u ≼ B + u` (`IsAsympRestriction.add_right`).
4. If `m > 0`, then `p ≼ {0, m • p}` (`isAsympRestriction_zero_nsmul`), so bounds pass from a power
to its root.
5. If `p ≼ B`, then `p ≼ B'` for some finite `B' ⊆ B` (`IsAsympRestriction.exists_finite`) and for
each `B' ⊇ B` (`IsAsympRestriction.mono`).
-/

open Finset Filter Real NumberField
open scoped Pointwise

/-! ### Sums of `k` members of a set

For classes of tensors these sums are Kronecker products. -/

section Sumsets

variable {M : Type*} [AddCommMonoid M] {B U : Set M} {n : ℕ} {p : M}

theorem Set.Finite.nsmul (hB : B.Finite) (n : ℕ) : (n • B).Finite := by
  induction n <;> simp [succ_nsmul, Set.Finite.add, *]

/-- A sum of `n` members of `B ∪ U` is a sum of `k` members of `B` and `n - k` members of `U`. -/
theorem Set.exists_mem_add_of_mem_nsmul_union (hp : p ∈ n • (B ∪ U)) :
    ∃ k j, k + j = n ∧ p ∈ k • B + j • U := by
  classical
  obtain ⟨f, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 hp
  refine ⟨_, _, (card_filter_add_card_filter_not (f · ∈ B)).trans (card_fin n), ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (f · ∈ B), ← sum_const, ← sum_const]
  exact Set.add_mem_add (Set.finsetSum_mem_finsetSum _ _ _ (by simp))
    (Set.finsetSum_mem_finsetSum _ _ _ fun l hl => (mem l).resolve_left (mem_filter.1 hl).2)

/-- Conversely, a sum of `k` members of `B` and `j` members of `U` is a sum of `k + j` members of
`B ∪ U`. -/
theorem Set.nsmul_add_nsmul_subset {k j : ℕ} : k • B + j • U ⊆ (k + j) • (B ∪ U) := by
  grw [add_nsmul]
  gcongr <;> simp

end Sumsets

namespace Tensor

open TensorClass

variable {K : Type} [ValuedSeminormedRing K] {V W : Type} {δ δ' ε x : ℝ} {m : ℕ}
  {a : TensorClass K V} {p q : TensorClass K V × ℝ} {B C C' U U' : Set (TensorClass K V × ℝ)}

/-! ### Asymptotic restriction of products -/

variable (δ B C) in
/-- The set `B` is an *asymptotic restriction* of `C`, with the exponent `δ`. The members of `B` and
`C` are pairs of a class of tensors and a log bound, and `k • B` is the set of all products of `k`
members of `B`, log bounds being added. The condition: there is a finite subset `C'` of `C` such
that the images of each member of `k • B` lie in the hull (`ImagesInHull`) of images of members of
`k • C'`, with any exponent above `δ` and a loss `o(k)`. For `δ = 0` and `B = {p}` this is `p ≼ C`;
positive exponents come from the product formula (`AdelicLogBounds`). -/
def IsAsympRestriction : Prop := ∃ C' ⊆ C, C'.Finite ∧
  ∀ ε > 0, ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C')

/-- **Asymptotic restriction** `p ≼ B`, after Strassen, with log bounds and alternatives; the head
of the file builds it up in stages. The relation `(S, x) ≼ B` says: there is a finite subset of `B`
such that for each `ε > 0` there is `D` such that each image `S'` of each power `Sᵏ` has at most
`exp (ε k + D)` images `R` of products of `k` members of this subset, with log bounds of sum `y`,
and

`|φ S'| / exp (k x) ≤ exp (ε k + D) * ‖φ‖ ^ ε * max |φ R| / exp y`

for all linear forms `φ`, where `‖φ‖ ≥ 1` bounds the mass (`IsAsympRestriction`). Take a field with
the trivial absolute value and seminorm zero, and the 2×2 identity matrix `I` on two points. For no
`x` is `(I, x) ≼ {0}`, as `Iᵏ` needs `2 ^ k` matrices of rank one. And `(I, x) ≼ {0, (I, 1)}` holds
if and only if `x ≥ 1`: for `x < 1` the products allowed have rank about `2 ^ (k x)` at most. -/
scoped notation:50 p:51 " ≼ " B:51 => IsAsympRestriction 0 {p} B

namespace IsAsympRestriction

theorem exists_forall_imagesInHull (h : IsAsympRestriction δ B C) (hε : 0 < ε) :
    ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C) :=
  h.elim fun _ ⟨subset, _, hull⟩ => (hull ε hε).imp fun _ hull k p hp =>
    (hull k p hp).mono le_rfl le_rfl (Set.nsmul_subset_nsmul_left subset)

theorem mono (h : IsAsympRestriction δ B C) (subset : C ⊆ C') : IsAsympRestriction δ B C' :=
  h.imp fun _ => .imp_left (·.trans subset)

/-- **Finiteness.** A finite subset of `C` suffices. -/
theorem exists_finite (h : IsAsympRestriction δ B C) :
    ∃ C' ⊆ C, C'.Finite ∧ IsAsympRestriction δ B C' :=
  h.imp fun C' ⟨subset, finite, hull⟩ => ⟨subset, finite, C', le_rfl, finite, hull⟩

/-- If `B` is an asymptotic restriction of a finite set `C` with each positive exponent, it is so
with the exponent zero. -/
theorem of_forall_pos (finite : C.Finite) (h : ∀ δ > 0, IsAsympRestriction δ B C) :
    IsAsympRestriction 0 B C := by
  refine ⟨C, le_rfl, finite, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := (h _ (half_pos hε)).exists_forall_imagesInHull (half_pos hε)
  exact ⟨D, fun k p hp => (hull k p hp).mono (by simp) (by grw [half_le_self hε.le]) le_rfl⟩

/-- **Transitivity for sets.** The exponents add up. -/
theorem trans_add (h : IsAsympRestriction δ B C) (h' : IsAsympRestriction δ' C C') :
    IsAsympRestriction (δ + δ') B C' := by
  obtain ⟨C₀, subset, finite, second⟩ := h'
  refine ⟨C₀, subset, finite, fun ε hε => ?_⟩
  obtain ⟨D, first⟩ := h.exists_forall_imagesInHull (half_pos hε)
  obtain ⟨D', second⟩ := second _ (half_pos hε)
  exact ⟨D + D', fun k p hp =>
    ((first k p hp).trans (second k)).mono (by linarith) (by linarith) le_rfl⟩

/-- Points at which the tensor has no leg may be moved differently for each product
(`ImagesInHull.reposition` has an example). Let `push f a` (the class `a` with each leg `v` moved to
`f v`) be an asymptotic restriction of `B`. For each product `q` of `k` members of `B` let some map
`r` with `r ∘ f = g`, so free outside the range of `f`, move the class of `q` to that of a product
of `k` members of the finite set `C` whose log bound is not larger. Then `push g a` is an asymptotic
restriction of `C`. In step 2 the points are random points, `f` gives the constant ones, and `r`
reads them at an outcome chosen for `q` (`Geodesic.RandomPoint`). -/
theorem reposition {W' : Type} {f : V → W} {g : V → W'} {B C}
    (h : IsAsympRestriction δ {(.push f a, x)} B) (finite : C.Finite)
    (placed : ∀ k : ℕ, ∀ q ∈ k • B, ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • C) :
    IsAsympRestriction δ {(.push g a, x)} C := by
  refine ⟨C, le_rfl, finite, fun ε hε => (h.exists_forall_imagesInHull hε).imp fun D => ?_⟩
  simp only [Set.nsmul_singleton, Set.mem_singleton_iff, forall_eq, Prod.smul_mk, ← map_nsmul]
  exact fun hull k => (hull k).reposition (placed k)

/-- **Roots.** Let `m > 0`. If the power `m • p` is an asymptotic restriction of the products of `m`
members of a finite set `C`, then `p` is an asymptotic restriction, with the same exponent `δ`, of
`C` together with `0`, the scalar `1` with the log bound `0`. -/
theorem of_nsmul_of_finite (h : IsAsympRestriction δ {m • p} (m • C)) (hm : 0 < m)
    (finite : C.Finite) : IsAsympRestriction δ {p} (insert 0 C) := by
  -- Write `k = m j + r` with `r < m`. Drop the factor `r • p`, and fill up with `r` factors `1`.
  obtain ⟨d, dropped⟩ : ∃ d, ∀ r < m, ImagesInHull 0 d (r • p) {0} :=
    ((Set.finite_lt_nat m).eventually_all.2
      fun r _ => ImagesInHull.eventually_singleton_zero (r • p)).exists
  refine ⟨_, le_rfl, finite.insert 0, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := h.exists_forall_imagesInHull hε
  refine ⟨d + D, fun k => ?_⟩
  suffices ImagesInHull (0 + (δ + ε)) (d + (ε * k + D)) (k • p) (k • insert 0 C) by
    simpa [add_left_comm]
  let j := k / m
  obtain ⟨n, mass_le⟩ : ∃ n : ℕ, (j • m • p).1.mass ≤ exp n :=
    (tendsto_exp_atTop.eventually_ge_atTop _).natCast_atTop.exists
  -- Multiply `dropped` by `j • m • p`. At the exponent zero its mass costs nothing.
  have rounded : ImagesInHull 0 d (k • p) {j • m • p} := by
    simpa [j, ← mul_nsmul, ← add_nsmul, Nat.mod_add_div] using
      (dropped (k % m) (k.mod_lt hm)).add_right le_rfl mass_le
  have filled : j • m • C ⊆ k • insert 0 C :=
    mul_nsmul C .. ▸ Set.nsmul_subset_nsmul (C.subset_insert 0) (.inl rfl) (k.mul_div_le m)
  have power : ImagesInHull (δ + ε) (ε * k + D) (j • m • p) (k • insert 0 C) :=
    (hull j _ (by simp)).mono le_rfl (by grw [← k.div_le_self m]) filled
  -- By transitivity, the exponents and the losses add up.
  exact rounded.trans (by simpa)

/-- **Common factors.** Let `B` be an asymptotic restriction of `C`, with the exponent zero. This
persists if the members of `B` and of `C` get a factor from a finite set `U` (the Kronecker product
is written `+`), and if a finite set `U'` is adjoined to both sides. -/
theorem add_union (h : IsAsympRestriction 0 B C) (hU : U.Finite) (hU' : U'.Finite) :
    IsAsympRestriction 0 (B + U ∪ U') (C + U ∪ U') := by
  -- The factors from `U` and `U'` join the form. Each has a log mass at most `m`, so start with a
  -- rate `η < ε / (m + 1)`.
  obtain ⟨C, subset, finite, h⟩ := h
  refine ⟨C + U ∪ U', by gcongr, (finite.add hU).union hU', fun ε hε => ?_⟩
  obtain ⟨m, mass_le⟩ := ((hU.union hU').eventually_all.2
    fun u _ => tendsto_exp_atTop.eventually_ge_atTop u.1.mass).natCast_atTop.exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (m + 1)
  refine (h η hη).imp fun D hull n _ mem => ?_
  -- Split a product into `k` factors from `B`, which are replaced, and the rest `u`, which stays.
  obtain ⟨k, j, rfl, split⟩ := Set.exists_mem_add_of_mem_nsmul_union mem
  rw [nsmul_add, add_assoc] at split
  obtain ⟨p, hp, u, hu : u ∈ k • U + j • U', rfl⟩ := split
  have light : u.1.mass ≤ exp ↑((k + j) * m) := by
    obtain ⟨f, hf, rfl⟩ := Set.mem_nsmul_iff_sum.1 (Set.nsmul_add_nsmul_subset hu)
    simpa [Prod.fst_sum] using mass_sum_le_exp fun l => mass_le _ (hf l)
  have loss : η * k + D + η * ((k + j) * m) ≤ ε * (k + j) + D := by
    grw [← small]
    linarith [mul_nonneg hη.le j.cast_nonneg]
  have exponent : 0 + η ≤ 0 + ε := by nlinarith
  refine ((hull k p hp).add_right (by positivity) light).mono exponent (by simpa using loss) ?_
  calc (· + u) '' (k • C) ⊆ k • C + (k • U + j • U') := Set.image_subset_image2_left hu
    _ = k • (C + U) + j • U' := by rw [nsmul_add, add_assoc]
    _ ⊆ _ := Set.nsmul_add_nsmul_subset

/-- **Common factor.** Both sides may be multiplied by a common factor `u`. -/
theorem add_right (h : p ≼ B) (u) : p + u ≼ (· + u) '' B := by
  simpa using h.add_union (Set.finite_singleton u) Set.finite_empty

/-- **Unions.** A finite set may be adjoined to both sides. -/
theorem union_right (h : IsAsympRestriction 0 B C) (hU : U.Finite) :
    IsAsympRestriction 0 (B ∪ U) (C ∪ U) := by simpa using h.add_union Set.finite_zero hU

/-- **Reflexivity.** A finite set is an asymptotic restriction of each set that contains it. -/
theorem of_subset (hB : B.Finite) (subset : B ⊆ C) : IsAsympRestriction 0 B C :=
  ⟨B, subset, hB, fun ε hε =>
    ⟨0, fun k p mem => .of_le le_rfl le_rfl mem (by positivity) (by positivity)⟩⟩

/-- If each member of a finite set is an asymptotic restriction of `C`, so is the set. -/
theorem of_forall (hB : B.Finite) (h : ∀ q ∈ B, q ≼ C) : IsAsympRestriction 0 B C := by
  induction B, hB using Set.Finite.induction_on with
  | empty => exact of_subset Set.finite_empty C.empty_subset
  | @insert q B _ hB ih =>
    obtain ⟨new, others⟩ := Set.forall_mem_insert.1 h
    obtain ⟨C₀, subset, finite, new⟩ := new.exists_finite
    -- Replace first the factors `q`, then the others.
    have first : IsAsympRestriction 0 ({q} ∪ B) (B ∪ C₀) :=
      (new.union_right hB).mono (Set.union_comm ..).le
    have second : IsAsympRestriction 0 (B ∪ C₀) C :=
      ((ih others).union_right finite).mono (Set.union_subset le_rfl subset)
    simpa using first.trans_add second

/-- **Transitivity.** If `B` is an asymptotic restriction of `C`, and `q ≼ C'` for each member `q`
of `C`, then `B` is an asymptotic restriction of `C'` with the same exponent. -/
theorem trans (h : IsAsympRestriction δ B C) (h' : ∀ q ∈ C, q ≼ C') :
    IsAsympRestriction δ B C' := by
  obtain ⟨C₀, subset, finite, first⟩ := h.exists_finite
  simpa using first.trans_add (of_forall finite fun q hq => h' q (subset hq))

/-- If for each `k` the `k`-th power of `p` lies in the hull of the products of `k` members of a
finite set `C`, with the exponent zero and the loss `log ((k + 1) ^ d)`, that is, with polynomially
many terms, then `p ≼ C`. -/
theorem of_polynomial (finite : C.Finite) (d : ℕ)
    (h : ∀ k : ℕ, ImagesInHull 0 (log ((k + 1) ^ d : ℕ)) (k • p) (k • C)) : p ≼ C := by
  refine ⟨C, le_rfl, finite, fun ε hε => ⟨ε + ε⁻¹ * d ^ 2, fun k => ?_⟩⟩
  have loss : log ((k + 1) ^ d : ℕ) ≤ ε * k + (ε + ε⁻¹ * d ^ 2) := by
    simpa [add_mul, add_assoc, mul_comm ε] using
      mul_log_le_div_add k.cast_add_one_pos.le d.cast_nonneg (inv_pos.2 hε)
  simpa using (h k).mono hε.le loss le_rfl

/-- Over the integers of a number field, where the absolute value `abv` is trivial, let `{p}` be an
asymptotic restriction of `B` with the exponent `δ`. This persists if the log bounds of `p` and of
all members of `B` are multiplied by `t ≥ 0` (`scaleLogBound`), with any exponent `δ' ≥ t δ`. -/
theorem scale {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ} {B t}
    (h : IsAsympRestriction δ {p} B) (ht : 0 ≤ t) (le : t * δ ≤ δ') :
    IsAsympRestriction δ' {scaleLogBound (𝓞 K) V t p} (scaleLogBound (𝓞 K) V t '' B) := by
  obtain ⟨C, subset, finite, hull⟩ := h
  refine ⟨_, Set.image_mono subset, finite.image _, fun ε hε => ?_⟩
  -- Start with a rate `η` such that `η` and `t η` are at most `ε`.
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (1 + t)
  have ⟨η_le, mul_le⟩ : η ≤ ε ∧ t * η ≤ ε := by constructor <;> nlinarith
  obtain ⟨D, hull⟩ := hull η hη
  refine ⟨max D (t * D), fun k => ?_⟩
  have loss : η * k + D ≤ ε * k + max D (t * D) := by grw [η_le, ← le_max_left]
  have scaled : t * (η * k + D) ≤ ε * k + max D (t * D) := by
    grw [← mul_le, ← le_max_right, mul_add, mul_assoc]
  simp only [← Set.image_singleton, ← Set.image_nsmul, Set.forall_mem_image]
  exact fun q hq => ((hull k q hq).scale ht loss scaled).mono (by linarith) le_rfl le_rfl

end IsAsympRestriction

/-- **Monotony.** A pair lies below each pair whose class is at least as large and whose log bound
is at most as large. -/
theorem isAsympRestriction_of_le (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : p ≼ {q} := by
  refine .of_polynomial (Set.finite_singleton q) 0 fun k => ?_
  exact .of_le (nsmul_le_nsmul_right le k) (nsmul_le_nsmul_right le' k) (u := k • q) (by simp)
    le_rfl (by simp)

theorem isAsympRestriction_of_mem (hp : p ∈ B) : p ≼ B :=
  .of_subset (Set.finite_singleton p) (by simpa)

/-- **Roots.** For `m > 0` a pair lies below its `m`-th power and the scalar `1`: the bound
`F a ^ m ≤ exp (m x)` gives `F a ≤ exp x`. -/
theorem isAsympRestriction_zero_nsmul (hm : 0 < m) : p ≼ {0, m • p} :=
  have power : m • p ∈ m • ({0, m • p} : Set _) := Set.subset_nsmul (by simp) hm.ne' (by simp)
  ((isAsympRestriction_of_mem power).of_nsmul_of_finite hm (by simp)).mono (by simp)

/-- A relation `q ≼ B` remains true if the class of `q` is lowered and its log bound is raised. -/
theorem isAsympRestriction_mono (h : q ≼ B) (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : p ≼ B :=
  (isAsympRestriction_of_le le le').trans (by simpa)

/-- Relations multiply: replace first `p` and then `q`. -/
theorem IsAsympRestriction.add (hp : p ≼ B) (hq : q ≼ C) : p + q ≼ B + C := by
  refine (hp.add_right q).trans (Set.forall_mem_image.2 fun u hu => ?_)
  rw [add_comm, add_comm B]
  exact (hq.add_right u).mono (Set.image_subset_image2_left hu)

/-! ### Moving legs -/

/-- Let `ρ : V → W` be a map of points, so that `push ρ` moves the leg at `v` to `ρ v`. Let
`(a, x) ≼ B`, where `p = (a, x)`, and let `C` contain `(push ρ b, y)` for each `(b, y) ∈ B`. Then
`(push ρ a, x) ≼ C`. -/
theorem isAsympRestriction_push {ρ : V → W} {C} (h : p ≼ B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ p.1, p.2) ≼ C := by
  -- Apply `reposition` with `f = id`, and move the legs of all products along the same map `ρ`.
  obtain ⟨B₀, subset, finite, h⟩ := h.exists_finite
  let move := (TensorClass.push ρ (K := K)).prodMap (.id ℝ)
  have unmoved : (.push id p.1, p.2) ≼ B₀ := by simpa
  have placed (k : ℕ) (q) (hq : q ∈ k • B₀) :
      ∃ r, r ∘ id = ρ ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • move '' B₀ :=
    ⟨ρ, rfl, q.2, le_rfl, (Set.image_nsmul ..).le ⟨q, hq, rfl⟩⟩
  have moved : (.push ρ p.1, p.2) ≼ move '' B₀ := unmoved.reposition (finite.image _) placed
  exact moved.mono (Set.image_subset_iff.2 (subset.trans maps))

end Tensor
