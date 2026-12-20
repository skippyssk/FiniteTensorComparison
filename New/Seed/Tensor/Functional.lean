/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import New.Seed.Tensor.Sums

@[expose] public section

/-!
# Functionals on tensors with legs at points of a set

This file defines functionals and states the theorem of step 1 (Seed), `HasNonTreeFunctional` (at
the end), which `New.Seed.Main` proves and from which step 2 starts. The folder `Tensor` rests on
`Lib.AsymptoticSpectrum.Tensor` (tensors, images, classes, mass). `Hull` (with the glossary) and
`AsymptoticRestriction` define the relation `≼`, `Sums` gives its first instances, and `Duality`
has the main theorem, a duality between `≼` and functionals.

Let `K` be a ring with a non-archimedean absolute value and a seminorm (`ValuedSeminormedRing`):
for `K = ℤ` the first is trivial, and the second, the usual absolute value, measures coefficients of
linear forms. A tensor `(κ, μ)` with legs at points of a set `P` is given by weights `μ` on finitely
many samples and a partition `κ p` of these for each point. The parts index the leg, and the entry
at a choice of parts is the sum of `μ` over their intersection; the identity matrix has one sample
of weight `1` for each row, known to both points. The *class* `classOf κ μ` forgets the names of the
samples. On classes `+` is the Kronecker product, so that `log F` below is additive, `0` is the
scalar `1`, and `a ≤ b` says that after any merging of legs all *images* of `a` under 0-1 matrices
are images of `b`.

A `Functional` `F ≥ 0` on classes has `F (a + b) = F a * F b`, `F 0 = 1`, and is *asymptotically
monotone*: monotone for asymptotic restriction `≼`, like the rank of a matrix. Let `B` be a set of
pairs `(b, y)` of a class and a real number. For `K = ℤ`, `(a, x) ≼ B` says: each image `S` of the
power `aᵏ` has `exp o(k)` images `R` of products of `k` members of `B` such that an integral linear
form of size `exp O(k)` vanishes on `S` if it vanishes on the `R` whose `y` have a sum at most
`k x + o(k)`; of larger forms less is asked (`AsymptoticRestriction`). Monotone means that
`F b ≤ exp y` for all `(b, y) ∈ B` gives `F a ≤ exp x`; so `a ≤ b` gives `F a ≤ F b`. A tensor `T`
on another set `V` is placed by a map `y : V → P` (`push y`), and then has the value `F.comap y T`.

The rules: a scalar has at most its absolute value as value (`apply_scalar_le`), and the unit (GHZ)
tensor with `m` indices has `m ^ ghzRate y` (`comap_ghz`). For two legs this rate is a pseudometric
`d` on `P`, the *wire metric* (`dist_triangle`), for which `log F` is Lipschitz in `y`
(`exists_le_mul_exp_sum_dist`). The value of an entrywise sum of `N` tensors is at most the largest
value of a term times `N ^ ghzRate y` (`apply_sum_le`).

Reference: Strassen, The asymptotic spectrum of tensors, 1988; Wigderson, Zuiddam, Asymptotic
spectra: theory, applications and extensions, draft Oct 2023, §3.4; wire metric: Claude, VP≠VNP over
every field, Nov 2026.
-/

open Finset Real NumberField

namespace Tensor

section IsAsympMonotone

variable {K : Type} [ValuedSeminormedRing K] {P : Type} {g : TensorClass K P → ℝ}

variable (g) in
/-- The function `g ≥ 0` of classes is *asymptotically monotone*, that is, monotone for the relation
`≼`, read as an implication between bounds: if `(a, x) ≼ B` and `g b ≤ exp y` for all `(b, y) ∈ B`,
then `g a ≤ exp x`. For example, `wire p r ≤ wire p q + wire q r` gives
`g (wire p r) ≤ g (wire p q + wire q r)` (`IsAsympMonotone.monotone`). -/
structure IsAsympMonotone : Prop where
  nonneg (a) : 0 ≤ g a
  le_exp : ∀ {p B}, p ≼ B → (∀ q ∈ B, g q.1 ≤ exp q.2) → g p.1 ≤ exp p.2

/-- All bounds may be multiplied by the same `t ≥ 0`, as all log bounds may be raised alike. -/
theorem IsAsympMonotone.le_mul_exp (h : IsAsympMonotone g) {p B} (rel : p ≼ B) {t} (ht : 0 ≤ t)
    (le : ∀ q ∈ B, g q.1 ≤ t * exp q.2) : g p.1 ≤ t * exp p.2 := by
  refine le_mul_exp_of_forall_lt_exp ht fun x lt => ?_
  have raised (q) (hq : q ∈ B) : g q.1 ≤ exp (q.2 + x) := by grw [le q hq, lt, exp_add, mul_comm]
  simpa using h.le_exp (rel.add_right (0, x)) (Set.forall_mem_image.2 (by simpa using raised))

theorem IsAsympMonotone.monotone (h : IsAsympMonotone g) : Monotone g := fun a b le => by
  simpa using h.le_mul_exp (isAsympRestriction_of_le (p := (a, 0)) (q := (b, 0)) le le_rfl)
    (h.nonneg b)

/-- It suffices to test the relations `p ≼ B` with `B` finite and with strict bounds on `B`. -/
theorem IsAsympMonotone.of_lt (nonneg : ∀ a, 0 ≤ g a) (h : ∀ p B, B.Finite → p ≼ B →
    (∀ q ∈ B, g q.1 < exp q.2) → g p.1 ≤ exp p.2) : IsAsympMonotone g := by
  -- Raise all log bounds a little.
  refine ⟨nonneg, fun {p B} rel le => le_of_forall_lt_exp (exp_nonneg _) fun x lt => ?_⟩
  obtain ⟨B', subset, finite, rel⟩ := (rel.add_right (0, x - p.2)).exists_finite
  have strict : ∀ q ∈ (· + (0, x - p.2)) '' B, g q.1 < exp q.2 :=
    Set.forall_mem_image.2 fun q hq => by simpa using (le q hq).trans_lt (by simpa using lt)
  simpa using h _ B' finite rel fun q hq => strict q (subset hq)

/-- Pointwise limits of asymptotically monotone functions are asymptotically monotone. -/
theorem isClosed_setOf_isAsympMonotone :
    IsClosed {g : TensorClass K P → ℝ | IsAsympMonotone g} := by
  -- Finitely many strict bounds for the limit `f` hold eventually along the filter.
  refine isClosed_iff_forall_filter.2 fun f l _ mem limit => ?_
  have obey : ∀ᶠ g in l, IsAsympMonotone g := Filter.le_principal_iff.1 mem
  have value (a) : Filter.Tendsto (· a) l (nhds (f a)) := tendsto_pi_nhds.1 limit a
  refine .of_lt (fun a => ge_of_tendsto (value a) (obey.mono (fun _ h => h.nonneg a)))
    fun p B finite rel lt => le_of_tendsto (value p.1) ?_
  filter_upwards [obey, finite.eventually_all.2 fun q hq =>
    (value q.1).eventually_le_const (lt q hq)] with g hg le using hg.le_exp rel le

end IsAsympMonotone

/-- A functional is a real function `F ≥ 0` of classes of tensors over `K` with legs at points of
`P`, a size like the rank of a matrix. It is multiplicative under Kronecker products, that is,
`F (a + b) = F a * F b` and `F 0 = 1`. It does not increase when 0-1 matrices are applied
to the legs (`≤`), nor under the asymptotic form `≼` of this (`IsAsympMonotone`). Little is lost by
0-1 matrices: the `k`-th Kronecker power of any matrix has only polynomially many different entries,
so it is a sum of polynomially many multiples of 0-1 matrices. Hence `F` does not increase under
matrices with entries of absolute value `abv` at most one either, over `ℤ` all integer matrices;
this remark is not stated in Lean. A functional imitates the points of Strassen's asymptotic
spectrum, which are also additive under direct sums; here `apply_sum_le` takes the place of this.

Examples, which the proof does not use and which are not formalised. The function that is `1` on
nonzero tensors over `ℤ` and `0` on zero tensors is a functional, with all distances `0`. Let `P`
have two points, which divide the legs into rows and columns. Over a field with the trivial absolute
value and seminorm zero the rank is a functional. Over `ℤ` the rank over `ℚ` is one too, although
only small forms are tested. For if `rank S = ρ > exp x`, the `R` allowed for `Sᵏ` have entries
`exp O(k)` and ranks of sum exponentially less than `ρ ^ k`. So by Siegel's lemma they kill a vector
`v ≠ 0` with entries `0`, `±1` on `ρ ^ k` independent columns of `Sᵏ`, and a coordinate of `M ↦ M v`
is a small form that does not vanish on `Sᵏ`. These examples and their powers give tree metrics. The
functionals of the proof come from duality (`Duality`). -/
structure Functional (K P : Type) [ValuedSeminormedRing K]
    extends AddChar (TensorClass K P) ℝ where
  /-- The values are nonnegative, and if `(a, x) ≼ B`, the bounds `F b ≤ exp y` for `(b, y) ∈ B`
  imply `F a ≤ exp x`. -/
  isAsympMonotone' : IsAsympMonotone toAddChar

namespace Functional

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {P Q V Ω : Type} [Fintype V]
  [Fintype Ω] (F : Functional K P)

instance : FunLike (Functional K P) (TensorClass K P) ℝ where
  coe F := F.toAddChar
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by simpa using h

/-- The class `0` is that of the scalar `1`. -/
@[simp] theorem apply_zero : F 0 = 1 := F.map_zero_eq_one

/-- Functionals are multiplicative under the Kronecker product, which is written `+`. -/
@[simp] theorem apply_add (a b) : F (a + b) = F a * F b := F.map_add_eq_mul a b

@[simp] theorem apply_nsmul (n : ℕ) (a) : F (n • a) = F a ^ n := F.map_nsmul_eq_pow n a

/-- The value of a Kronecker product of several classes. For entrywise sums see `apply_sum_le`. -/
@[simp] theorem apply_sum {ι : Type} (s : Finset ι) (a : ι → TensorClass K P) :
    F (∑ i ∈ s, a i) = ∏ i ∈ s, F (a i) := map_prod F.toMonoidHom ..

theorem isAsympMonotone : IsAsympMonotone F := F.isAsympMonotone'

@[bound, simp] theorem nonneg (a) : 0 ≤ F a := F.isAsympMonotone.nonneg a

/-- If `a`, with the log bound zero, lies below the scalar `1` for `≼`, then `F a ≤ 1`. -/
theorem le_one_of_rel {a} (rel : (a, 0) ≼ {0}) : F a ≤ 1 := by
  simpa using F.isAsympMonotone.le_exp rel

/-- The pull-back of `F` along a map `f` of sets of points: a leg at `q` is placed at `f q`, and
legs at the same point are merged. -/
def comap (f : Q → P) : Functional K Q where
  __ := F.compAddMonoidHom (push f)
  isAsympMonotone'.nonneg _ := F.nonneg _
  isAsympMonotone'.le_exp rel le :=
    (F.isAsympMonotone.le_exp
      (isAsympRestriction_push (C := {q | F q.1 ≤ exp q.2}) rel le) fun _ => id :)

@[simp] theorem apply_push_eq_comap (f : Q → P) (a) : F (push f a) = F.comap f a := rfl

@[simp] theorem comap_id : F.comap id = F := DFunLike.ext _ _ fun a => congrArg F (push_id a)

@[simp] theorem comap_id' : F.comap (fun p => p) = F := F.comap_id

@[simp] theorem comap_comap {V : Type} (f : Q → P) (y : V → Q) :
    (F.comap f).comap y = F.comap (f ∘ y) :=
  DFunLike.ext _ _ fun a => congrArg F (push_push y f a)

/-- The GHZ rate of the points `y v`: the logarithm to the base two of the value of the unit tensor
with two indices and legs at `y`. With `m` indices the value is `m` to this power (`comap_ghz`). -/
noncomputable def ghzRate (y : V → P) : ℝ := logb 2 (F.comap y (ghz Bool))

/-- The wire metric: the GHZ rate of two points. An `m × m` identity matrix with legs at `p` and `q`
(a *wire*, `TensorClass.wire`) has the value `m ^ dist p q`. It is a pseudometric on `P`. For the
rank on two points their distance is `1`. -/
noncomputable def dist (p q : P) : ℝ := F.ghzRate ![p, q]

/-- The wire metric of a pull-back is the pull-back of the wire metric. -/
@[simp] theorem dist_comap (f : Q → P) (p q : Q) : (F.comap f).dist p q = F.dist (f p) (f q) :=
  congrArg (fun a => logb 2 (F a)) (push_wire f p q)

/-! ### Scalars -/

/-- The value of a scalar is at most its absolute value. -/
theorem apply_scalar_le (γ : K) : F (scalar γ) ≤ abv K γ :=
  le_of_forall_lt_exp
    (by simp) fun _ lt => (F.isAsympMonotone.le_exp (scalar_isAsympRestriction lt.le) (by simp) :)

/-! ### GHZ tensors -/

theorem one_le_apply_ghz [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    1 ≤ F (ghz A) := by
  simpa [ghz] using F.isAsympMonotone.monotone (ghz_mono (A := Unit) (B := A) Fintype.card_pos)

theorem apply_ghz_pos [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    0 < F (ghz A) := one_pos.trans_le (F.one_le_apply_ghz A)

variable [Nonempty V]

theorem ghzRate_nonneg (y : V → P) : 0 ≤ F.ghzRate y :=
  logb_nonneg one_lt_two (one_le_apply_ghz ..)

/-- The GHZ tensor with indices in `A` has the value `#A ^ ghzRate y`. -/
theorem comap_ghz (A : Type) [Fintype A] [Nonempty A] (y : V → P) :
    F.comap y (ghz A) = exp (F.ghzRate y * log (Fintype.card A)) := by
  -- Powers of the values compare as the powers of the numbers of indices.
  let f (A : Type) [Fintype A] := F.comap y (ghz A)
  have powers {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (k j : ℕ)
      (h : Fintype.card A ^ k ≤ Fintype.card B ^ j) : k * log (f A) ≤ j * log (f B) := by
    simpa [f, ← nsmul_ghz] using log_le_log (apply_ghz_pos ..)
      ((F.comap y).isAsympMonotone.monotone (ghz_mono (A := Fin k → A) (B := Fin j → B) (by simpa)))
  -- So the logarithms of the values for `A` and `Bool` are in the ratio `log #A : log 2`.
  have ratio : log (f A) * log 2 = log (f Bool) * log (Fintype.card A) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos one_lt_two
      (powers (A := A) (B := Bool)) (powers (A := Bool) (B := A))
  calc f A = exp (log (f A)) := (exp_log (apply_ghz_pos _ A)).symm
    _ = exp (log (f Bool) / log 2 * log (Fintype.card A)) := by
      rw [div_mul_eq_mul_div, ← ratio, mul_div_cancel_right₀ _ (by positivity)]

/-- The GHZ rate is monotone in the set of points at which the legs lie. -/
theorem ghzRate_mono {V' : Type} [Fintype V'] {y : V → P} {y' : V' → P}
    (h : Set.range y ⊆ Set.range y') : F.ghzRate y ≤ F.ghzRate y' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp h
  refine logb_le_logb_of_le one_lt_two (apply_ghz_pos ..) ?_
  simpa using (F.comap y').isAsympMonotone.monotone (push_ghz_le (A := Bool) f)

/-- A wire, the identity matrix on `A` between two points, has the value `#A ^ dist p q`. -/
@[simp] theorem apply_wire (A : Type) [Fintype A] [Nonempty A] (p q : P) :
    F (wire K p q A) = exp (F.dist p q * log (Fintype.card A)) :=
  F.comap_ghz A ![p, q]

/-! ### The wire metric -/

theorem dist_nonneg (p q : P) : 0 ≤ F.dist p q := F.ghzRate_nonneg _

/-- A point has wire distance 0 from itself. -/
@[simp] theorem dist_self (p : P) : F.dist p p = 0 := by
  -- With both legs at one point, the wire is a vector of ones.
  have merged : ![p, p] = fun _ => p := by simp [funext_iff]
  have vector : F (wire K p p) ≤ 1 := by
    rw [wire, merged]
    exact F.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) p)
  exact (F.dist_nonneg p p).antisymm' (logb_nonpos one_lt_two (nonneg ..) vector)

theorem dist_comm (p q : P) : F.dist p q = F.dist q p :=
  congrArg (fun a => logb 2 (F a)) (wire_comm p q)

/-- The wire metric satisfies the triangle inequality. -/
theorem dist_triangle (p q r : P) : F.dist p r ≤ F.dist p q + F.dist q r := by
  simpa [← exp_add, ← add_mul, log_pos] using F.isAsympMonotone.monotone (wire_le_add_wire K p q r)

/-- The Gromov product `(a | b)_o` of `a` and `b` at `o` for the wire metric: half the length of the
detour through `o` on the way from `a` to `b`. In a tree it is the distance from `o` to the branch
point of `o`, `a` and `b`. -/
noncomputable def gromovProduct (o a b : P) : ℝ := (F.dist o a + F.dist o b - F.dist a b) / 2

theorem gromovProduct_nonneg (o a b : P) : 0 ≤ F.gromovProduct o a b := by
  rw [gromovProduct]
  linarith [F.dist_triangle a o b, F.dist_comm o a]

variable (P) in
/-- The logarithm of a functional is Lipschitz in the positions of the legs: for each class there
are finitely many legs `v ∈ Q` and `c ≥ 0` such that moving the legs from `y` to `y'` raises it by
at most the sum of the `c * dist (y v) (y' v)`, whatever the functional. -/
theorem exists_le_mul_exp_sum_dist {V : Type} (a : TensorClass K V) :
    ∃ Q : Finset V, ∃ c ≥ 0, ∀ (F : Functional K P) y y',
      F.comap y' a ≤ F.comap y a * exp (∑ v : Q, c * F.dist (y v) (y' v)) := by
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_wire
  refine ⟨Q, n * log 2, by positivity, fun F y y' => ?_⟩
  simpa [exp_sum, exp_nat_mul, mul_assoc, mul_comm (log 2)] using
    F.isAsympMonotone.monotone (moved y y')

/-- Metric betweenness at the fraction `r`: the point `c` divides the wire distance from `p` to `q`
in the ratio `r : 1 - r`, as a point on a geodesic does. Step 2 reads convexity of
functionals along such points. -/
@[mk_iff] structure IsBetween (r : ℝ) (p c q : P) : Prop where
  /-- The distance from `p` to `c` is the fraction `r` of the whole. -/
  left : F.dist p c = r * F.dist p q
  /-- The distance from `c` to `q` is the remaining fraction. -/
  right : F.dist c q = (1 - r) * F.dist p q

/-! ### Sums -/

/-- **Value of a sum.** Let the tensors `(κ, μ i)` for `i ∈ s` have the same partitions and their
legs at `y`. If each has the value at most `b ≥ 0`, their entrywise sum has the value at most
`b * exp (ghzRate y * log #s)`. For `s ≠ ∅` the second factor is the value of the unit (GHZ) tensor
with `#s` indices and legs at `y`. -/
theorem apply_sum_le {ι : Type} (y : V → P) (s : Finset ι) {κ : Partitions V Ω} {μ : ι → Ω → K}
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, F.comap y (classOf κ (μ i)) ≤ b) :
    F.comap y (classOf κ (∑ i ∈ s, μ i)) ≤ b * exp (F.ghzRate y * log #s) := by
  -- The sum lies below its terms, each times a unit tensor.
  set x := F.ghzRate y * log #s
  have rel : (classOf κ (∑ i : s, μ i), x) ≼ Set.range fun i : s => (classOf κ (μ i) + ghz s, x) :=
    classOf_sum_isAsympRestriction x
  have labelled (i : s) : F.comap y (classOf κ (μ i) + ghz s) ≤ b * exp x := by
    have : Nonempty s := ⟨i⟩
    simpa [x, comap_ghz, exp_pos] using h i i.2
  rw [← sum_coe_sort]
  exact ((F.comap y).isAsympMonotone.le_mul_exp rel hb (Set.forall_mem_range.2 labelled) :)

/-! ### Rings of integers

Over the integers of a number field the absolute value is trivial, so the positive powers `F ^ c` of
a functional are functionals (`scale`). -/

section Integers

variable {K : Type} [Field K] [NumberField K] (F : Functional (𝓞 K) P)

/-- The functional `a ↦ F a ^ c` for `c > 0`, over the integers `𝓞 K` of a number field. There the
absolute value is trivial, so `≼` persists when all log bounds are divided by `c`. Over a ring with
a unit `γ` of absolute value `≠ 1` this fails: `apply_scalar_le` for `γ` and `γ⁻¹` gives the scalar
`γ` the value `|γ|` under every functional. -/
noncomputable def scale {c : ℝ} (hc : 0 < c) : Functional (𝓞 K) P where
  toFun a := F a ^ c
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [mul_rpow]
  isAsympMonotone'.nonneg a := rpow_nonneg (F.nonneg a) c
  isAsympMonotone'.le_exp rel := by
    -- Divide all log bounds by `c`.
    have root (a x) : F a ≤ exp (c⁻¹ * x) ↔ F a ^ c ≤ exp x := by
      rw [mul_comm, exp_mul, le_rpow_inv_iff_of_pos (F.nonneg a) (exp_nonneg x) hc]
    simpa [root, -Prod.forall, -Prod.exists] using
      F.isAsympMonotone.le_exp (rel.scale (inv_pos.2 hc).le (by simp))

variable {c : ℝ} (hc : 0 < c)

@[simp] theorem scale_apply (a : TensorClass (𝓞 K) P) : F.scale hc a = F a ^ c := rfl

@[simp] theorem comap_scale (f : Q → P) : (F.scale hc).comap f = (F.comap f).scale hc := rfl

@[simp] theorem dist_scale (p q : P) : (F.scale hc).dist p q = c * F.dist p q := by
  simp [dist, ghzRate, logb_rpow_eq_mul_logb_of_pos, apply_ghz_pos]

end Integers

end Functional

/-- **The statement of step 1.** Some functional over `𝓞 K` on four points has a wire metric that
violates the four-point condition of tree metrics: `d(0,2) + d(1,3)` exceeds both `d(0,1) + d(2,3)`
and `d(0,3) + d(1,2)`. The condition says that the largest of these three sums occurs twice. Four
points of any functional that break it can be numbered so that the first sum is the largest
(`comap`); hence the negation says that all wire metrics satisfy the condition. `New.Seed.Main`
proves the statement for every number field. Step 2 magnifies such a metric to a normed plane, which
no tree contains. Its norm has `ν (t, 1) = 1 + t² + o(t²)`, and the term `t²` becomes the exponent
of the Gaussians of step 3.

The rank across a cut of the points gives the distance `1` across the cut and `0` otherwise, a tree
with one edge. The product of the ranks across the cuts
`{0, 1} | {2, 3}` and `{0, 3} | {1, 2}` of a square would have sides `1` and diagonals `2`, but it
is not a functional. Take `m × m` identity matrices on the sides `0 1` and `1 2`, with basis vectors
at the remaining legs. Their ranks across the two cuts are `1, m` and `m, 1`, with the product `m`.
Their entrywise sum has both ranks at least `m - 1`, and `(m - 1) ^ 2` is more than the bound `4 m`
of `apply_sum_le` if `m ≥ 6`. -/
def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3

end Tensor
