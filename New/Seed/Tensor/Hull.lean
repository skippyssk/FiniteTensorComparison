/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.AsymptoticSpectrum.Tensor.Mass

@[expose] public section

/-!
# Hulls of images of tensors

This is the first file of the folder `Tensor`, the language of steps 1 (Seed) and 2, and has its
glossary. The plan of the folder is in `Functional`.

It defines `ImagesInHull δ e p B`, a refined form of "lies in the span of few", which
`AsymptoticRestriction` applies to Kronecker powers to define `≼`. `K` is a ring with a
non-archimedean absolute value `abv` and a ring seminorm `‖·‖`; for `ℤ` these are the trivial and
the usual absolute value. An *image* of a tensor results from applying 0-1 matrices to its legs. The
definition is best read in four stages; only the last is stated in Lean.

1. *A span.* Over a field, each image `S` of `p` lies in the span of at most `exp e` images `R j` of
   members of `B`. That is, a linear form `φ` that vanishes on the `R j` vanishes on `S`.
2. *Log bounds.* Now `p` carries a real number `x`, and `R j` the number `y j` of the member it
   comes from. Only the `R j` with `y j ≤ x + e` count.
3. *Mass*, over rings of integers. Let `φ` have mass (sum of the seminorms of the coefficients) at
   most `exp c ≥ 1`. Then `φ S = 0` if `φ (R j) = 0` for all `j` with `y j ≤ x + e + δ c`, so less
   is asked of large forms: `S` is in the span of few, as far as forms of small height can tell.
   Compare the extrapolation in transcendence proofs, where a form of small height with known zeros
   gets another zero. For the trivial absolute value this is the whole definition
   (`forall_abv_lt_exp_iff`), and step 1 uses only this case.
4. *Absolute values*, for bounds at a prime in step 2. The condition becomes
   `|φ S| / exp x ≤ exp (e + δ c) * max |φ (R j)| / exp (y j)`.

The *hull* of the `R j` is the set of such `S`, not a convex hull. The relation is transitive;
exponents `δ` and losses `e` add (`ImagesInHull.trans`). It persists under the Kronecker product
with a fixed tensor (`add_right`) and holds for short linear combinations
(`sum_smul`). So every tensor lies in the hull of the scalar `1` at a bounded loss
(`eventually_singleton_zero`).

## Glossary

* *tensor* `(κ, μ)` on a set of points: weights `μ` on a finite set of samples and, for each point
  `v`, a partition `κ v` of the samples (`Partitions`). The parts at a point index its leg, the
  point *knows* the part of a sample, and an entry is the weight of an intersection of parts. A
  matrix `M` has the samples `(i, j)` with the weights `M i j`; one point knows `i`, the other `j`.
  Merging legs changes only the partitions.
* *image* (`Tensor.images`): the result of applying a 0-1 matrix at each point; the family of
  these matrices is a *box* `E` (`IsBox`). The images of a matrix `M` are the `P M Q` with 0-1
  matrices `P` and `Q`.
* *class* (`TensorClass K V`, `classOf κ μ`): a tensor up to a renaming of the samples. Here `+` is
  the Kronecker product, `k • a` a Kronecker power, `0` the scalar `1`, `push f` moves the leg at
  `v` to `f v` and merges legs that meet, and `≤` is inclusion of the sets of images after any
  merging. The class `ghz A` is the unit tensor `∑ i : A, eᵢ ⊗ ⋯ ⊗ eᵢ` with a leg at every point.
* *mass* (`mass`, `TensorClass.mass`): the sum of the seminorms of the weights of a tensor or of
  the coefficients of a form.
* *log bound*: the number `x` in a pair `(a, x)`, which stands for `a / exp x` and for the
  proposed bound `F a ≤ exp x`. The pair `0` is the scalar `1` with the log bound `0`.
* *exponent `δ`*, *loss `e`* (`ImagesInHull`): a form of mass at most `exp c ≥ 1` is allowed the
  factor `exp (δ c)`; at most `exp e` terms and a factor `exp e` are allowed.
* *asymptotic restriction* `p ≼ B`, "`p` lies below `B`" (`IsAsympRestriction`; `rel` in names),
  between a pair and a set of pairs: the `k`-th power of `p` lies in the hull, with any positive
  exponent and a loss `o(k)`, of products of `k` out of finitely many members of `B`.
* *implied bound*: a monoid `U` of pairs, the *given bounds*, implies the bound `x` for `a` if
  `(a, x) ≼ U`.
* *functional* (`Functional`): a multiplicative function `F ≥ 0` of classes, monotone for `≼`.
* *GHZ rate* (`Functional.ghzRate`): the exponent `g` in the value `m ^ g` of the unit tensor with
  `m` indices.
* *wire*, *wire metric* (`TensorClass.wire`, `Functional.dist`): an identity matrix, by default 2×2,
  with its legs at two points; the GHZ rate of two points, a pseudometric.
-/

open Finset Filter Real NumberField
open Fintype (card)
open scoped NNReal

namespace Tensor

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {δ δ' e e' x : ℝ} {a : TensorClass K V} {p q u : TensorClass K V × ℝ}
      {B C : Set (TensorClass K V × ℝ)}
  {B' : Set (TensorClass K W × ℝ)} {κ : Partitions V Ω} [κ.HasFiniteSupport] {μ : Ω → K}

/-- A bounded form of restriction of tensors, built up in stages in the head of the file: each image
of `p` is bounded by few images of members of `B`. Here `p` and the members of `B` are pairs
`(a, x)` of a class of tensors and a log bound, read as `a / exp x`. Merge the legs along
any map `g` and apply a 0-1 matrix to each new leg; the result is an array, a vector indexed by a
finite set `A` in which the parts of `τ w` give the index at `w` (`TensorClass.images`). The
condition: for each array `S` obtained from `p` in this way there are at most `exp e` arrays `R j`
obtained from members `q j` of `B`, which may depend on `S`, with
`|φ S| exp (-p.2) ≤ exp e * ‖φ‖ ^ δ * max |φ (R j)| exp (-(q j).2)` for all linear forms `φ`. Here
`‖φ‖ = exp c ≥ 1` bounds the sum of the seminorms of the coefficients. The Lean text avoids the
maximum, which may be zero or empty: `a ≤ max b j` says that `a < exp t` whenever all `b j < exp t`.
We call `δ` the exponent and `e` the loss. Example: an image `P Q` of the
2×2 identity matrix is a sum of two 0-1 matrices of rank at most one, which are images of the scalar
`1`. So the identity matrix lies in the hull of `{0}` with the exponent `0` and the loss `log 2`,
all log bounds being `0`.

For the trivial absolute value of a domain the inequality holds if and only if `φ S = 0` whenever
`φ` vanishes on the `R j` with log bounds at most `p.2 + e + δ c` (`forall_abv_lt_exp_iff`, stated
for rings of integers). For `δ = 0`
this puts `S` in their span over the fraction field. For `δ > 0` less is asked of large
forms. Over `ℤ` no form `φ ≠ 0` of mass less than `M` vanishes on `R = (1, M)`, so every `S` in `ℤ²`
passes the test against `R` with its own log bound and two basis vectors with log bounds larger by
`δ log M`.

What this buys: as only 0-1 matrices are applied, a small form has a value of small
norm on an image (`norm_dotProduct_le_exp`), so the value is zero if it is small at some
primes; this is Liouville's argument in step 2. What it costs: in step 1 the test gives combinations
only modulo a large integer and up to small errors, by a transference theorem
(`Uncrossing.ThinCycles`). -/
def ImagesInHull (δ e : ℝ) (p : TensorClass K V × ℝ) (B : Set (TensorClass K V × ℝ)) : Prop :=
  -- For each image `S` of `p`, after merging along `g` and with the indices `τ`,
  ∀ ⦃W A : Type⦄ [Fintype A] (g : V → W) (τ : Partitions W A),
  ∀ S ∈ (TensorClass.push g p.1).images τ,
    -- there are few images `R j` of members `q j` of `B`
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass K V × ℝ) (R : J → A → K),
      card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (TensorClass.push g (q j).1).images τ) ∧
      -- such that, for each form `φ` of log mass at most `c` and each threshold `t`,
      ∀ (φ : A → K) (c : ℝ≥0), mass φ ≤ exp c → ∀ t : ℝ,
        -- if `φ` is small on all `R j`, then it is small on `S`.
        (∀ j, abv K (φ ⬝ᵥ R j) < exp ((q j).2 + t)) →
          abv K (φ ⬝ᵥ S) < exp (p.2 + e + δ * c + t)

/-- At most `exp e` families of at most `exp e'` terms have at most `exp (e + e')` terms. -/
theorem card_sigma_le_exp {J : Type} [Fintype J] {J' : J → Type} [∀ j, Fintype (J' j)]
    (few : card J ≤ exp e) (few' : ∀ j, card (J' j) ≤ exp e') :
    card (Σ j, J' j) ≤ exp (e + e') := by
  grw [Fintype.card_sigma, Nat.cast_sum, few', sum_const, card_univ, nsmul_eq_mul, few, exp_add]

namespace ImagesInHull

/-- One term suffices for a larger class with a log bound that is not larger. -/
theorem of_le (le : p.1 ≤ u.1) (cheap : u.2 ≤ p.2) (mem : u ∈ B) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ImagesInHull δ e p B := by
  -- An image `S` of `p` is an image of `u`; test it against itself.
  intro _ _ _ g τ S hS
  refine ⟨Unit, inferInstance, fun _ => u, fun _ => S, by simpa, fun _ => mem,
    fun _ => le g τ hS, fun φ c _ t small => ?_⟩
  calc abv K (φ ⬝ᵥ S) < exp (u.2 + t) := small ()
    _ ≤ exp (p.2 + e + δ * c + t) := by
      grw [cheap, ← hδ, ← he]
      simp

/-- **Transitivity.** If `p` lies in the hull of `B`, and each member of `B` in the hull of `C`,
then `p` lies in the hull of `C`; the exponents add up, and so do the losses. -/
theorem trans (h : ImagesInHull δ e p B) (h' : ∀ q ∈ B, ImagesInHull δ' e' q C) :
    ImagesInHull (δ + δ') (e + e') p C := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  choose J' _ q' R' few' mem' image' bound' using fun j => h' _ (mem j) g τ _ (image j)
  refine ⟨Σ j, J' j, inferInstance, (q' _ ·.2), (R' _ ·.2), card_sigma_le_exp few few',
    (mem' _ ·.2), (image' _ ·.2), fun φ c hφ t small => ?_⟩
  have middle (j) : abv K (φ ⬝ᵥ R j) < exp ((q j).2 + (e' + δ' * c + t)) := by
    simpa only [add_assoc] using bound' j φ c hφ t (small ⟨j, ·⟩)
  exact (bound φ c hφ _ middle).trans_eq (by ring_nf)

/-- Exponent, loss and the set `B` may grow, as each member of `B` lies in the hull of itself. -/
theorem mono (h : ImagesInHull δ e p B) (hδ : δ ≤ δ') (he : e ≤ e') (subset : B ⊆ C) :
    ImagesInHull δ' e' p C := by
  simpa using h.trans fun q hq =>
    of_le le_rfl le_rfl (subset hq) (sub_nonneg.2 hδ) (sub_nonneg.2 he)

/-- The class of the pair may be lowered, as the images of the smaller class are among its
images. -/
theorem mono_left (h : ImagesInHull δ e p B) (le : a ≤ p.1) : ImagesInHull δ e (a, p.2) B :=
  fun _ _ _ g τ S hS => h g τ S (le g τ hS)

/-- **Common factors.** Take the Kronecker product (the sum of classes) of `p` and of all members of
`B` with a tensor `u` of mass at most `exp m`. Then `ImagesInHull` persists, with the loss raised by
`δ m`. -/
theorem add_right (h : ImagesInHull δ e p B) (hδ : 0 ≤ δ) {m : ℕ}
    (hu : u.1.mass ≤ exp m) : ImagesInHull δ (e + δ * m) (p + u) ((· + u) '' B) := by
  -- Let `u` be the class of `U`. An image of a product with `U` is a contraction `Φ R` of an image
  -- `R` with the weights of `U`, and a form on `Φ R` is a form on `R`, of a larger mass.
  obtain ⟨b, z⟩ := u
  obtain ⟨U, rfl⟩ := b.exists_classOf_eq
  intro W A _ g τ S hS
  let Φ (R : A × U.Ω → K) (x) := ∑ s, U.weight s * R (x, s)
  have pull (φ R) : φ ⬝ᵥ Φ R = (φ ⊠ U.weight) ⬝ᵥ R := by
    simp [Φ, dotProduct, Fintype.sum_prod_type, mul_sum, mul_assoc]
  have curry (b) : (TensorClass.push g (b + classOf U.partitions U.weight)).images τ =
      Φ '' (TensorClass.push g b).images (τ.prod (U.partitions.push g)) := by
    rw [map_add, push_classOf_eq, images_add]
  obtain ⟨S', hS', rfl⟩ := (curry _).le hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g _ S' hS'
  -- So `S = Φ S'` is to be bounded by the `Φ (R j)`, images of the products of the `q j` with `u`.
  refine ⟨J, inferInstance, fun j => q j + (classOf U.partitions U.weight, z), fun j => Φ (R j),
    by grw [few, ← hδ, zero_mul, add_zero], fun j => ⟨q j, mem j, rfl⟩,
    fun j => (curry _).ge ⟨R j, image j, rfl⟩, fun φ c hφ t small => ?_⟩
  -- Test with the form `φ ⊠ U`, of log mass `c + m`, at the threshold `z + t`.
  have mass_le : mass (φ ⊠ U.weight) ≤ exp (c + m) := mass_kron_le_exp hφ hu
  have small' (j) : abv K ((φ ⊠ U.weight) ⬝ᵥ R j) < exp ((q j).2 + (z + t)) := by
    simpa only [pull, Prod.snd_add, add_assoc] using small j
  calc (abv K (φ ⬝ᵥ Φ S') : ℝ)
    _ = abv K ((φ ⊠ U.weight) ⬝ᵥ S') := by rw [pull]
    _ < exp (p.2 + e + δ * (c + m) + (z + t)) := bound _ (c + m) mass_le _ small'
    _ = exp (p.2 + z + (e + δ * m) + δ * c + t) := by ring_nf

/-- Points at which the tensor has no leg may be moved differently for each member of `B'`. Let
`ImagesInHull` hold for `push f a` (the class `a` with each leg `v` moved to `f v`) and `B'`.
Suppose each `(b, y) ∈ B'` has a map `r` with `r ∘ f = g` and `(push r b, y') ∈ C` for some
`y' ≤ y`; so `r` is prescribed on the range of `f` and free elsewhere. Then `ImagesInHull` holds for
`push g a` and `C`. For example, if `a` is a wire from `0` to `2` and `b` the product of wires from
`0` to `1` and from `1` to `2`, then `r` may put the relay point `1` anywhere. -/
theorem reposition {W' : Type} {f : V → W} {g : V → W'} {C : Set (TensorClass K W' × ℝ)}
    (h : ImagesInHull δ e (.push f a, x) B')
    (placed : ∀ q ∈ B', ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ C) :
    ImagesInHull δ e (.push g a, x) C := by
  -- Let `S` be an image after merging along `k`. The map `r` will depend on the term, so treat all
  -- `r` at once: merge the points `w` along the map `all` to the functions `r ↦ k (r w)`.
  intro U A _ k τ S hS
  let Maps := {r // r ∘ f = g}
  let all (w : W) (r : Maps) : U := k (r.1 w)
  -- The constant function `u` knows what `u` knows, and the other functions know nothing.
  let τ' : Partitions (Maps → U) A := τ.push (Function.const Maps)
  -- The legs of `a` go to constant functions, so `S` is also an image for `all`.
  have embed :
      (TensorClass.push k (.push g a)).images τ ⊆ (TensorClass.push all (.push f a)).images τ' := by
    have constant : Function.const Maps ∘ k ∘ g = all ∘ f :=
      funext₂ fun v r => congrArg k (congrFun r.2 v).symm
    simpa only [TensorClass.push_push, ← constant] using
      images_subset (a := .push (k ∘ g) a) (Function.const Maps)
  -- Evaluation at `r` merges the functions further, and it turns `all` into `k ∘ r`.
  have evaluate (b : TensorClass K W) (r : Maps) :
      (TensorClass.push all b).images τ' ⊆ (TensorClass.push k (.push r.1 b)).images τ := by
    -- It undoes the passage to constant functions.
    have back : τ'.push (Function.eval r) = τ := (Partitions.push_push ..).trans Partitions.push_id
    simpa only [TensorClass.push_push, ← back] using!
      images_subset (a := .push all b) (τ := τ') (Function.eval r)
  -- So the vectors `R j` that approximate `S` are images of the moved classes, which lie in `C`.
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h all τ' S (embed hS)
  choose r eq y cheap moved using fun j => placed (q j) (mem j)
  exact ⟨J, inferInstance, _, R, few, moved, fun j => evaluate _ ⟨r j, eq j⟩ (image j),
    fun φ c hφ t small => bound φ c hφ t fun j => by grw [small j, ← cheap j]⟩

/-- **Linear combinations.** A combination of few tensors with small coefficients is bounded by its
terms (`ImagesInHull`, with no allowance for the mass of the form). Take at most `exp e` tensors
`(κ, ν j)`, whose images are images of members `(b j, y j)` of `B`, and scalars with
`|c j| ≤ exp (x + e - y j)`. Then `∑ c j ν j` with the log bound `x` lies in the hull of `B`. -/
theorem sum_smul {J : Type} {s : Finset J} {c : J → K} {ν : J → Ω → K} (few : #s ≤ exp e)
    (below : ∀ j ∈ s, ∃ q ∈ B, classOf κ (ν j) ≤ q.1 ∧ abv K (c j) ≤ exp (x + e - q.2)) :
    ImagesInHull 0 e (classOf κ (∑ j ∈ s, c j • ν j), x) B := by
  -- An image is given by a box `E`, a 0-1 matrix for each leg. Apply the same `E` to each term.
  rintro W A _ g τ _ ⟨E, box, rfl⟩
  choose q mem le small using fun j : s => below j j.2
  let R (j) : A → K := fibreSum E (ν j)
  have image (j : s) : R j ∈ (TensorClass.push g (q j).1).images τ := le j g τ ⟨E, box, rfl⟩
  refine ⟨s, inferInstance, q, (R ·), by simpa, mem, image, fun φ _ _ t lt => ?_⟩
  -- Let a form `φ` be below `exp (y j + t)` on the images of the `ν j`. Then it is below
  -- `exp (x + e + t)` on each term, and so on the sum by the ultrametric inequality.
  have term (j : s) : abv K (c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    grw [map_mul, NNReal.coe_mul, small, lt, ← exp_add, ← add_assoc, sub_add_cancel]
  have sum : abv K (∑ j ∈ s, c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    simp only [← lt_toNNReal_iff_coe_lt] at term ⊢
    exact (abv K).map_sum_lt (by simp [exp_pos]) (term ⟨·, ·⟩)
  have linear : φ ⬝ᵥ fibreSum E (∑ j ∈ s, c j • ν j) = ∑ j ∈ s, c j * φ ⬝ᵥ R j := by
    simp only [R, map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simpa only [linear, zero_mul, add_zero] using sum

/-- **Few samples.** A tensor is a linear combination of single samples of weight one, each below
the scalar `1`, whose class is `0`. So with at most `exp e` samples, weights `|μ s| ≤ exp (x + e)`
and the log bound `x` it lies in the hull of the scalar `1`. -/
theorem singleton_zero_of_card_le (few : card Ω ≤ exp e) (small : ∀ s, abv K (μ s) ≤ exp (x + e)) :
    ImagesInHull 0 e (classOf κ μ, x) {0} := by
  classical
  rw [pi_eq_sum_univ' μ]
  exact sum_smul few fun s _ => ⟨0, rfl, IsSimulatedBy.single .., by simpa using small s⟩

/-- **Dropping a factor.** At all large losses the images of the scalar `1` approximate those of a
given tensor. -/
theorem eventually_singleton_zero (p : TensorClass K V × ℝ) :
    ∀ᶠ e in atTop, ImagesInHull 0 e p {0} := by
  obtain ⟨_, x⟩ := p
  obtain ⟨T, rfl⟩ := TensorClass.exists_classOf_eq ‹_›
  have small (s) : ∀ᶠ e in atTop, abv K (T.weight s) ≤ exp (x + e) :=
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_id)).eventually_ge_atTop _
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (card T.Ω), eventually_all.2 small]
    with e few small using singleton_zero_of_card_le few small

variable (K V) in
/-- The map that multiplies the log bound of a class by `t`. -/
noncomputable abbrev _root_.Tensor.scaleLogBound (t : ℝ) :
    TensorClass K V × ℝ →+ TensorClass K V × ℝ :=
  (AddMonoidHom.id _).prodMap (.mulLeft t)

/-! ### The trivial absolute value -/

variable {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ}
  {B : Set (TensorClass (𝓞 K) V × ℝ)}

/-- Over the ring of integers of a number field, with its trivial absolute value, only the order of
the log bounds counts. So all log bounds may be multiplied by `t ≥ 0`. This multiplies the exponent
by `t`. The new loss `e'` is at least `t e`, and at least `e`, as it also bounds the number of
terms. -/
theorem scale {t} (h : ImagesInHull δ e p B) (ht : 0 ≤ t) (he : e ≤ e') (he' : t * e ≤ e') :
    ImagesInHull (t * δ) e' (scaleLogBound (𝓞 K) V t p) (scaleLogBound (𝓞 K) V t '' B) := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  refine ⟨J, inferInstance, _, R, by grw [few, he], fun j => ⟨q j, mem j, rfl⟩, image,
    fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  -- A term within the old bound is within the new one. So `φ` vanishes on it, and hence on `S`.
  refine forall_abv_lt_exp_iff.1 (bound φ c hφ) fun j (cheap : (q j).2 ≤ p.2 + e + δ * c) =>
    vanishes j (?_ : t * (q j).2 ≤ t * p.2 + e' + t * δ * c)
  linarith [mul_le_mul_of_nonneg_left cheap ht]

end ImagesInHull

end Tensor
