/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.Combinatorics.Setoid

@[expose] public section

/-!
# Tensors as weighted samples, and their images under `0`–`1` matrices

This folder sets up the tensors that steps 1 and 2 (Seed, Geodesic functional) rank by functionals,
in the manner of Strassen's asymptotic spectrum. This file defines tensors and a preorder on them,
and `Classes`, the main file, makes them an ordered monoid. Then `Scalars` defines the scalars,
`Mass` the arithmetic size of a tensor, and `RealPowers` the rings to which scalars are extended.

A tensor over a commutative ring `K` has one leg (index position) at each *point* `v : V`; in step 2
these are points of a plane. It is given by a finite set `Ω` of *samples*, weights `μ : Ω → K`, and
a partition `κ v` of `Ω` for each `v`; we say that `v` *knows* the part of a sample. The parts index
the leg at `v`, and an entry is the total weight of an intersection of parts. A matrix `M` has the
samples `(i, j)` with the weights `M i j`; one point knows `i`, the other `j`. Merging legs would
change the type of an array `(∀ v, I v) → K`; here it changes only the partitions.

An *image* (`images`) results from applying a `0`–`1` matrix to each leg: the images of `M` are the
`P M Q` with `0`–`1` matrices `P` and `Q`. A *restriction* in Strassen's sense allows all matrices,
and so loses control of the arithmetic size of the entries. A tensor is *simulated* by another if,
after any merging of the points, all its images are images of the other
(`IsSimulatedBy`). Functionals are monotone for this preorder, and for an approximate form `≼` of it
(`New.Seed.Tensor.AsymptoticRestriction`). Main results: dropping indices
(`IsSimulatedBy.of_injective`) or identifying them (`IsSimulatedBy.of_sum_fiber`) gives a simulated
tensor, and for vectors only the subset sums count (`IsSimulatedBy.of_forall_exists_sum_eq`).

Reference: Christandl, Vrana, Zuiddam, Universal points in the asymptotic spectrum of tensors, 2017,
§1.1 (tensors, restriction); Kushilevitz, Nisan, Communication Complexity, 1997, §1.2 (rectangles).
-/

open Finset

namespace Tensor

/-! ### Partitions and boxes -/

/-- A partition of the set `Ω` of samples for each point `v : V`. Its parts index the leg of a
tensor at `v`, and the part of a sample is what `v` *knows* of it. An array `μ i j k` with three
legs has the samples `(i, j, k)`, and each of the three points knows one coordinate. The `2 × 2`
identity matrix needs only two samples of weight `1`, which both points tell apart. -/
abbrev Partitions (V Ω : Type) : Type := V → Setoid Ω

namespace Partitions

variable {V W Ω Θ ι : Type} {Ξ : ι → Type} (κ : Partitions V Ω) (κ' : Partitions V Θ)

/-- The partitions obtained by merging the points along `g`, that is, by moving the leg `v` to the
point `g v`. The partition at `w` is the common refinement of the `κ v` with `g v = w`, and has a
single part if there is no such `v`. -/
@[instance_reducible]
def push (g : V → W) : Partitions W Ω := fun w => ⨅ (v) (_ : g v = w), κ v

/-- The product partitions on pairs of samples: at each point two pairs are equivalent if their
first entries and their second entries are. -/
@[instance_reducible]
def prod : Partitions V (Ω × Θ) := fun v => (κ v).prod (κ' v)

/-- The product partitions on tuples of samples: at each point two tuples are equivalent if their
entries are, index by index. -/
@[instance_reducible]
def pi (κ : ∀ i, Partitions V (Ξ i)) : Partitions V (∀ i, Ξ i) := fun v => @piSetoid _ _ (κ · v)

/-- The partitions in which the point `v` knows the whole sample and the other points know nothing:
into singletons at `v`, and with a single part elsewhere. With any weights this is a vector, a
tensor with one leg, at `v`. -/
abbrev single (Ω : Type) (v : V) : Partitions V Ω := push ⊥ fun _ : Unit => v

/-- The partitions that agree with `κ` at the points of the finite set `Q`, and have a single part
at the other points. -/
abbrev restrict (Q : Finset V) : Partitions V Ω := push (fun v : Q => κ v) (↑)

/-- The *box hull* of a set `E` of samples: the samples that are equivalent, for each point `v`, to
some element of `E` under `κ v`. For the coordinates of a product it is the product of the
projections of `E`. It is the least box (`IsBox`) that contains `E`. -/
def boxHull (E : Set Ω) : Set Ω := {s | ∀ v, ∃ t ∈ E, κ v s t}

/-- The set `E` of samples is a *box*: it contains its box hull. Equivalently, `E` is an
intersection of unions of parts of `κ v`, one union for each `v`. For the coordinates of a product
these are the products of subsets (combinatorial rectangles). -/
def IsBox (E : Set Ω) : Prop := ∀ s ∈ κ.boxHull E, s ∈ E

/-- At all but finitely many points the partition is trivial, so the tensor has only finitely many
legs with more than one index. -/
class HasFiniteSupport : Prop where
  /-- For all but finitely many points all samples are equivalent. -/
  eventually_rel : ∀ᶠ v in .cofinite, ∀ s t, κ v s t

variable {κ κ'}

@[simp] theorem mem_boxHull {E s} : s ∈ κ.boxHull E ↔ ∀ v, ∃ t ∈ E, κ v s t := .rfl

@[simp] theorem push_apply {g : V → W} {w s t} : κ.push g w s t ↔ ∀ v, g v = w → κ v s t :=
  Setoid.iInf_iff.trans (forall_congr' fun _ => Setoid.iInf_iff)

/-- Merging points is right adjoint to pulling partitions back: `κ'` refines `κ.push g` if and only
if `κ'` at `g v` refines `κ` at `v` for all `v`. -/
theorem le_push_iff {g : V → W} {κ' : Partitions W Ω} : κ' ≤ κ.push g ↔ ∀ v, κ' (g v) ≤ κ v :=
  ⟨fun le v _ _ known => push_apply.1 (le _ known) v rfl, fun h _ => le_iInf₂ fun | v, rfl => h v⟩

theorem le_restrict {Q : Finset V} : κ ≤ κ.restrict Q := le_push_iff.2 fun _ => le_rfl

theorem push_val_apply {S : V → Prop} {κ : Partitions (Subtype S) Ω} {v s t} :
    κ.push Subtype.val v s t ↔ ∀ h : S v, κ ⟨v, h⟩ s t :=
  push_apply.trans ⟨fun known mem => known ⟨v, mem⟩ rfl, fun | known, ⟨_, mem⟩, rfl => known mem⟩

@[simp high] theorem restrict_apply {Q : Finset V} {v s t} :
    κ.restrict Q v s t ↔ (v ∈ Q → κ v s t) := push_val_apply

@[simp] theorem prod_apply {v s t} : κ.prod κ' v s t ↔ κ v s.1 t.1 ∧ κ' v s.2 t.2 := .rfl

@[simp] theorem pi_apply {κ : ∀ i, Partitions V (Ξ i)} {v s t} :
    pi κ v s t ↔ ∀ i, κ i v (s i) (t i) := .rfl

@[ext] theorem ext {κ' : Partitions V Ω} (h : ∀ v s t, κ v s t ↔ κ' v s t) : κ = κ' :=
  funext fun v => Setoid.ext (h v)

/-- Partitions that are trivial outside a set `S` of points are given by their values on `S`. -/
theorem eq_push_val {S : V → Prop} {κ' : Partitions (Subtype S) Ω}
    (outside : ∀ v, ¬S v → ∀ s t, κ v s t)
    (inside : ∀ v (h : S v) s t, κ v s t ↔ κ' ⟨v, h⟩ s t) : κ = κ'.push Subtype.val := by
  ext v s t
  rw [push_val_apply]
  by_cases h : S v
  · simp [h, inside]
  · simp [h, outside]

@[simp] theorem push_id : κ.push id = κ := ext (by simp)

@[simp] theorem push_push {W' : Type} (f : V → W) (g : W → W') :
    (κ.push f).push g = κ.push (g ∘ f) :=
  -- Right adjoints compose.
  eq_of_forall_le_iff fun κ' => by
    rw [le_push_iff, le_push_iff, ← Pi.le_def, le_push_iff]
    rfl

theorem subset_boxHull {E} : E ⊆ κ.boxHull E := fun s mem _ => ⟨s, mem, Setoid.refl' ..⟩

theorem isBox_boxHull {E} : κ.IsBox (κ.boxHull E) := fun _ near v =>
  have ⟨_, mem, rel⟩ := near v
  (mem v).imp fun _ => .imp_right ((κ v).trans' rel)

/-- The preimage of a box under a map `e` of samples is a box, provided that for each `v` the part
of `s` at the point `g v` determines the part of `e s` at `v`. In particular a box stays a box when
points are merged. -/
theorem IsBox.preimage {E} (hE : κ.IsBox E) {κ' : Partitions W Θ} (g : V → W) (e : Θ → Ω)
    (known : ∀ v s t, κ' (g v) s t → κ v (e s) (e t)) : κ'.IsBox (e ⁻¹' E) :=
  fun _ near => hE _ fun v => (near (g v)).elim fun t ht => ⟨e t, ht.1, known _ _ _ ht.2⟩

variable (κ) in
/-- Partitions of finite support are equal to `κ.restrict Q` for some finite set `Q` of points. -/
theorem exists_restrict_eq [h : κ.HasFiniteSupport] : ∃ Q, κ.restrict Q = κ := by
  -- Take the points at which the partition has more than one part.
  obtain ⟨Q, hQ⟩ := (Filter.eventually_cofinite.1 h.1).exists_finset
  have outside (v) (hv : v ∉ Q) : ∀ s t, κ v s t := not_not.1 ((hQ v).not.1 hv)
  exact ⟨Q, (eq_push_val outside fun _ _ _ _ => .rfl).symm⟩

instance [Finite V] : κ.HasFiniteSupport := ⟨Set.toFinite _⟩

instance [Subsingleton Ω] : κ.HasFiniteSupport :=
  ⟨.of_forall fun v s t => Subsingleton.elim s t ▸ (κ v).refl' s⟩

instance [h : κ.HasFiniteSupport] (g : V → W) : (κ.push g).HasFiniteSupport := by
  -- For all but finitely many `w`, the partition is trivial at each point over `w`.
  have fibres : ∀ᶠ w in .cofinite, ∀ v, g v = w → ∀ s t, κ v s t :=
    Filter.eventually_comap.1 (h.1.filter_mono (Filter.comap_cofinite_le g))
  exact ⟨fibres.mono (by simp +contextual)⟩

instance [h : κ.HasFiniteSupport] [h' : κ'.HasFiniteSupport] : (κ.prod κ').HasFiniteSupport :=
  ⟨(h.1.and h'.1).mono fun _ h _ _ => ⟨h.1 .., h.2 ..⟩⟩

instance [Finite ι] {κ : ∀ i, Partitions V (Ξ i)} [h : ∀ i, (κ i).HasFiniteSupport] :
    (pi κ).HasFiniteSupport :=
  ⟨(Filter.eventually_all.2 (h · |>.1)).mono fun _ h _ _ _ => h ..⟩

end Partitions

open Partitions

variable {K : Type} [CommRing K] {V W A Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} {τ : Partitions V A} {μ : Ω → K} {ν : Θ → K}

/-! ### Images -/

/-- The product `μ ⊠ ν` of two weights, on pairs of samples. With `Partitions.prod` it gives the
Kronecker product of tensors. -/
@[simp] def kron (μ : Ω → K) (ν : Θ → K) (s : Ω × Θ) : K := μ s.1 * ν s.2

@[inherit_doc] scoped infixl:70 " ⊠ " => Tensor.kron

omit [Fintype Ω] [Fintype Θ] in
theorem kron_one (μ : Ω → K) : μ ⊠ (1 : Θ → K) = (μ ·.1) := funext fun _ => mul_one _

open Classical in
/-- The linear map given by the `0`–`1` matrix `E`: the value at `a` is the total weight of the
samples `s` with `(a, s) ∈ E`. -/
@[simps] noncomputable def fibreSum (E : Set (A × Ω)) : (Ω → K) →ₗ[K] A → K where
  toFun μ a := ∑ s with (a, s) ∈ E, μ s
  map_add' := by simp [funext_iff, sum_add_distrib]
  map_smul' := by simp [funext_iff, mul_sum]

/-- The *images* of the tensor `(κ, μ)`: the arrays obtained by applying a matrix with entries `0`
and `1` to each leg. Tensors are compared through these sets. Formally, the array is indexed by a
set `A` with partitions `τ` (typically a product with its coordinates), and its value at `a` is the
total weight of `{s | (a, s) ∈ E}`, for a box `E` in `A × Ω`. A box is one `0`–`1` matrix for each
leg. For a matrix `M` take `Ω = I × J` and `A = I' × J'`. The boxes are the sets of the
`((i', j'), (i, j))` with `P i' i = 1` and `Q j j' = 1`, so the images are exactly the `P M Q` with
`0`–`1` matrices `P` and `Q`. -/
noncomputable def images (κ : Partitions V Ω) (μ : Ω → K) (τ : Partitions V A) : Set (A → K) :=
  (fibreSum · μ) '' {E | (τ.prod κ).IsBox E}

/-! ### Simulation -/

/-- The tensor `(κ, μ)` is *simulated* by `(κ', ν)`: after any merging `g` of the points, each image
of the first is an image of the second, on every set `A` with partitions `τ`. For example, a
submatrix is simulated by the whole matrix. -/
def IsSimulatedBy (κ : Partitions V Ω) (μ : Ω → K) (κ' : Partitions V Θ) (ν : Θ → K) : Prop :=
  ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), images (κ.push g) μ τ ⊆ images (κ'.push g) ν τ

namespace IsSimulatedBy

/-- **Dropping indices.** A subtensor `(κ, μ)` of `(κ', ν)` is simulated by it. Precisely, let `h`
be an injection of samples, and let `B` be the box hull of the `h s` with `μ s ≠ 0`. Suppose that:
* `eq`: `μ s = ν (h s)` whenever `h s ∈ B`;
* `onto`: `ν` vanishes on the members of `B` outside the range of `h`;
* `known`: on the support of `μ`, the part of `h s` for `κ' v` determines that of `s` for `κ v`.

The samples outside `B` do not matter, because the points can drop them, each on its own leg. To
keep the row `0` of a matrix `ν` take `h j = (0, j)`; then `B` lies in this row, and the other rows
are arbitrary. But one cannot keep just the diagonal, for which `B` is the whole matrix. -/
theorem of_injective {h : Ω → Θ} (injective : h.Injective)
    (eq : ∀ s, h s ∈ κ'.boxHull (h '' μ.support) → μ s = ν (h s))
    (onto : ∀ t ∈ ν.support, t ∈ κ'.boxHull (h '' μ.support) → t ∈ Set.range h)
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v (h s) (h s') → κ v s s') :
    IsSimulatedBy κ μ κ' ν := by
  -- For a box `E` take the box hull `E'` of the `(a, h s)` with `(a, s) ∈ E` and `μ s ≠ 0`.
  classical
  rintro W A g τ _ ⟨E, box, rfl⟩
  let E' := (τ.prod (κ'.push g)).boxHull (Prod.map id h '' {y ∈ E | μ y.2 ≠ 0})
  have hull {a t} (mem : (a, t) ∈ E') (w) :
      ∃ y ∈ E, μ y.2 ≠ 0 ∧ τ w a y.1 ∧ ∀ v, g v = w → κ' v t (h y.2) := by
    simpa [and_assoc, -Prod.exists] using mem w
  -- By `known`, on the support of `μ` the new box selects the same samples as the old one.
  have mem_iff {a s} (ne : μ s ≠ 0) : (a, h s) ∈ E' ↔ (a, s) ∈ E := by
    refine ⟨fun mem => box _ fun w => ?_, fun mem => subset_boxHull ⟨_, ⟨mem, ne⟩, rfl⟩⟩
    obtain ⟨y, hy, ne', row, part⟩ := hull mem w
    exact ⟨y, hy, row, push_apply.2 fun v eq => known v s ne _ ne' (part v eq)⟩
  have near {a t} (mem : (a, t) ∈ E') : t ∈ κ'.boxHull (h '' μ.support) := fun v => by
    obtain ⟨y, -, ne, -, part⟩ := hull mem (g v)
    exact ⟨h y.2, ⟨y.2, ne, rfl⟩, part v rfl⟩
  -- So the two images agree: compare both with the sum over the `s` with `(a, h s) ∈ E'`.
  refine ⟨E', isBox_boxHull, funext fun a => ?_⟩
  calc ∑ t with (a, t) ∈ E', ν t
    _ = ∑ s with (a, h s) ∈ E', ν (h s) := by
      simp only [sum_filter]
      refine (Fintype.sum_of_injective h injective _ _ (fun t outside => ?_) fun _ => rfl).symm
      exact ite_eq_right_iff.2 fun mem => of_not_not fun ne => outside (onto t ne (near mem))
    _ = ∑ s with (a, h s) ∈ E', μ s :=
      sum_congr rfl fun s mem => (eq s (near (mem_filter.1 mem).2)).symm
    _ = ∑ s with (a, s) ∈ E, μ s := sum_congr_of_eq_on_inter (by grind) (by grind) (by simp)

/-- With the same partitions, the weights `ν` simulate `μ` if they agree with `μ` on the box hull of
the support of `μ`. -/
theorem of_eq {ν : Ω → K} (eq : ∀ t ∈ κ.boxHull μ.support, ν t = μ t) : IsSimulatedBy κ μ κ ν :=
  of_injective Function.injective_id (by simpa [eq_comm] using eq) (by simp) fun _ _ _ _ _ => id

/-- With the same weights, partitions that are finer on the support simulate the given ones. -/
theorem of_le_on_support {κ' : Partitions V Ω}
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v s s' → κ v s s') :
    IsSimulatedBy κ μ κ' μ :=
  of_injective Function.injective_id (fun _ _ => rfl) (by simp) known

/-- With the same weights, finer partitions simulate coarser ones. -/
theorem of_le {κ' : Partitions V Ω} (finer : κ' ≤ κ) : IsSimulatedBy κ μ κ' μ :=
  of_le_on_support fun v _ _ _ _ known => finer v known

/-- **Identifying indices.** Let `μ` be the sum of `ν` over the fibres of a map `f` of samples.
Suppose that on the support of `ν`, for each point `v`, the part of `t` for `κ' v` determines that
of `f t` for `κ v`. Then `(κ, μ)` is simulated by `(κ', ν)`. For example, `f (i, j) = j` adds up the
rows of a matrix. -/
theorem of_sum_fiber [DecidableEq Ω] (f : Θ → Ω) (eq : ∀ s, μ s = ∑ t with f t = s, ν t)
    (known : ∀ v, ∀ t ∈ ν.support, ∀ t' ∈ ν.support, κ' v t t' → κ v (f t) (f t')) :
    IsSimulatedBy κ μ κ' ν := by
  -- Pull back the partitions and the boxes along `f`; on the support `κ'` refines these partitions.
  classical
  have refined : IsSimulatedBy (fun v => (κ v).comap f) ν κ' ν := of_le_on_support known
  rintro W A g τ _ ⟨E, box, rfl⟩
  refine refined g τ ⟨Prod.map id f ⁻¹' E, box.preimage id _ ?_, funext fun a => ?_⟩
  · simp +contextual [Setoid.comap_rel]
  · simp [eq, sum_fiberwise_eq_sum_filter]

/-- An entrywise sum arises from the direct sum, with the weight `μ i s` on the sample `(s, i)`, by
forgetting the index `i`, whatever the points know of it. -/
protected theorem sum (μ : Θ → Ω → K) (κ' : Partitions V Θ) :
    IsSimulatedBy κ (∑ i, μ i) (κ.prod κ') fun s => μ s.2 s.1 := by
  classical
  exact of_sum_fiber Prod.fst (by simp [sum_filter, Fintype.sum_prod_type_right])
    fun _ _ _ _ _ => And.left

/-- A point `v` may drop the samples outside an event `E` that is a union of its parts. -/
protected theorem ite {E : Ω → Prop} [DecidablePred E] {v : V} (knows : κ v ≤ .ker E) :
    IsSimulatedBy κ (fun s => if E s then μ s else 0) κ μ := by
  refine of_eq fun t near => ?_
  obtain ⟨s, support, same⟩ := near v
  have kept : E t := (knows same).mpr (ite_ne_right_iff.1 support).1
  simp [kept]

/-- The scalar `γ` simulates the tensor in which one sample has the weight `γ` and all others have
the weight zero. -/
theorem single [DecidableEq Ω] (s : Ω) (γ : K) :
    IsSimulatedBy κ (Pi.single s γ) ⊤ fun _ : Unit => γ :=
  of_sum_fiber (fun _ => s)
    (by simp +contextual [Pi.single_apply, filter_const, apply_ite, eq_comm]) (by simp)

/-- Samples of weight zero may be dropped, and the others renamed. Let `f` be injective with image
containing the support of `ν`, and `μ = ν ∘ f`. If on the support of `μ` the partitions `κ` are the
pull-backs of the partitions `κ'`, each of the two tensors simulates the other. -/
theorem and_of_injective {f : Ω → Θ} (hf : f.Injective) (support : ∀ t, ν t ≠ 0 → t ∈ Set.range f)
    (eq : ∀ s, μ s = ν (f s)) (iff : ∀ v s t, μ s ≠ 0 → μ t ≠ 0 → (κ' v (f s) (f t) ↔ κ v s t)) :
    IsSimulatedBy κ μ κ' ν ∧ IsSimulatedBy κ' ν κ μ := by
  classical
  have extended (t) : ν t = ∑ s with f s = t, μ s := by
    obtain ⟨s, rfl⟩ | outside := em (t ∈ Set.range f)
    · simp [hf.eq_iff, sum_filter, eq]
    · rw [not_not.1 (mt (support t) outside), sum_eq_zero (by grind)]
  exact ⟨of_injective hf (fun s _ => eq s) (fun t ne _ => support t ne)
      fun v s hs t ht => (iff v s t hs ht).1,
    of_sum_fiber f extended fun v s hs t ht => (iff v s t hs ht).2⟩

/-- Renaming the samples and refining the partitions gives a tensor that simulates the given one. -/
theorem of_equiv (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (known : ∀ v s s', κ' v (e s) (e s') → κ v s s') : IsSimulatedBy κ μ κ' ν :=
  of_injective e.injective (fun s _ => eq s) (by simp) fun v s _ s' _ => known v s s'

/-- **For vectors only the subset sums count.** Let there be a single point, so that tensors are
vectors; for the partition `⊥` into singletons the entries are the weights. If each sum of some of
the weights `μ s` is a sum of some of the `ν t`, then all images of the first tensor are images of
the vector `ν`. For example, `(1, 2, 4)` simulates the vector of seven ones. -/
theorem of_forall_exists_sum_eq {κ : Partitions Unit Ω}
    (h : ∀ F : Finset Ω, ∃ G : Finset Θ, ∑ t ∈ G, ν t = ∑ s ∈ F, μ s) : IsSimulatedBy κ μ ⊥ ν := by
  -- Only the place `g ()` of the leg knows samples. So a box `E` is given by a box `H` of rows and
  -- a set `F c` of samples for each class `c` of rows at `g ()`.
  classical
  choose G sum_eq using h
  rintro W A g τ _ ⟨E, box, rfl⟩
  let H := τ.boxHull (Prod.fst '' E)
  let F (c : Quotient (τ (g ()))) : Finset Ω := {s | ∃ b : A, ⟦b⟧ = c ∧ (b, s) ∈ E}
  have slice {a s} : (a, s) ∈ E ↔ a ∈ H ∧ s ∈ F ⟦a⟧ := by
    refine ⟨fun mem => ⟨subset_boxHull ⟨_, mem, rfl⟩, mem_filter.2 ⟨mem_univ s, a, rfl, mem⟩⟩,
      fun ⟨ha, hs⟩ => box (a, s) fun w => ?_⟩
    -- Conversely, at each point `w` such a pair `(a, s)` looks like a member of the box `E`.
    change ∃ z ∈ E, τ w a z.1 ∧ κ.push g w s z.2
    obtain rfl | ne := eq_or_ne (g ()) w
    · obtain ⟨-, b, same, mem⟩ := mem_filter.1 hs
      exact ⟨(b, s), mem, Quotient.exact same.symm, Setoid.refl' ..⟩
    · obtain ⟨_, ⟨z, mem, rfl⟩, same⟩ := ha w
      exact ⟨z, mem, same, by simp [ne]⟩
  -- Replace each `F c` by a set with the same sum. This gives again a box.
  let E' := {z : A × Θ | z.1 ∈ H ∧ z.2 ∈ G (F ⟦z.1⟧)}
  refine ⟨E', fun (a, t) near => ⟨?row, ?entry⟩, funext fun a => ?sum⟩
  case row =>
    -- At each point `w` the row `a` looks like a member of the box `H`.
    refine isBox_boxHull a fun w => ?_
    obtain ⟨⟨b, _⟩, ⟨hb, -⟩, same, -⟩ := near w
    exact ⟨b, hb, same⟩
  case entry =>
    -- The point `g ()` knows the class of `a` and the sample `t`.
    obtain ⟨⟨b, t'⟩, ⟨-, mem : t' ∈ G (F ⟦b⟧)⟩, same, known⟩ := near (g ())
    have part : (⟦a⟧ : Quotient (τ (g ()))) = ⟦b⟧ := Quotient.sound same
    have sample : t = t' := push_apply.1 known () rfl
    exact show t ∈ G (F ⟦a⟧) by rwa [part, sample]
  case sum =>
    by_cases ha : a ∈ H
    · -- The slices at `a` are `G (F ⟦a⟧)` and `F ⟦a⟧`.
      simpa [E', slice, ha] using sum_eq (F ⟦a⟧)
    · -- Both slices are empty.
      simp [E', slice, ha]

theorem trans {Ξ : Type} [Fintype Ξ] {κ'' : Partitions V Ξ} {ξ : Ξ → K}
    (h : IsSimulatedBy κ μ κ' ν) (h' : IsSimulatedBy κ' ν κ'' ξ) : IsSimulatedBy κ μ κ'' ξ :=
  fun _ _ g τ => (h g τ).trans (h' g τ)

/-- Simulation is preserved by merging points. -/
protected theorem push (h : IsSimulatedBy κ μ κ' ν) (f : V → W) :
    IsSimulatedBy (κ.push f) μ (κ'.push f) ν :=
  fun _ _ g τ => by simpa only [push_push] using h (g ∘ f) τ

end IsSimulatedBy

end Tensor
