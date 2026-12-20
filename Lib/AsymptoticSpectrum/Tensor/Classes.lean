/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.AsymptoticSpectrum.Tensor.Image

@[expose] public section

/-!
# The ordered monoid of tensors

This file makes the tensors on a set `V` of points into a preordered commutative monoid `TensorClass
K V`; the functionals of steps 1 and 2 (Seed, Geodesic functional) are monotone multiplicative
functions on it. A tensor over a commutative ring `K` is given by weights `μ` on a finite set of
samples and a partition `κ v` of the samples for each point, trivial at all but finitely many
(`WeightedSamples`). Its *images* result from applying `0`–`1` matrices to the legs. A *tensor
class* (or *class*) is a tensor up to a renaming of the samples, and `a ≤ b` says that after any
merging of the points each image of `a` is an image of `b`.

The Kronecker product is written `+`, because the logarithm of a functional is to be additive and a
class is paired with a real bound for it: in pairs `(a, x)` both entries then add. Direct sums have
no symbol. So `0` is the scalar `1`, the zero tensor is `scalar 0`, and `n • a` is a Kronecker
power. On weights `+`, `∑` and `γ • μ` keep their usual, entrywise sense.

`push y a` puts each leg `v` of `a` at the point `y v`, and merges legs that meet; `map f a` applies
a ring homomorphism `f` to the weights. The *unit tensor* (`ghz`) has the entry `1` where all
indices agree, and `0` elsewhere. A *wire* is a unit tensor with two legs, an identity matrix, by
default of size `2 × 2`. Main result (`TensorClass.exists_push_le_push_add_sum_wire`): to move the
legs of a tensor takes only boundedly many wires from the old positions to the new. A functional `F`
has the distance `d p q = log₂ F (wire p q)`, and by this result `log F` is Lipschitz in the
positions of the legs.
-/

open Finset

namespace Tensor

open Partitions

variable {K K' : Type} [CommRing K] [CommRing K'] {V V' W A B Ω Θ ι : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
  {μ : Ω → K} {ν : Θ → K}

/-- A tensor with one leg for each point `v : V`, given by weights on a finite set of samples and a
partition of the samples for each point. The leg at `v` is indexed by the parts of the partition at
`v`, and the entry at a family of parts is the total weight of their intersection. With the
partition `⊥`, into singletons, a point knows the whole sample; with `⊤`, which has one part, it
knows nothing, as all but finitely many points do. The `2 × 2` identity matrix has two samples of
weight `1`, and the partition `⊥` at two points. -/
structure WeightedSamples (K V : Type) [CommRing K] : Type 1 where
  /-- The finite set of samples. -/
  {Ω : Type}
  [fintype : Fintype Ω]
  /-- The partition at each point: which samples the point can tell apart. -/
  partitions : Partitions V Ω
  [finite : partitions.HasFiniteSupport]
  /-- The weights of the samples. -/
  weight : Ω → K

attribute [instance] WeightedSamples.fintype WeightedSamples.finite

/-- The Kronecker product of two tensors: two independent samples. -/
abbrev WeightedSamples.kron (S T : WeightedSamples K V) : WeightedSamples K V :=
  ⟨S.partitions.prod T.partitions, S.weight ⊠ T.weight⟩

variable (K V) in
/-- The *tensor classes* on the points `V`: the tensors up to a renaming of the samples, a bijection
`e` of the samples that respects the weights and the partitions. Addition is the Kronecker product,
and the preorder is simulation (`IsSimulatedBy`). One array has many classes: the `2 × 2` identity
matrix is given by two samples of weight `1`, or by four, two of them of weight `0`, and a weight
may be split among several samples. Images depend on the array only, so such classes lie below each
other (proved here only in cases, such as `IsSimulatedBy.and_of_injective`) and monotone functions
agree on them. The mass (`Mass`) can tell them apart. -/
def TensorClass : Type 1 := Quot fun S T : WeightedSamples K V => ∃ e : S.Ω ≃ T.Ω,
  (∀ s, S.weight s = T.weight (e s)) ∧ ∀ v s t, T.partitions v (e s) (e t) ↔ S.partitions v s t

variable (κ μ) in
/-- The class of the tensor with the partitions `κ` and the weights `μ`. -/
def classOf : TensorClass K V := Quot.mk _ ⟨κ, μ⟩

theorem TensorClass.exists_classOf_eq (a : TensorClass K V) :
    ∃ T : WeightedSamples K V, classOf T.partitions T.weight = a := a.exists_rep

/-- Tensors that differ by a renaming of the samples have the same class. -/
theorem classOf_congr (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (iff : ∀ v s t, κ' v (e s) (e t) ↔ κ v s t) : classOf κ μ = classOf κ' ν :=
  Quot.sound ⟨e, eq, iff⟩

/-- The class of a scalar: a tensor with one sample. Note that `scalar 1` is the `0` of the monoid,
while `scalar 0` is the zero tensor. -/
abbrev TensorClass.scalar (γ : K) : TensorClass K V := classOf ⊤ fun _ : Unit => γ

/-! ### The Kronecker product -/

/-- The neutral element for the Kronecker product is the scalar `1`. -/
instance : Zero (TensorClass K V) := ⟨.scalar 1⟩

/-- The sum `a + b` of two classes is the class of the Kronecker product of their tensors
(`WeightedSamples.kron`), not an entrywise or a direct sum. -/
instance : Add (TensorClass K V) where
  add := Quot.map₂ .kron
    (fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr (.refl _) e, by simp [eq], by simp [iff]⟩)
    fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr e (.refl _), by simp [eq], by simp [iff]⟩

/-- The Kronecker product of classes is associative and commutative, with the scalar `1` as neutral
element; `n • a` is the `n`-th Kronecker power. -/
instance : AddCommMonoid (TensorClass K V) where
  add_assoc a b c := Quot.induction_on₃ a b c fun _ _ _ =>
    classOf_congr (.prodAssoc ..) (fun _ => mul_assoc ..) fun _ _ _ => and_assoc.symm
  add_comm a b := Quot.induction_on₂ a b fun _ _ =>
    classOf_congr (.prodComm ..) (fun _ => mul_comm ..) fun _ _ _ => and_comm
  zero_add := Quot.ind fun _ => classOf_congr (.punitProd _) (by simp) (by simp)
  add_zero := Quot.ind fun _ => classOf_congr (.prodPUnit _) (by simp) (by simp)
  nsmul := nsmulRec

/-- The class of the product of two tensors is the sum of their classes. -/
theorem classOf_prod : classOf (κ.prod κ') (μ ⊠ ν) = classOf κ μ + classOf κ' ν := rfl

/-- Multiplying the weights by `γ` is the Kronecker product, written `+`, with the scalar `γ`. -/
theorem classOf_smul (γ : K) : classOf κ (γ • μ) = .scalar γ + classOf κ μ :=
  classOf_congr (Equiv.punitProd _).symm (by simp) (by simp)

@[simp] theorem classOf_one [Unique Ω] : classOf κ (1 : Ω → K) = 0 :=
  classOf_congr (.ofUnique ..) (by simp) fun v s t => by simp [Subsingleton.elim s t]

/-- The class of the product of finitely many tensors is the sum of their classes. -/
theorem classOf_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (κ : ∀ i, Partitions V (Ω i)) [∀ i, (κ i).HasFiniteSupport] (μ : ∀ i, Ω i → K) :
    classOf (.pi κ) (fun s => ∏ i, μ i (s i)) = ∑ i, classOf (κ i) (μ i) := by
  induction card_eq : Fintype.card ι generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 card_eq
    simp [← Pi.one_def]
  | succ n ih =>
    -- Split off one factor `i`.
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← ih _ _ (by simp [card_eq]), ← classOf_prod]
    exact classOf_congr (.piSplitAt i Ω) (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
      (by simp [← and_forall_ne (p := fun j => κ j _ _ _) i])

/-- The class of the `n`-th Kronecker power of a tensor is `n •` its class. -/
theorem classOf_pow (n : ℕ) :
    classOf (.pi fun _ : Fin n => κ) (fun s => ∏ l, μ (s l)) = n • classOf κ μ := by
  simp [classOf_pi _ fun _ => μ]

namespace TensorClass

/-! ### Merging points -/

/-- The homomorphism on classes that moves the leg `v` to the point `h v`, and merges the legs in
each fibre of `h` into one (`Partitions.push`). For a matrix on two points, an injective `h` places
rows and columns at two new points, and a constant `h` makes it a vector. -/
def push (h : V → V') : TensorClass K V →+ TensorClass K V' where
  toFun := Quot.map (fun T => ⟨T.partitions.push h, T.weight⟩)
    fun _ _ => .imp fun _ => .imp_right (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ =>
    classOf_congr (.refl _) (by simp) (by simp [forall_and])

variable (κ μ) in
theorem push_classOf_eq (h : V → V') : push h (classOf κ μ) = classOf (κ.push h) μ := rfl

@[simp] theorem push_id (a : TensorClass K V) : push id a = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

theorem push_push (f : V → V') (g : V' → W) (a : TensorClass K V) :
    push g (push f a) = push (g ∘ f) a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

/-- Every class comes from a tensor on a finite set `Q` of points. -/
theorem exists_finset_push_classOf_eq (a : TensorClass K V) :
    ∃ (Q : Finset V) (T : WeightedSamples K Q), push (↑) (classOf T.partitions T.weight) = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨Q, eq⟩ := T.partitions.exists_restrict_eq
  exact ⟨Q, ⟨(T.partitions ·), T.weight⟩, by simp [push_classOf_eq, eq]⟩

/-! ### Images -/

/-- The tensors that arise from a tensor of the class `a` by applying a `0`–`1` matrix to each leg.
They are functions on a set `A`, and the rows of the matrix at `v` are the parts of the partition
`τ v` of `A` (`Tensor.images`). -/
noncomputable def images (a : TensorClass K V) (τ : Partitions V A) : Set (A → K) :=
  a.liftOn (fun T => Tensor.images T.partitions T.weight τ) fun _ _ ⟨e, eq, iff⟩ => by
    have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective e.injective (by simp) eq
      fun v s t _ _ => iff v s t
    simpa using (le id τ).antisymm (ge id τ)

/-- `a ≤ b` says that whatever arises from `a` by merging legs and applying `0`–`1` matrices to them
also arises from `b` in this way (`IsSimulatedBy`). It implies that `a` is a restriction of `b`. -/
instance : Preorder (TensorClass K V) where
  le a b := ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), (push g a).images τ ⊆ (push g b).images τ
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ g τ := (h g τ).trans (h' g τ)

variable {a b : TensorClass K V} {τ : Partitions V A}

theorem images_classOf : (classOf κ μ).images τ = Tensor.images κ μ τ := rfl

/-- An image stays an image if the points are merged along `h`, for the tensor and for the
partitions of `A` alike. -/
theorem images_subset (h : V → W) : a.images τ ⊆ (push h a).images (τ.push h) :=
  Quot.inductionOn a fun _ => Set.image_mono fun _ box =>
    box.preimage h id fun v _ _ => .imp (push_apply.1 · v rfl) (push_apply.1 · v rfl)

/-- **Currying.** The images on `A` of the Kronecker product (written `+`) of `a` and `(κ, μ)` are
the images of `a` on `A × Ω`, contracted with `μ`. -/
theorem images_add : (a + classOf κ μ).images τ =
    (fun R x => ∑ u, μ u * R (x, u)) '' a.images (τ.prod κ) := by
  -- Let `a` be the class of `T`. A box in `A × (Ω × T.Ω)` is a box in `(A × Ω) × T.Ω`.
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  let e := Equiv.prodAssoc A Ω T.Ω
  let B := {E | (τ.prod (κ.prod T.partitions)).IsBox E}
  let B' := {E | ((τ.prod κ).prod T.partitions).IsBox E}
  have boxes : (e ⁻¹' ·) '' B = B' := by
    refine subset_antisymm ?_ fun E box =>
      ⟨_, box.preimage id e.symm (by simp +contextual [e]), by simp⟩
    rintro _ ⟨E, box, rfl⟩
    exact box.preimage id e (by simp +contextual [e])
  -- Sum first over `T.Ω`, then over `Ω`.
  let Φ (R : A × Ω → K) (x) := ∑ u, μ u * R (x, u)
  have sums (E) : fibreSum E (μ ⊠ T.weight) = Φ (fibreSum (e ⁻¹' E) T.weight) := by
    simp only [Φ, funext_iff, fibreSum_apply, sum_filter, Fintype.sum_prod_type, mul_sum,
      mul_ite, mul_zero]
    exact fun _ => rfl
  rw [add_comm, ← classOf_prod]
  calc (fibreSum · (μ ⊠ T.weight)) '' B
    _ = Φ '' ((fibreSum · T.weight) '' ((e ⁻¹' ·) '' B)) := by simp only [Set.image_image, sums]
    _ = Φ '' ((fibreSum · T.weight) '' B') := by rw [boxes]

/-- The Kronecker product is monotone for simulation. -/
instance : IsOrderedAddMonoid (TensorClass K V) where
  add_le_add_left a b h c W A g τ := by
    obtain ⟨T, rfl⟩ := c.exists_classOf_eq
    simp only [map_add, push_classOf_eq]
    grw [images_add, images_add, h g _]

theorem _root_.Tensor.IsSimulatedBy.classOf_le (h : IsSimulatedBy κ μ κ' ν) :
    classOf κ μ ≤ classOf κ' ν := h

/-! ### Extension of scalars -/

/-- Extension of scalars along `f`: the homomorphism on classes that applies `f` to each weight. -/
def map (f : K →+* K') : TensorClass K V →+ TensorClass K' V where
  toFun := Quot.map (fun T => ⟨T.partitions, f ∘ T.weight⟩)
    fun _ _ => .imp fun _ => .imp_left (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ => classOf_congr (.refl _) (by simp) (by simp)

variable {f : K →+* K'}

theorem map_classOf : map f (classOf κ μ) = classOf κ (f ∘ μ) := rfl

@[simp] theorem map_push (h : V → W) : map f (push h a) = push h (map f a) :=
  Quot.inductionOn a fun _ => rfl

/-- After any merging `g` of the legs, the images of the extension of a class are the extensions of
its images. -/
theorem images_push_map (g : V → W) {τ : Partitions W A} :
    (push g (map f a)).images τ = (f ∘ ·) '' (push g a).images τ := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [map_classOf, push_classOf_eq, images_classOf, Tensor.images, Set.image_image,
    Function.comp_def, fibreSum]

/-- The order of classes persists after extension of scalars. -/
theorem map_mono (le : a ≤ b) : map f a ≤ map f b :=
  fun _ _ g τ => by grw [images_push_map, images_push_map, le g τ]

/-! ### Unit tensors and wires -/

variable [Fintype A] [Fintype B] [Finite V]

variable (A) in
/-- The unit tensor `∑ i : A, eᵢ ⊗ ⋯ ⊗ eᵢ`, called GHZ (Greenberger–Horne–Zeilinger) tensor in
quantum information: samples in `A` that all points know, with all weights `1`. Its entry is `1` if
all legs have the same index and `0` otherwise. -/
def ghz : TensorClass K V := classOf ⊥ (1 : A → K)

@[simp] theorem map_ghz : map f (ghz A : TensorClass K V) = ghz A := by
  simp [ghz, map_classOf, Function.comp_def, Pi.one_def]

/-- The `n`-th power of the unit tensor on `A` is the unit tensor on `n`-tuples. -/
theorem nsmul_ghz (n : ℕ) : (n • ghz A : TensorClass K V) = ghz (Fin n → A) :=
  (classOf_pow n).symm.trans (classOf_congr (.refl _) (by simp) (by simp [funext_iff]))

/-- A unit tensor is simulated by a unit tensor with at least as many indices. -/
theorem ghz_mono [Nonempty V] (h : Fintype.card A ≤ Fintype.card B) :
    (ghz A : TensorClass K V) ≤ ghz B := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact IsSimulatedBy.of_injective e.injective (by simp) (by simp +contextual [eq_comm]) (by simp)

/-- A value with at most `2 ^ l` possibilities can be written with `l` bits: a unit tensor with at
most `2 ^ l` indices is simulated by `l` unit tensors with two indices, wherever the legs are. -/
theorem push_ghz_le_nsmul [Nonempty V] (f : V → W) {l : ℕ} (h : Fintype.card A ≤ 2 ^ l) :
    push f (ghz A : TensorClass K V) ≤ l • push f (ghz Bool) := by
  rw [← map_nsmul, nsmul_ghz]
  exact IsSimulatedBy.push (ghz_mono (by simpa)) f

/-- A unit tensor with legs at some points is simulated by the unit tensor with legs at all
points. -/
theorem push_ghz_le [Finite V'] (f : V' → V) : push f (ghz A) ≤ (ghz A : TensorClass K V) :=
  IsSimulatedBy.of_le bot_le

variable (K) in
/-- The *wire* from `p` to `q`: the identity matrix on `A` with its legs at `p` and `q`, a unit
tensor with two legs. Where `A` is not given, the index is one bit and the
matrix is `2 × 2`. For `p = q` the legs merge, and the result is a vector of ones at this point. -/
def wire (p q : W) (A : Type := Bool) [Fintype A] : TensorClass K W :=
  push ![p, q] (ghz A)

@[simp] theorem push_wire (y : W → V') (p q : W) :
    push y (wire K p q A) = wire K (y p) (y q) A :=
  (push_push ..).trans (congrArg (push · _) (FinVec.map_eq y ![p, q]).symm)

/-- A wire has no direction. -/
theorem wire_comm (p q : W) : wire K p q A = wire K q p A :=
  classOf_congr (.refl _) (fun _ => rfl) (by simp [Fin.forall_fin_two, and_comm])

/-- **Sending an index along a wire.** Take weights `μ` with two families of partitions, and a map
`i` from the samples to `A` that is constant on the parts of `κ p`. Let each part of `κ w` lie in a
part of `κ' w`; for `w = q` this is asked only of its samples with one value of `i`. Then the tensor
`(κ', μ)` is simulated (`≤`) by the Kronecker product (`+`) of `(κ, μ)` and the identity matrix on
`A` with legs at `p` and `q` (`wire`): the point `p` tells `q` the value of `i`. -/
theorem classOf_le_add_wire {κ κ' : Partitions W Ω} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
    {p q : W} (i : Ω → A) (knows : κ p ≤ .ker i)
    (learns : ∀ w s t, κ w s t → (q = w → i s = i t) → κ' w s t) :
    classOf κ' μ ≤ classOf κ μ + wire K p q A := by
  -- In the product keep the samples in which the wire carries the index.
  refine IsSimulatedBy.of_injective (h := fun s => (s, i s)) (fun _ _ => congrArg Prod.fst)
    (by simp) ?onto ?known
  case onto =>
    -- The point `p`, leg `0` of the wire, can compare the index with that on the wire.
    refine fun (t, a) _ near => ⟨t, Prod.ext rfl ?_⟩
    obtain ⟨_, ⟨s, -, rfl⟩, part, index⟩ := near p
    calc i t = i s := knows part
      _ = a := (push_apply.1 index 0 rfl).symm
  case known =>
    -- The point `q`, leg `1` of the wire, reads the index off the wire.
    exact fun w s _ t _ ⟨part, index⟩ => learns w s t part (push_apply.1 index 1)

variable (K) in
/-- The `2 × 2` identity matrix with legs at `p` and `r` is simulated (`≤`) by the Kronecker product
(`+`) of the one at `p`, `q` and the one at `q`, `r`, for any third point `q`. -/
theorem wire_le_add_wire (p q r : W) : wire K p r ≤ wire K p q + wire K q r :=
  -- The point `q` knows the bit of the first wire and sends it on to `r`.
  classOf_le_add_wire id (fun _ _ same => push_apply.1 same 1 rfl)
    (by simp +contextual [Fin.forall_fin_two])

/-- **Moving all legs.** For each tensor class `a` there are a finite set `Q` of legs and a number
`n` such that `a` with its legs placed by any map `y'` is simulated by `a` with its legs placed by
any map `y`, times `n` identity matrices of size two (`wire`) between `y v` and `y' v` for each
`v ∈ Q`. This bounds how the value of a monotone multiplicative function depends on the positions of
the legs. -/
theorem exists_push_le_push_add_sum_wire (a : TensorClass K V') : ∃ (Q : Finset V') (n : ℕ),
    ∀ {W} (y y' : V' → W), push y' a ≤ push y a + ∑ v : Q, n • wire K (y v) (y' v) := by
  -- Move the legs one after the other: `moved S` has the legs in `S` at their new points.
  classical
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  refine ⟨Q, Fintype.card T.Ω, fun {W} y y' => ?_⟩
  let moved (S : Finset Q) :=
    classOf (T.partitions.push fun v => if v ∈ S then y' v else y v) T.weight
  suffices ∀ S, moved S ≤ moved ∅ + ∑ v ∈ S, Fintype.card T.Ω • wire K (y v) (y' v) by
    simpa [moved, push_push, push_classOf_eq, Function.comp_def] using this univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert v S new ih =>
    -- The old point `y v` sends the part at `v` to the new one, which takes `#Ω` bits at most.
    have sent : moved (insert v S) ≤ moved S + wire K (y v) (y' v) (Quotient (T.partitions v)) := by
      refine classOf_le_add_wire (⟦·⟧) (fun s t same => ?knows) fun w s t same part => ?learns
      case knows => exact Quotient.sound (push_apply.1 same v (ite_eq_right new))
      -- A leg `u` placed at `w` is `v`, whose part came along the wire, or was there before.
      refine push_apply.2 fun u placed => ?_
      obtain rfl | ne := eq_or_ne u v
      · exact Quotient.exact (part (by simpa using placed))
      · exact push_apply.1 same u (by simpa [ne] using placed)
    have bits : wire K (y v) (y' v) (Quotient (T.partitions v)) ≤
        Fintype.card T.Ω • wire K (y v) (y' v) :=
      push_ghz_le_nsmul _ ((Fintype.card_quotient_le _).trans Nat.lt_two_pow_self.le)
    grw [sent, bits, ih, sum_insert new, add_assoc, add_comm (∑ _ ∈ S, _)]

end TensorClass

end Tensor
