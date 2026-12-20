module

public import Mathlib

/-!
A finite dictionary criterion for dyadic approximation of rational tensors.

The coordinates at a site can be arbitrary finite types. A copy in the
matrix approximation uses one local matrix at each site. In the other
description, a single finite dictionary must work for all sufficiently
large powers at the chosen precision and overhead.

The layout, packet and test formulations are adapted from OpenAI's Lean
library (Transcendence.Tensor and Schanuel.TensorPrice). The dyadic test
is the coordinate formulation of Arithmetic tensor geometry, §5.1.
-/

@[expose] public noncomputable section
namespace FinitePackets

open Filter
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

abbrev Index (I : P → Type) (n : ℕ) := Fin n → ∀ p, I p

/-- Entry bound and denominator bound, in bits. -/
def Height (h : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 2^h ∧ ∃ d : ℕ, d ≤ h ∧ ∃ t : ℤ, (2:ℝ)^d * x = t

/-- At most subexponentially many copies, linear height, a large integral
power-of-two multiple, and an exponentially small real remainder. -/
def Dyadic (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
      (z : Index I n → ℤ),
      (Fintype.card K : ℝ) ≤ (2:ℝ)^(ε*n) ∧
      (∀ j p r s, Height (H*n) (M j p r s)) ∧
      ∀ a, |(∏ i, (x (a i) : ℝ)) -
        (∑ j, ∑ s : Index J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, (y (s i) : ℝ)) -
        2^(c*n) * (z a : ℝ)| ≤ ((2:ℝ)^(c*n))⁻¹

/-- A finite product of local coordinate sets, described without choosing
names for the classes. Related indices agree at the indicated site. -/
structure Packet (P : Type) where
  len : ℕ
  X : Type
  [finite : Finite X]
  rel : P → X → X → Prop
  equiv (p : P) : Equivalence (rel p)
  separate : ∀ {a b}, (∀ p, rel p a b) → a = b
  glue : ∀ (_ : X) (f : P → X), ∃ x, ∀ p, rel p x (f p)
  val : X → ℚ

attribute [instance] Packet.finite

/-- A site sees its own word. -/
def Same (p : P) {n : ℕ} (s t : Index I n) : Prop :=
  ∀ i, s i p = t i p

/-- An allowed packet is the image of one power of the supply by a product
of rational local kernels, with an arbitrary scalar. -/
def Allowed (y : (∀ p, J p) → ℚ) (D : Packet P) : Prop :=
  ∃ (B : Finset P) (d : ℚ) (f : P → Index J D.len × D.X → ℚ),
    (∀ p a b, Same p a.1 b.1 → D.rel p a.2 b.2 → f p a = f p b) ∧
    ∀ j, D.val j = ∑ s : Index J D.len,
      (∏ i, y (s i)) * (d * ∏ p ∈ B, f p (s,j))

/-- A word of total length n is a tensor product of positive-length
packets, up to local bijections. All presentations of zero agree. -/
def Word (A : Set (Packet P)) (n : ℕ) (w : Index I n → ℚ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (d : T → Packet P),
    (∀ i, 0 < (d i).len) ∧ (∀ i, d i ∈ A) ∧ ∑ i, (d i).len = n ∧
    ((∃ e : Index I n ≃ (∀ i, (d i).X),
       (∀ p a b, Same p a b → ∀ i, (d i).rel p (e a i) (e b i)) ∧
       ∀ a, w a = ∏ i, (d i).val (e a i)) ∨
     (w = 0 ∧ (fun a : ∀ i, (d i).X => ∏ i, (d i).val (a i)) = 0))

/-- Choose one finite dictionary before n, and one small list before
the integral linear form. The two choices can depend on both rates. -/
def FiniteBlock (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  ∀ c ε : ℝ, 0 < ε →
    ∃ A : Set (Packet P), A.Finite ∧ (∀ D ∈ A, Allowed y D) ∧
      ∀ᶠ n : ℕ in atTop, ∃ W : Finset (Index I n → ℚ),
        (W.card : ℝ) ≤ 2^(ε*n) ∧ (∀ w ∈ W, Word A n w) ∧
        ∀ u : Index I n → ℤ, (∀ a, |(u a : ℝ)| ≤ 2^(c*n)) →
          (∀ w ∈ W, ∑ a, (u a : ℚ) * w a = 0) →
          ∑ a, (u a : ℚ) * (∏ i, x (a i)) = 0

/-- The two tests coincide on arbitrary rational arrays. -/
def Claim : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {A B : S → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (B p)]
    (x : (∀ p, A p) → ℚ) (y : (∀ p, B p) → ℚ),
    Dyadic x y ↔ FiniteBlock x y

end FinitePackets
end

@[expose] public section

/-- Two descriptions in rational coordinates, for all finite local index sets. -/
theorem FinitePackets.equivalence : FinitePackets.Claim := by sorry

/-!
# Two tests for comparing integral tensors

Fix finitely many sites and finite nonempty coordinate sets. Use the integers
of ℚ with their usual absolute value. At each tensor power we allow a
subexponential number of copies. We compare two different tests.

* Matrix test. Local dyadic maps have linearly many bits of height.
  Each coordinate of the residual is tiny modulo a large power of two.
* Annihilator test. After arbitrary grouping of sites, take a binary
  image of the target. Choose a short list of binary images of the supply.
  Every bounded integral linear form vanishing on that list must vanish
  on the target image. The list is chosen before the form.

The quantitative finite Fourier theorem below is included as a separate
result. The statements use only Mathlib objects.
-/

open NumberField Filter Real Finset
noncomputable section
namespace TensorComparison
local notation "Z" => (𝓞 ℚ)

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

abbrev Words (I : P → Type) (n : ℕ) := Fin n → ∀ p, I p
def valR : Z →+* ℝ := (Int.castRingHom ℝ).comp Rat.ringOfIntegersEquiv.toRingHom

/-- Size and denominator bounds for one dyadic entry. -/
def height (h : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 2^h ∧ ∃ d : ℕ, d ≤ h ∧ ∃ t : Z, (2:ℝ)^d * x = valR t

/-- The same height rate works for every sufficiently large power. -/
def matrixTest (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
      (z : Words I n → Z),
      (Fintype.card K : ℝ) ≤ (2:ℝ)^(ε*n) ∧
      (∀ j p r s, height (H*n) (M j p r s)) ∧
      ∀ a, |(∏ i, valR (x (a i))) -
        (∑ j, ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, valR (y (s i))) -
        2^(c*n) * valR (z a)| ≤ ((2:ℝ)^(c*n))⁻¹

/-- Each group learns the coordinate at each of its sites, in every copy. -/
def groupView {W : Type} (I : P → Type) (g : P → W) (n : ℕ) (w : W) :
    Setoid (Words I n) :=
  ⨅ (p : P) (_ : g p = w), @piSetoid (Fin n) (fun _ => ∀ p, I p)
    (fun _ => Setoid.ker (fun b : (∀ p, I p) => b p))

/-- A set of pairs is a box when any pair locally indistinguishable from
members of the set at every group is itself admitted. The witness pair
may be different for each group. -/
def box {W A : Type} (τ : W → Setoid A) (g : P → W) (n : ℕ)
    (E : Set (A × Words I n)) : Prop :=
  ∀ s, (∀ w, ∃ t ∈ E, ((τ w).prod (groupView I g n w)) s t) → s ∈ E

open Classical in
/-- For each output, sum the weights of all admitted input words. -/
def images {W A : Type} (x : (∀ p, I p) → Z) (g : P → W) (n : ℕ)
    (τ : W → Setoid A) : Set (A → Z) :=
  (fun (E : Set (A × Words I n)) (a : A) => ∑ s with (a, s) ∈ E, ∏ i, x (s i))
    '' {E | box τ g n E}

def boundedTest (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
    ∀ ⦃W : Type⦄ (g : P → W) ⦃A : Type⦄ [Fintype A] (τ : W → Setoid A),
    ∀ S ∈ images x g n τ,
      ∃ (K : Type) (_ : Fintype K) (R : K → A → Z),
        (Fintype.card K : ℝ) ≤ exp (ε*n) ∧ (∀ j, R j ∈ images y g n τ) ∧
        ∀ u : A → Z, (∑ a, |valR (u a)|) ≤ exp (r*n) →
          (∀ j, u ⬝ᵥ R j = 0) → u ⬝ᵥ S = 0

theorem equivalence [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]
    (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) :
    matrixTest x y ↔ boundedTest x y := by sorry

theorem fourier {A K : Type} [Fintype A] [Fintype K]
    (R : K → A → ℤ) (s : A → ℤ) (e : ℕ)
    (he : 1 ≤ e) (dim : Fintype.card A ≤ 2^e) (terms : Fintype.card K ≤ 2^e)
    (entries : ∀ j i, |R j i| ≤ 2^e)
    (test : ∀ u : A → ℤ, (∑ i, |u i|) ≤ 2^(13*e) →
      (∀ j, u ⬝ᵥ R j = 0) → u ⬝ᵥ s = 0) :
    ∃ (b : K → ℤ) (z : A → ℤ), (∀ j, |b j| < 2^(17*e)) ∧
      ∀ i, |2^(16*e) * (s i - 2^e * z i) - ∑ j, b j * R j i| * 2^e < 2^(16*e) := by sorry

/-- Direct bridge from the finite dictionary to the bounded tests on integral representatives. -/
theorem dictionary_iff_bounded [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]
    (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) :
    FinitePackets.FiniteBlock ((algebraMap Z ℚ) ∘ x) ((algebraMap Z ℚ) ∘ y) ↔
    boundedTest x y := by sorry

end TensorComparison
end
