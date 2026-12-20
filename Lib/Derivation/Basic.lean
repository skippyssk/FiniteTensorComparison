/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Mathlib

@[expose] public section

/-!
# Rules of calculus for a derivation

This file supplements Mathlib's rules for computing with a derivation `D` of a commutative
`R`-algebra `A` with values in an `A`-module `M`. All of them follow from Leibniz's rule, mostly by
induction. It also defines the Jacobian matrix along a family of derivations (`jacobian`).

The main formulas are Jacobi's formula for the derivative of a determinant (`apply_det`), the chain
rule `D (P x) = ∑ (∂ᵢ P) x • D (x i)` for a polynomial `P` (`map_aeval_eq_sum_pderiv`, a case of
`MvPolynomial.eq_sum_pderiv_smul`), and the rules for logarithmic derivatives.
A derivation of `A` maps `I ^ (n + 1)` into `I ^ n`
(`apply_mem_pow`), and it preserves a subalgebra if it maps generators into it
(`apply_mem_of_mem_adjoin`).
It restricts to such a subalgebra, and it acts on polynomials (`onCoeffs`) and power series through
their coefficients. The rules are used throughout the library, for instance for Taylor series,
Wronskians and differential ideals.
-/

open MvPolynomial

namespace Derivation

section Semiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The Jacobian matrix `(D_j fᵢ)` of the elements `fᵢ` along the derivations `D_j`. For polynomials
and `D = pderiv` it is `(∂fᵢ / ∂X_j)`. -/
def jacobian {ι κ : Type*} (D : κ → Derivation R A A) (f : ι → A) : Matrix ι κ A :=
  .of fun i j ↦ D j (f i)

@[simp] theorem jacobian_apply {ι κ : Type*} (D : κ → Derivation R A A) (f : ι → A) (i j) :
    jacobian D f i j = D j (f i) := rfl

/-- Leibniz's rule for a derivation applied to the entries of a product of matrices. -/
theorem matrix_map_mul {l m o : Type*} [Fintype m] (δ : Derivation R A A) (M : Matrix l m A)
    (N : Matrix m o A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]

/-- Leibniz's rule for the product of a matrix and a vector. -/
theorem comp_mulVec {l m : Type*} [Fintype m] (δ : Derivation R A A)
    (M : Matrix l m A) (x : m → A) :
    δ ∘ M.mulVec x = (M.map δ).mulVec x + M.mulVec (δ ∘ x) :=
  congr(($(δ.matrix_map_mul M (.replicateCol Unit x))).col ())

/-- If a derivation maps `s` and the scalars `S` into an additive submonoid `N` that is stable under
multiplication by `S[s]`, then it maps all of `S[s]` into `N`. For `S = R` the scalars go to
zero. -/
theorem apply_mem_of_smul_mem [AddCommMonoid M] [Module A M] [Module R M] {σ S : Type*}
    [SetLike σ M] [AddSubmonoidClass σ M] [CommSemiring S] [Algebra S A] (D : Derivation R A M)
    {s : Set A} {a : A} {N : σ} (ha : a ∈ Algebra.adjoin S s)
    (stable : ∀ x ∈ Algebra.adjoin S s, ∀ m ∈ N, x • m ∈ N) (generators : ∀ x ∈ s, D x ∈ N)
    (scalars : ∀ c, D (algebraMap S A c) ∈ N := by simp) : D a ∈ N := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact generators x hx
  | algebraMap c => exact scalars c
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul x y x_mem y_mem hx hy =>
    rw [D.leibniz]
    exact add_mem (stable x x_mem _ hy) (stable y y_mem _ hx)

end Semiring

variable {R A B M ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M]

/-! ### Products -/

/-- Leibniz's rule for a finite product. -/
theorem leibniz_finsetProd [DecidableEq ι] (D : Derivation R A M) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have others (i) (hi : i ∈ s) :
        ∏ j ∈ (insert a s).erase i, f j = f a * ∏ j ∈ s.erase i, f j := by
      rw [Finset.erase_insert_of_ne (by grind), Finset.prod_insert (by simp [ha])]
    simp +contextual [ha, ih, others, Finset.smul_sum, mul_smul, add_comm]

/-- **Jacobi's formula** `D (det N) = tr (adj N · D N)` for the derivative of a determinant. -/
theorem apply_det [Fintype ι] [DecidableEq ι] (D : Derivation R A A) (N : Matrix ι ι A) :
    D N.det = (N.adjugate * N.map D).trace := by
  -- Differentiate one column at a time, and use Cramer's rule.
  have term (σ : Equiv.Perm ι) (j b) :
      ∏ l, N.updateCol j b (σ l) l = (∏ l ∈ Finset.univ.erase j, N (σ l) l) * b (σ j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self,
      Finset.prod_congr rfl fun l hl ↦ Matrix.updateCol_ne (Finset.ne_of_mem_erase hl)]
  calc D N.det = ∑ j, (N.updateCol j fun i ↦ D (N i j)).det := by
        simp only [Matrix.det_apply, term, Finset.sum_comm (γ := ι)]
        simp [Units.smul_def, D.leibniz_finsetProd, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun j _ ↦ congrFun (N.cramer_eq_adjugate_mulVec _) j

/-! ### Logarithmic derivatives in a field -/

section Logarithmic

variable {K : Type*} [Field K] [Algebra R K] (D : Derivation R K K) {a b : K}

/-- The derivative of `a` is `a` times its logarithmic derivative, also for `a = 0`. -/
theorem mul_apply_div (a : K) : a * (D a / a) = D a :=
  mul_div_cancel_of_imp' (by simp +contextual)

theorem logDeriv_div (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  simp [D.leibniz_div, field]

theorem logDeriv_zpow (a : K) (n : ℤ) : D (a ^ n) / a ^ n = n * (D a / a) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp [D.leibniz_zpow]
  · simp [D.leibniz_zpow, zpow_sub_one₀ ne, field]

/-- In characteristic zero a derivation kills a positive power of `a` if and only if it kills
`a`. -/
theorem apply_pow_eq_zero_iff [CharZero K] {n : ℕ} (hn : n ≠ 0) : D (a ^ n) = 0 ↔ D a = 0 := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [*]

theorem logDeriv_inv (a : K) : D a⁻¹ / a⁻¹ = -(D a / a) := by
  simpa using D.logDeriv_zpow a (-1)

end Logarithmic

/-! ### Dual numbers -/

section Graph

variable (T : Type*) [CommRing T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [Module T M]
  [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [IsScalarTower R T M] [IsScalarTower A T M]

/-- The algebra homomorphism `a ↦ a + ε D a`, where `ε ^ 2 = 0`, into the trivial square-zero
extension `T ⊕ ε M`. Here `T` is an `A`-algebra that acts on `M`. -/
def toTrivSqZeroExt (D : Derivation R A M) : A →ₐ[R] TrivSqZeroExt T M :=
  .ofLinearMap ((IsScalarTower.toAlgHom R A T).toLinearMap.prod D)
    (TrivSqZeroExt.ext (map_one (algebraMap A T)) D.map_one_eq_zero) fun a b ↦
      TrivSqZeroExt.ext (map_mul (algebraMap A T) ..) <| (D.leibniz a b).trans <| by
        rw [← algebraMap_smul T a, ← algebraMap_smul T b, ← op_smul_eq_smul (algebraMap A T b)]
        rfl

@[simp] theorem toTrivSqZeroExt_apply (D : Derivation R A M) (a : A) :
    D.toTrivSqZeroExt T a = .inl (algebraMap A T a) + .inr (D a) :=
  (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm

end Graph

/-! ### Polynomial expressions -/

/-- **Chain rule** for a derivation `δ` along a ring homomorphism `ψ`, that is, an additive map with
`δ (f g) = ψ f • δ g + ψ g • δ f`. If `δ` vanishes on constants and `δ Xᵢ = aᵢ`, then
`δ f = ∑ ψ (∂ᵢ f) • aᵢ`. -/
theorem _root_.MvPolynomial.eq_sum_pderiv_smul [Fintype ι] [CommRing B]
    (ψ : MvPolynomial ι B →+* A) {δ : MvPolynomial ι B → M} {a : ι → M}
    (const : ∀ c, δ (C c) = 0) (var : ∀ i, δ (X i) = a i) (add : ∀ f g, δ (f + g) = δ f + δ g)
    (mul : ∀ f g, δ (f * g) = ψ f • δ g + ψ g • δ f) (f) : δ f = ∑ i, ψ (pderiv i f) • a i := by
  classical
  induction f using MvPolynomial.induction_on <;>
    simp [*, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul,
      Pi.single_apply, apply_ite]

/-- **Chain rule** for a polynomial `P`: `D (P x) = ∑ (∂ᵢ P) x • D (x i)`. -/
theorem map_aeval_eq_sum_pderiv [Fintype ι] (D : Derivation R A M) (x : ι → A)
    (P : MvPolynomial ι R) : D (aeval x P) = ∑ i, aeval x (pderiv i P) • D (x i) := by
  apply eq_sum_pderiv_smul (aeval x).toRingHom (δ := (D <| aeval x ·)) <;> simp

/-! ### Simple roots -/

open Polynomial in
/-- In a domain of characteristic zero, a root of a nonzero polynomial `p` over a subring is a
simple root of one of the iterated derivatives of `p`. -/
theorem _root_.Polynomial.exists_aeval_derivative_ne_zero [IsDomain A] [CharZero A]
    [FaithfulSMul R A] {x : A} {p : R[X]} (ne : p ≠ 0) (root : p.aeval x = 0) :
    ∃ q ∈ Set.range (derivative^[·] p), q.aeval x = 0 ∧ q.derivative.aeval x ≠ 0 := by
  -- Otherwise all derivatives of `p` vanish at `x`, more than its multiplicity allows.
  by_contra! multiple
  have vanish (m) : (derivative^[m] p).aeval x = 0 := by
    induction m with
    | zero => exact root
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact multiple _ ⟨m, rfl⟩ ih
  rw [← Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R A)] at ne
  refine (lt_rootMultiplicity_of_isRoot_iterate_derivative (t := x) ne fun m _ ↦ ?_).false
  simpa [iterate_derivative_map] using vanish m

/-! ### Ideals and subalgebras -/

/-- Let `D` be a derivation from `A` to an `A`-algebra `B`. An ideal of `B` that contains the images
of the elements of `s` and their derivatives contains the derivative of every element of the ideal
generated by `s`. -/
theorem apply_mem_of_mem_span [CommRing B] [Algebra A B] [Module R B] (D : Derivation R A B)
    {s : Set A} {J : Ideal B} (subset : s ⊆ J.comap (algebraMap A B)) (apply_mem : ∀ x ∈ s, D x ∈ J)
    {x : A} (hx : x ∈ Ideal.span s) : D x ∈ J := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact apply_mem x hx
  | zero => simp
  | add x y _ _ hx hy => simpa using J.add_mem hx hy
  | smul a x mem hx =>
    rw [smul_eq_mul, D.leibniz, Algebra.smul_def, Algebra.smul_def]
    exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_right _ (Ideal.span_le.2 subset mem))

/-- A derivation of `A` that maps the submodule `I` into `J` maps `I ^ (n + 1)` into `I ^ n * J`. -/
theorem apply_mem_pow_mul {S : Type*} [CommSemiring S] [Algebra S A] (D : Derivation R A A)
    {I J : Submodule S A} (hD : ∀ a ∈ I, D a ∈ J) (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    D a ∈ I ^ n * J := by
  induction n generalizing a with
  | zero => simpa using hD a (by simpa using ha)
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun x y hx hy ↦ ?_
    · rw [D.leibniz]
      refine add_mem (Submodule.mul_mem_mul hx (hD y hy)) ?_
      rw [pow_succ', mul_assoc]
      exact Submodule.mul_mem_mul hy (ih hx)
    · simpa using add_mem hx hy

/-- A derivation of `A` maps `I ^ (n + 1)` into `I ^ n`. -/
theorem apply_mem_pow (D : Derivation R A A) (I : Ideal A) (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    D a ∈ I ^ n := by
  simpa using D.apply_mem_pow_mul (J := ⊤) (by simp) n ha

/-- A derivation that maps a subset `G` of `B` into `B` maps the algebra generated by `G`
into `B`. -/
theorem apply_mem_of_mem_adjoin (D : Derivation R A A) {B : Subalgebra R A} {G : Set A}
    (hGB : G ⊆ B) (hD : ∀ g ∈ G, D g ∈ B) {a : A} (ha : a ∈ Algebra.adjoin R G) : D a ∈ B :=
  D.apply_mem_of_smul_mem ha (fun _ hx _ hm ↦ mul_mem (Algebra.adjoin_le hGB hx) hm) hD

/-- Let `u δ` preserve a subalgebra `S` that contains `u`. Then `δ` raises the order of a pole along
`u` by at most two: if `u ^ r * x ∈ S`, then `u ^ (r + 2) * δ x ∈ S`. -/
theorem pow_mul_apply_mem (δ : Derivation R A A) {S : Subalgebra R A} {u x : A} {r : ℕ}
    (hu : u ∈ S) (keeps : ∀ x ∈ S, u * δ x ∈ S) (pole : u ^ r * x ∈ S) :
    u ^ (r + 2) * δ x ∈ S := by
  have leibniz : u ^ (r + 2) * δ x = u * (u * δ (u ^ r * x)) - r • (u ^ r * x * (u * δ u)) := by
    cases r <;> simp [Derivation.leibniz_pow] <;> ring
  rw [leibniz]
  exact sub_mem (mul_mem hu (keeps _ pole)) (nsmul_mem (mul_mem pole (keeps u hu)) _)

/-- The restriction of a derivation to a subalgebra `B` that it preserves. Here `B` may be any kind
of subsemiring (a subring, a subfield) with a compatible `R`-algebra structure. -/
def restrictSubalgebra {σ : Type*} [SetLike σ A] [SubsemiringClass σ A] (D : Derivation R A A)
    (B : σ) [Algebra R B] [IsScalarTower R B A] (hB : ∀ a ∈ B, D a ∈ B) : Derivation R B B where
  toFun a := ⟨D a, hB a a.2⟩
  map_add' a b := Subtype.ext (D.map_add a b)
  map_smul' c a := by
    have coe_smul (b : B) : ((c • b : B) : A) = c • (b : A) :=
      (IsScalarTower.toAlgHom R B A).toLinearMap.map_smul c b
    ext
    simp [coe_smul]
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (D.leibniz a b)

/-! ### Changing the algebra -/

variable (S : Type*) [CommRing S] [Algebra S A] [Module S M] [IsScalarTower S A M]
  (D : Derivation R A M) (kills : ∀ c : S, D (algebraMap S A c) = 0)

/-- A derivation that vanishes on the image of `S`, regarded as a derivation over `S`. -/
def extendScalars : Derivation S A M :=
  { D with map_smul' c a := by simp [Algebra.smul_def, kills] }

@[simp] theorem coe_extendScalars : ⇑(D.extendScalars S kills) = D := rfl

end Derivation

/-! ### Differentiating coefficients -/

namespace Derivation

open AddMonoidAlgebra

variable {M R A : Type*} [AddCommMonoid M] [CommRing R] [CommRing A] [Algebra R A]
  (D : Derivation R A A)

/-- The derivation of a monoid algebra `A[M]` that applies `D` to each coefficient. On a polynomial
ring over `A`, in one variable or in many, it extends `D` and vanishes on the variables. -/
noncomputable def onCoeffs : Derivation R A[M] A[M] :=
  .mk'
    { toFun := map D.toLinearMap.toAddMonoidHom
      map_add' F G := by ext; simp
      map_smul' c F := by ext; simp }
    fun F G ↦ by
      -- Both sides of Leibniz's rule are additive in `F` and in `G`, so monomials suffice.
      induction F using induction_linear <;> induction G using induction_linear <;>
        simp_all [mul_add, add_mul, AddMonoidAlgebra.map_add, add_add_add_comm, add_comm]

@[simp] theorem coeff_onCoeffs (F : A[M]) (m : M) : (D.onCoeffs F).coeff m = D (F.coeff m) := rfl

theorem onCoeffs_single (m : M) (a : A) : D.onCoeffs (single m a) = single m (D a) := map_single ..

@[simp] theorem onCoeffs_polynomial_C (a : A) : D.onCoeffs (Polynomial.C a) = Polynomial.C (D a) :=
  D.onCoeffs_single ..

@[simp] theorem onCoeffs_polynomial_X : D.onCoeffs Polynomial.X = 0 :=
  (D.onCoeffs_single ..).trans (by simp)

end Derivation

/-- Applying a derivation of `A` to each coefficient is a derivation of the ring of power series
over `A`. -/
theorem PowerSeries.exists_derivation_coeff_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) :
    ∃ δ' : Derivation R (PowerSeries A) (PowerSeries A), ∀ f n, (δ' f).coeff n = δ (f.coeff n) := by
  let l : PowerSeries A →ₗ[R] PowerSeries A := δ.toLinearMap.compLeft _
  have coeff_eq (f n) : (l f).coeff n = δ (f.coeff n) := rfl
  refine ⟨.mk' l fun f g ↦ ?_, coeff_eq⟩
  rw [smul_eq_mul, smul_eq_mul, mul_comm g]
  ext n
  simp [coeff_eq, PowerSeries.coeff_mul, Finset.sum_add_distrib, mul_comm (δ _)]
