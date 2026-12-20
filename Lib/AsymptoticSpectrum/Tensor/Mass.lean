/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.AsymptoticSpectrum.Tensor.Scalars
public import Lib.AsymptoticSpectrum.Tensor.Classes

@[expose] public section

/-!
# The mass of a tensor

This file bounds the arithmetic size of a tensor. The logarithm of this size plays the part of the
height in Liouville's inequality for functionals (step 2, Geodesic functional). The scalars `K`
carry a ring seminorm `‖·‖`, which is the house on a ring of algebraic integers and zero on a valued
ring. The *mass* of weights `μ` on a finite set is their ℓ¹-norm for this seminorm (`mass`); it
depends only on the class of a tensor (`TensorClass.mass`). The `n × n` identity matrix of algebraic
integers, given by `n` samples of weight `1`, has mass `n`.

The mass is submultiplicative: bounds `exp h` for it multiply under Kronecker products
(`mass_kron_le_exp`, `TensorClass.mass_sum_le_exp`; the sum `a + b` of two classes is the class of
the Kronecker product). Main result (`norm_dotProduct_le_exp`): on an image of a tensor under
`0`–`1` matrices, a linear form has a value of seminorm at most the product of the two bounds. The
bounds are used in `New.Seed.Tensor.Hull` and `New.Model.Geodesic.ValuedPoints.AdelicLogBounds`;
masses of rows of integral matrices are treated in `Lib.NumberField.House.RowNorm`.
-/

open Finset Real

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {V W Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {μ : Ω → K} {ν : Θ → K} {a b : TensorClass K V} {h h' : ℝ}

/-- The mass of the weights `μ`: the sum of their seminorms. -/
def mass {K : Type} [SeminormedAddGroup K] (μ : Ω → K) : ℝ := ∑ s, ‖μ s‖

theorem mass_nonneg {K : Type} [SeminormedAddGroup K] {μ : Ω → K} : 0 ≤ mass μ :=
  sum_nonneg fun _ _ => norm_nonneg _

/-- The mass is submultiplicative: bounds for its logarithm add under products. -/
theorem mass_kron_le_exp (hμ : mass μ ≤ exp h) (hν : mass ν ≤ exp h') :
    mass (μ ⊠ ν) ≤ exp (h + h') :=
  calc mass (μ ⊠ ν) ≤ mass μ * mass ν := by
        rw [mass, mass, mass, sum_mul_sum, ← Fintype.sum_prod_type']
        exact sum_le_sum fun _ _ => norm_mul_le ..
    _ ≤ exp h * exp h' := mul_le_mul hμ hν mass_nonneg (exp_nonneg h)
    _ = _ := (exp_add ..).symm

variable (Ω) in
/-- Weights that are all `1` have a mass of at most their number. -/
theorem mass_one_le : mass (1 : Ω → K) ≤ exp (log (Fintype.card Ω)) := by
  grw [mass, ← le_exp_log, Pi.one_def, ValuedSeminormedRing.norm_one_le]
  simp

namespace TensorClass

variable (a) in
/-- The mass of a class: the mass of the weights of any of its tensors. -/
protected def mass : ℝ :=
  a.liftOn (Tensor.mass ·.weight) fun _ T ⟨e, eq, _⟩ => by
    simp only [Tensor.mass, eq, e.sum_comp (‖T.weight ·‖)]

/-- Merging points preserves the mass. -/
@[simp] theorem mass_push (f : V → W) : (push f a).mass = a.mass :=
  a.inductionOn fun _ => rfl

/-- The scalar `1`, whose class is `0`, has mass at most one. -/
theorem mass_zero_le : (0 : TensorClass K V).mass ≤ exp 0 := by
  simpa using! mass_one_le (K := K) Unit

/-- A wire has two weights `1`, so its mass is at most `2`. -/
theorem mass_wire_le (p q : V) : (wire K p q).mass ≤ exp (log 2) := by
  simpa [wire, ghz] using! mass_one_le (K := K) Bool

/-- Bounds for the logarithm of the mass add under the Kronecker product of two classes. -/
theorem mass_add_le_exp : a.mass ≤ exp h → b.mass ≤ exp h' → (a + b).mass ≤ exp (h + h') :=
  Quot.induction_on₂ a b fun _ _ => mass_kron_le_exp

/-- Bounds for the logarithm of the mass add under finite Kronecker products. -/
theorem mass_sum_le_exp {a : Ω → TensorClass K V} {h : Ω → ℝ} (le : ∀ i, (a i).mass ≤ exp (h i)) :
    (∑ i, a i).mass ≤ exp (∑ i, h i) :=
  sum_hom_rel (r := fun a : TensorClass K V => (a.mass ≤ exp ·)) mass_zero_le
    fun i _ _ => mass_add_le_exp (le i)

end TensorClass

/-- **The value of a linear form on an image.** Let `μ` be the coefficients of a linear form, of
mass at most `exp h`, and let the class `a` have mass at most `exp h'`. Then the value of the form
on an image `R` of `a` has seminorm at most `exp (h + h')`. Here `R` has the same index set as `μ`,
and `κ` gives the partitions of this set. -/
theorem norm_dotProduct_le_exp (hμ : mass μ ≤ exp h) (ha : a.mass ≤ exp h') {κ R}
    (hR : R ∈ a.images κ) : ‖μ ⬝ᵥ R‖ ≤ exp (h + h') := by
  -- The value is the weight of a set `E` of pairs.
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨E, -, rfl⟩ := hR
  calc _ = ‖∑ z with z ∈ E, (μ ⊠ T.weight) z‖ := by
        simp [dotProduct, sum_filter, Fintype.sum_prod_type, mul_sum]
    _ ≤ mass (μ ⊠ T.weight) := by grw [norm_sum_le, filter_subset, mass]
    _ ≤ _ := mass_kron_le_exp hμ ha

end Tensor
