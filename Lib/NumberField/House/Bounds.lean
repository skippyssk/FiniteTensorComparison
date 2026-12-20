/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.LinearAlgebra.Determinant.Bounds

@[expose] public section

/-!
# The house of an algebraic number

This file collects the elementary inequalities for the house of an element `x` of a number field
`K`, the largest absolute value of a conjugate of `x`. The house is also the largest value of `x` at
an infinite place (`house_le_iff_forall_infinitePlace`), and it does not grow under embeddings of
number fields (`house_map_le`). It makes `𝓞 K` a normed ring (`House.normedCommRing`, a scoped
instance). The trace is a sum of conjugates, so `|Tr x| ≤ [K : ℚ] · house x`
(`abs_trace_le_finrank_mul_house`), which bounds discriminants. These facts are used to compare the
house with the height, and to bound the coefficients of polynomials and of lattice vectors over
`𝓞 K`.
-/

open Module

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}

/-! ### The house as a norm -/

theorem house_le_iff_forall_embedding {x : K} : house x ≤ B ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B :=
  canonicalEmbedding.norm_le_iff x B

/-- The house of `x` is at most `B` if and only if `|x| ≤ B` at every infinite place. -/
theorem house_le_iff_forall_infinitePlace {x : K} :
    house x ≤ B ↔ ∀ w : InfinitePlace K, w x ≤ B := by
  rw [house_le_iff_forall_embedding, InfinitePlace.le_iff_le]

/-- An embedding of number fields does not increase the house, as an embedding of `L` restricts to
`K`. -/
theorem house_map_le {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ) (x : K) :
    house (φ x) ≤ house x :=
  house_le_iff_forall_embedding.2 fun τ ↦ norm_embedding_le_house x (τ.comp φ)

theorem house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  simpa only [house, map_sub] using norm_sub_le _ _

namespace House

/-- The ring of integers with the house, the largest absolute value of a conjugate, as norm. -/
noncomputable scoped instance normedCommRing : NormedCommRing (𝓞 K) :=
  .induced _ _ ((canonicalEmbedding K).comp (algebraMap _ K))
    ((canonicalEmbedding_injective K).comp RingOfIntegers.coe_injective)

@[simp] theorem norm_eq_house (a : 𝓞 K) : ‖a‖ = house (a : K) := rfl

scoped instance : NormOneClass (𝓞 K) := ⟨by simp [house]⟩

end House

/-! ### The trace -/

/-- The trace is the sum of the conjugates. -/
theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm

/-- The absolute value of the trace of `θ` to `ℚ` is at most `[K : ℚ]` times the house of `θ`. -/
theorem abs_trace_le_finrank_mul_house (θ : K) :
    |(Algebra.trace ℚ K θ : ℝ)| ≤ finrank ℚ K * house θ :=
  calc |(Algebra.trace ℚ K θ : ℝ)| = ‖∑ τ : K →+* ℂ, τ θ‖ := by simp [← ratCast_trace_eq_sum]
    _ ≤ ∑ _τ : K →+* ℂ, house θ := norm_sum_le_of_le _ fun τ _ ↦ norm_embedding_le_house θ τ
    _ = finrank ℚ K * house θ := by simp [Embeddings.card]

/-- Let `u` be a family of `d = [K : ℚ]` integers of house at most `B`, and let `I` be the
determinant of their coordinates in an integral basis `ω`. Then `I ^ 2 |D_K| ≤ (d B) ^ (2 d)`. -/
theorem det_sq_mul_abs_discr_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : Basis ι ℤ (𝓞 K))
    {u : ι → 𝓞 K} (le : ∀ i, house (u i : K) ≤ B) :
    ω.det u ^ 2 * |(discr K : ℝ)| ≤ (finrank ℚ K * B) ^ (2 * finrank ℚ K) := by
  -- The left side is, up to sign, the discriminant of `u`, the determinant of the traces of the
  -- `u i * u j`.
  set d := finrank ℚ K
  have discr_eq : Algebra.discr ℤ u = ω.det u ^ 2 * discr K := by
    rw [ω.det_apply, ← discr_eq_discr K ω, ← Algebra.discr_of_matrix_vecMul, ω.toMatrix_map_vecMul]
  have trace_le (i j) : |(Algebra.trace ℤ _ (u i * u j) : ℝ)| ≤ d * B ^ 2 := by
    grw [← Rat.cast_intCast, Algebra.coe_trace_int, abs_trace_le_finrank_mul_house,
      RingOfIntegers.coe_eq_algebraMap, map_mul, house_mul_le, sq,
      mul_le_mul_of_nonneg (le i) (le j) (house_nonneg _) ((house_nonneg _).trans (le j))]
  calc _ = |(Algebra.discr ℤ u : ℝ)| := by simp [discr_eq]
    _ ≤ d.factorial * (d * B ^ 2) ^ d := by
        simpa [Algebra.discr_def, Int.cast_det, ← finrank_eq_card_basis ω, RingOfIntegers.rank]
          using! Matrix.det_le (abv := .abs) trace_le
    _ ≤ _ := by
        grw [d.factorial_le_pow]
        exact le_of_eq (by push_cast; ring)

end NumberField
