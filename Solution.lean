module

public import Mathlib
public import ActualPackets

@[expose] public section

/-- Two descriptions in rational coordinates, for all finite local index sets. -/
theorem FinitePackets.equivalence : FinitePackets.Claim := Tensor.Actual.verified_packets

open NumberField Filter Real Finset
noncomputable section
namespace TensorComparison
local notation "Z" => (𝓞 ℚ)

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

theorem equivalence [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]
    (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) :
    matrixTest x y ↔ boundedTest x y := by
  refine (Tensor.Paper.compare_iff_tests x y).trans ?_
  unfold Tensor.Forward.EventuallyDetect Tensor.Forward.Detects Tensor.Arrays.tensor
  simp only [← Tensor.classOf_pow, Tensor.TensorClass.push_classOf_eq,
    Tensor.TensorClass.images_classOf, Tensor.mass, Tensor.Paper.rho_norm]
  exact Iff.rfl

theorem fourier {A K : Type} [Fintype A] [Fintype K]
    (R : K → A → ℤ) (s : A → ℤ) (e : ℕ)
    (he : 1 ≤ e) (dim : Fintype.card A ≤ 2^e) (terms : Fintype.card K ≤ 2^e)
    (entries : ∀ j i, |R j i| ≤ 2^e)
    (test : ∀ u : A → ℤ, (∑ i, |u i|) ≤ 2^(13*e) →
      (∀ j, u ⬝ᵥ R j = 0) → u ⬝ᵥ s = 0) :
    ∃ (b : K → ℤ) (z : A → ℤ), (∀ j, |b j| < 2^(17*e)) ∧
      ∀ i, |2^(16*e) * (s i - 2^e * z i) - ∑ j, b j * R j i| * 2^e < 2^(16*e) := Tensor.Fourier.dyadic R s e he dim terms entries test

/-- Direct bridge from the finite dictionary to the bounded tests on integral representatives. -/
theorem dictionary_iff_bounded [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]
    (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) :
    FinitePackets.FiniteBlock ((algebraMap Z ℚ) ∘ x) ((algebraMap Z ℚ) ∘ y) ↔
    boundedTest x y := by
  refine (Tensor.Actual.packet_iff_span _ _).trans ?_
  refine (Tensor.Actual.object_span _ _).trans ?_
  exact (Tensor.Actual.integral_order I J x y).trans (equivalence x y)

end TensorComparison
end
