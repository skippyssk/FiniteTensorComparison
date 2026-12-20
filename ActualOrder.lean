/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualRational
public import ActualFourier
public import ActualBack

@[expose] public section

/-!
The two native order predicates and the concrete Fourier criterion.
All statements below use the original definitions, without assuming
a spectral separation theorem or an instance of ModularLaws.
-/

open NumberField
namespace Tensor.Actual
open Arrays Bridge
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.RankCircuits.Modular
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

/-- The finite-alphabet step. Even the full order with contexts follows. -/
theorem finite_block {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ} (h : Paper.CompareQ x y) :
    BelowMod (obj x) (obj y) :=
  order_of_pre (pre_of_compareQ h)

theorem integral_order (I J : P → Type) [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]
    [∀ p,Fintype (J p)] [∀ p,Nonempty (J p)]
    (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z) :
    BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) ↔ Paper.Compare X Y :=
  ⟨fun h => Paper.of_arrays (arrays_of_span X Y (span_of_order h)),
   fun h => order_of_pre (Separation.Pre.item_iff.mpr (comparison_of_compare h))⟩

/-- OpenAI's actual context order coincides with its rank-circuit comparison
on all rational objects, including the zero object. -/
theorem object_order (x y : Obj ℚ P) : BelowMod x y ↔ Separation.Pre x y :=
  below_iff_pre integral_order x y

variable {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]

theorem rational_order (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) :
    BelowMod (obj x) (obj y) ↔ Paper.CompareQ x y :=
  (object_order _ _).trans (Separation.Pre.item_iff.trans compareQ_iff_comparison.symm)

variable [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem cleared_order (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) :
    BelowMod (obj x) (obj y) ↔ RationalCompare (tensor x) (tensor y) :=
  below_iff_rational integral_order x y

/-- Short integral annihilators suffice even for the full order. -/
theorem tests_order (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z) :
    BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) ↔ Forward.EventuallyDetect (tensor X) (tensor Y) :=
  (integral_order _ _ X Y).trans (Paper.compare_iff_tests X Y)

theorem integral_span (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z) :
    AsymptoticSpan (obj (ι ∘ X)) {obj (ι ∘ Y)} ↔ BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) :=
  ⟨fun h => (integral_order I J X Y).mpr (Paper.of_arrays (arrays_of_span X Y h)),
    fun h => span_of_order h⟩

end
end Tensor.Actual
