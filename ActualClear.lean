/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualPoint
public import OAI.NumberTheory.Transcendence.TensorRate.Modular

@[expose] public section

open NumberField
open scoped Pointwise
namespace Tensor.Actual
open Scaling
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Tensor (Layout)
noncomputable section
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type}

theorem below_res {x y x' y' : Obj ℚ P} (h : BelowMod x y)
    (hx : x.Res x') (hy : y'.Res y) : BelowMod x' y' := by
  intro T _ _ g m u hu s z hsz
  rw [Set.image_singleton,Set.singleton_pow,Set.mem_singleton_iff] at hu
  subst u
  have hs := h T g m (Obj.map g x ^ m) (by rw [Set.image_singleton,Set.singleton_pow]; rfl)
    s z (((Obj.Res.refl s).mul ((hx.map g).pow m)).trans hsz)
  rw [Set.image_singleton,Set.singleton_pow,Set.singleton_mul_singleton] at hs ⊢
  intro c ε he
  obtain ⟨A,fin,hA,w⟩ := hs c ε he
  refine ⟨A,fin,?_,w⟩
  intro a ha
  obtain ⟨t,ht,ht'⟩ := hA ha
  rw [Set.singleton_pow,Set.mem_singleton_iff] at ht
  rw [ht] at ht'
  exact ⟨_, by rw [Set.singleton_pow]; exact Set.mem_singleton _,
    (((Obj.Res.refl s).mul ((hy.map g).pow m)).pow a.1).trans ht'⟩

variable [Fintype P]

theorem obj_smul {I : P → Type} [∀ p, Fintype (I p)] (x : (∀ p,I p) → ℚ) (d : ℚ) :
    (obj x).Res (obj (d • x)) := by
  change (cart I).Res x (cart I) (d • x)
  have eq : d • x = fun a => x a * d := funext fun a => mul_comm d (x a)
  rw [eq]
  exact Layout.res_mul x ((cart I).pure_const d)

theorem obj_unscale {I : P → Type} [∀ p, Fintype (I p)]
    (x : (∀ p,I p) → ℚ) {d : ℚ} (hd : d ≠ 0) :
    (obj (d • x)).Res (obj x) := by
  simpa [inv_smul_smul₀ hd] using obj_smul (d • x) d⁻¹

theorem obj_clear (x : Obj ℚ P) :
    ∃ (I : P → Type) (_ : ∀ p,Fintype (I p)) (_ : ∀ p,Nonempty (I p))
      (X : (∀ p,I p) → Z),
        x.Res (obj (ι ∘ X)) ∧ (obj (ι ∘ X)).Res x := by
  classical
  obtain ⟨I,fi,ne,u,rfl⟩ := obj_surjective x
  obtain ⟨d,X,hd,hX⟩ := clear_weights u
  have h : ι ∘ X = (ι d) • u := funext hX
  refine ⟨I,fi,ne,X,?_⟩
  rw [h]
  exact ⟨obj_smul u _,obj_unscale u (mt IsFractionRing.to_map_eq_zero_iff.mp hd)⟩

variable [DecidableEq P] [Nonempty P]

theorem modular_of_spectral {f : Obj ℚ P → ℝ}
    (h : Paper.SpectralPoint (family f))
    (hm : ∀ (I J : P → Type) [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]
      [∀ p,Fintype (J p)] [∀ p,Nonempty (J p)]
      (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z),
      BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) → Paper.Compare X Y) :
    ∀ x y : Obj ℚ P, BelowMod x y → f x ≤ f y := by
  obtain ⟨g,⟨hg,e⟩,_⟩ := point_of_spectral h
  have hf : IsPoint f := family_injective e ▸ hg
  intro x y hxy
  obtain ⟨I,fi,ni,X,hx,hx'⟩ := obj_clear x
  obtain ⟨J,fj,nj,Y,hy,hy'⟩ := obj_clear y
  have hcmp := hm I J X Y (below_res hxy hx hy')
  exact (hf.res hx').trans (((Paper.dyadic_iff _).mp h).modular I J X Y hcmp |>.trans (hf.res hy))

end
end Tensor.Actual
