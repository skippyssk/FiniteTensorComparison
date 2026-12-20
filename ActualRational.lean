/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualClear
public import ActualPre
public import ActualBuy

@[expose] public section

open NumberField
namespace Tensor.Actual
open Arrays Bridge Scaling
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.RankCircuits.Modular
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

omit [Nonempty P] in
private theorem cleared_array {I : P → Type} [∀ p,Fintype (I p)]
    (x : (∀ p,I p) → ℚ) :
    ∃ X : (∀ p,I p) → Z, Clears (tensor x) (tensor X) ∧
      (obj x).Res (obj (ι ∘ X)) ∧ (obj (ι ∘ X)).Res (obj x) := by
  obtain ⟨d,X,hd,hX⟩ := clear_weights x
  have he : ι ∘ X = ι d • x := funext hX
  refine ⟨X,⟨d,hd,?_⟩,?_⟩
  · unfold tensor
    rw [TensorClass.map_classOf,he,classOf_smul]
  · rw [he]
    exact ⟨obj_smul x _,obj_unscale x (mt IsFractionRing.to_map_eq_zero_iff.mp hd)⟩

variable (hm : ∀ (I J : P → Type) [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]
      [∀ p,Fintype (J p)] [∀ p,Nonempty (J p)]
      (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z),
      BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) ↔ Paper.Compare X Y)

include hm in
/-- The comparison on all rational arrays, independent of the chosen
integral models on either side. -/
theorem below_iff_rational {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]
    [∀ p,Fintype (J p)] [∀ p,Nonempty (J p)]
    (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) :
    BelowMod (obj x) (obj y) ↔ RationalCompare (tensor x) (tensor y) := by
  obtain ⟨X,cx,hx,hx'⟩ := cleared_array x
  obtain ⟨Y,cy,hy,hy'⟩ := cleared_array y
  have eq : BelowMod (obj x) (obj y) ↔
      BelowMod (obj (ι ∘ X)) (obj (ι ∘ Y)) :=
    ⟨fun h => below_res h hx hy',fun h => below_res h hx' hy⟩
  rw [eq,hm,show Paper.Compare X Y ↔ ArrayCompare X Y from
    ⟨Paper.to_arrays,Paper.of_arrays⟩, array_iff_matrix]
  constructor
  · exact fun h => ⟨tensor X,tensor Y,cx,cy,h⟩
  · rintro ⟨A,B,hA,hB,h⟩
    exact (matrix_iff_clearing hA cx hB cy).mp h

include hm in
/-- The two released comparisons agree on arbitrary quotient objects once
the integral-array comparison has been identified. -/
theorem below_iff_pre (x y : Obj ℚ P) : BelowMod x y ↔ Separation.Pre x y := by
  refine ⟨fun h => ?_,order_of_pre⟩
  obtain ⟨I,fi,ni,X,hx,hx'⟩ := obj_clear x
  obtain ⟨J,fj,nj,Y,hy,hy'⟩ := obj_clear y
  have he := (hm I J X Y).mp (below_res h hx hy')
  have hp : Separation.Pre (obj (ι ∘ X)) (obj (ι ∘ Y)) :=
    Separation.Pre.item_iff.mpr (comparison_of_compare he)
  exact (Separation.Pre.res hx').trans (hp.trans (Separation.Pre.res hy))

end
end Tensor.Actual
