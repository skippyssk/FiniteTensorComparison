/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualOrder

@[expose] public section

/-!
One singleton span implies the full order with its universal contexts
for rational tensors. The argument reuses the same packet alphabet
while clearing the demand and the supply independently.
-/

open NumberField Filter
open scoped Pointwise
namespace Tensor.Actual
open Scaling
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor (Layout tpow tpow_apply)
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

variable {P K : Type} [Field K]

/-- Scaling the target by a scalar scales the test value at power `n`
by the scalar's `n`th power. All words and all precision budgets stay fixed. -/
theorem span_scale {X : Type} [Finite X] {L : Layout P X} {t : X → K}
    {V : Set (Obj K P)} (h : AsymptoticSpan (Raw.of L t).obj V) (d : K) :
    AsymptoticSpan (Raw.of L (d • t)).obj V := by
  classical
  let := Fintype.ofFinite X
  intro c ε he
  obtain ⟨A,fin,pack,hA⟩ := h c ε he
  refine ⟨A,fin,pack,?_⟩
  filter_upwards [hA] with n hn
  rw [← Raw.power_obj] at hn ⊢
  obtain ⟨W,hW,hw,test⟩ := hn _ (L.pow n) (tpow t n) rfl
  refine Tests.ticket (L := L.pow n) (t := tpow (d • t) n) ⟨W,hW,hw,?_⟩
  intro f hf vanish
  have kill := test f hf vanish
  simp only [tpow_apply] at kill
  simp only [tpow_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp_rw [mul_left_comm (f _) (d ^ n), ← Finset.mul_sum, kill, mul_zero]

/-- A supply which restricts to the original one still offers every
packet of every positive length. -/
theorem span_supply {x y z : Obj K P} (h : AsymptoticSpan x {y}) (hz : z.Res y) :
    AsymptoticSpan x {z} := by
  intro c ε he
  obtain ⟨A,fin,pack,hA⟩ := h c ε he
  refine ⟨A,fin,?_,hA⟩
  intro p hp
  obtain ⟨t,ht,r⟩ := pack hp
  rw [Set.singleton_pow,Set.mem_singleton_iff] at ht
  subst t
  exact ⟨_,by rw [Set.singleton_pow]; exact Set.mem_singleton _,(hz.pow p.1).trans r⟩

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

/-- On all rational objects the single unmodified test suffices for
the full order including site maps, powers, spectators and restrictions. -/
theorem object_span [Finite P] [Nonempty P] (x y : Obj ℚ P) :
    AsymptoticSpan x {y} ↔ BelowMod x y := by
  classical
  let := Fintype.ofFinite P
  refine ⟨fun h => ?_,span_of_order⟩
  obtain ⟨I,fi,ni,u,rfl⟩ := obj_surjective x
  obtain ⟨d,X,hd,hX⟩ := clear_weights u
  obtain ⟨J,fj,nj,Y,hy,hy'⟩ := obj_clear y
  have e : ι ∘ X = ι d • u := funext hX
  have k : AsymptoticSpan (obj (ι ∘ X)) {obj (ι ∘ Y)} := by
    rw [e]
    exact span_supply (span_scale (L := cart I) (t := u) h (ι d)) hy'
  refine below_res ((integral_span X Y).mp k) ?_ hy
  rw [e]
  exact obj_unscale u (mt IsFractionRing.to_map_eq_zero_iff.mp hd)

end
end Tensor.Actual
