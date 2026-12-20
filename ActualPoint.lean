/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualDefs
public import Pointwise
public import OAI.NumberTheory.Transcendence.TensorRate.Blocks

@[expose] public section

/-!
The link between ordinary rational arrays and the released tensor objects.
OpenAI's restriction `x.Res y` means that the source x produces y.
-/

open NumberField Finset
namespace Tensor.Actual
open Arrays Scaling
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Tensor (Layout)
noncomputable section

local notation "Z" => (𝓞 ℚ)
variable {P : Type} [Fintype P]

theorem obj_zero :
    obj (I := fun _ : P => Unit) (fun _ => 0) = 0 :=
  Raw.obj_zero.mpr rfl

theorem obj_one :
    obj (I := fun _ : P => Unit) (fun _ => 1) = 1 := by
  apply Raw.obj_eq.mpr
  exact .inl ⟨Equiv.ofUnique (P → Unit) Unit, fun _ _ _ _ => trivial, fun _ => rfl⟩

theorem obj_surjective (x : Obj ℚ P) :
    ∃ (I : P → Type) (_ : ∀ p, Fintype (I p)) (_ : ∀ p, Nonempty (I p))
      (u : (∀ p, I p) → ℚ), obj u = x := by
  classical
  by_cases hx : x = 0
  · exact ⟨fun _ => Unit,inferInstance,inferInstance,fun _ => 0,obj_zero.trans hx.symm⟩
  obtain ⟨I,hI,u,rfl⟩ := obj_cart x
  obtain ⟨a,_⟩ := Raw.exists_ne hx
  exact ⟨I,fun p => Fintype.ofFinite (I p),fun p => ⟨a p⟩,u,rfl⟩

theorem family_injective : Function.Injective (family (P := P)) := by
  intro f g h
  funext x
  obtain ⟨I,fi,ne,u,rfl⟩ := obj_surjective x
  exact congrArg (fun W : Family ℚ P => W I u) h

section Maps
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

theorem obj_kron (u : (∀ p, I p) → ℚ) (v : (∀ p, J p) → ℚ) :
    obj (I := fun p => I p × J p)
      (fun a => u (fun p => (a p).1) * v (fun p => (a p).2)) = obj u * obj v := by
  symm
  unfold obj
  rw [← Raw.prod_obj,Raw.obj_eq]
  have e := (Frame.cartesian I).product (Frame.cartesian J)
  refine .inl ⟨Equiv.ofBijective _ e.1,?_,fun _ => rfl⟩
  intro p s t h
  exact ((Frame.cartesian _).2 p _ _).mpr ((e.2 p s t).mp h)

variable [Nonempty P] [DecidableEq P]

theorem obj_res_iff (u : (∀ p, I p) → ℚ) (v : (∀ p, J p) → ℚ) :
    (obj v).Res (obj u) ↔
      ∃ M : ∀ p, I p → J p → ℚ, ∀ a, u a =
        ∑ b : (∀ p, J p), (∏ p, M p (a p) (b p)) * v b := by
  change (cart J).Res v (cart I) u ↔ _
  rw [res_legMaps]
  have e := (Frame.cartesian J).product (Frame.cartesian I)
  constructor
  · rintro ⟨m,rfl⟩
    choose f _ hf using fun p =>
      (e.entry (0 : ℚ) p (fun _ => True) trivial (m.entry p)).mp
        ⟨m.at_leg p,fun _ => trivial⟩
    refine ⟨fun p i j => f p (j,i),?_⟩
    intro a
    exact sum_congr rfl fun b _ => by simp only [Factors.val,hf,id_eq,mul_comm]
  · rintro ⟨M,he⟩
    let m : LegMaps ℚ (cart J) (cart I) :=
      ⟨fun p z => M p (z.2 p) (z.1 p),fun p => e.from_leg p (fun x => M p x.2 x.1)⟩
    refine ⟨m, funext fun a => (he a).trans ?_⟩
    exact sum_congr rfl fun b _ => mul_comm _ _

end Maps

variable [DecidableEq P] [Nonempty P]

theorem spectral_of_point {f : Obj ℚ P → ℝ} (hf : IsPoint f)
    (hm : ∀ (I J : P → Type) [∀ p, Fintype (I p)] [∀ p,Nonempty (I p)]
      [∀ p, Fintype (J p)] [∀ p,Nonempty (J p)]
      (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ),
      Paper.DyadicOrder x y → f (obj x) ≤ f (obj y)) :
    Paper.SpectralPoint (family f) := by
  refine ⟨fun _ _ _ _ => hf.nonneg _,?_,?_,?_,?_,?_,hm⟩
  · unfold family
    rw [obj_one,hf.one]
  · unfold family
    rw [obj_zero,hf.zero]
  · intro I J _ _ _ _ u v M h
    exact hf.res ((obj_res_iff u v).mpr ⟨M,h⟩)
  · intro I J _ _ _ _ u v
    unfold family
    rw [obj_kron,hf.mul]
  · intro S _ _ D _ _ u v diag off
    classical
    have he : v = ∑ i, block D i (u i) := by
      funext b
      rw [Finset.sum_apply]
      let p₀ : P := Classical.arbitrary P
      let i := (b p₀).1
      rw [sum_eq_single i]
      · by_cases h : b ∈ Set.range (embedBlock D i)
        · obtain ⟨a,ha⟩ := h
          rw [← ha,block_embed]
          exact (diag i a).symm
        · rw [block_zero D i _ b h]
          by_contra hn
          have hall : ∀ p, ∃ a : D i p, (⟨i,a⟩ : Σ j,D j p) = b p := by
            intro p
            have hi : i = (b p).1 := off b hn p₀ p
            rw [hi]
            exact ⟨(b p).2,rfl⟩
          choose a ha using hall
          exact h ⟨a,funext ha⟩
      · intro j _ hj
        by_contra hn
        exact hj (block_site D j (u j) hn p₀).symm
      · simp
    unfold family obj
    rw [he,hf.direct _ _ (reads_block D u)]
    refine sum_congr rfl fun i _ => ?_
    have h := tensorClass_eq.mp (tensorClass_block D i (u i))
    exact le_antisymm (hf.res h.2) (hf.res h.1)


section Lift
variable {W : Family ℚ P}

/-- Ordinary restriction-monotone array values descend to the local-relabeling
quotient. Empty alphabets cause no ambiguity since all zero tensors coincide. -/
theorem lift_res (h : W.Restricts) :
    ∃ f : Obj ℚ P → ℝ, family f = W ∧
      ∀ x y : Obj ℚ P, x.Res y → f y ≤ f x := by
  classical
  choose A fi ne u hu using obj_surjective (P := P)
  let f (x : Obj ℚ P) := @W (A x) (fi x) (ne x) (u x)
  have mono {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
      [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)]
      (s : (∀ p, I p) → ℚ) (t : (∀ p, J p) → ℚ)
      (hr : (obj t).Res (obj s)) : W I s ≤ W J t := by
    obtain ⟨M,e⟩ := (obj_res_iff s t).mp hr
    exact h I J s t M e
  refine ⟨f,?_,?_⟩
  · funext I fi' ne' s
    exact le_antisymm (mono (u (obj s)) s (by rw [hu]))
      (mono s (u (obj s)) (by rw [hu]))
  · intro x y hxy
    exact mono (u y) (u x) (by rw [hu,hu]; exact hxy)

omit [Nonempty P] in
private lemma raw_eq {F : Functional Z P} {f : Obj ℚ P → ℝ} (hf : family f = evaluate F)
    {X : Type} [Fintype X] [Nonempty X] (L : Layout P X) (t : X → ℚ) :
    f (Raw.of L t).obj = extend F (classOf L.setoid t) := by
  classical
  let : ∀ p, Fintype (L.Leg p) := fun p => Fintype.ofFinite _
  let u := t ∘ L.legEquiv.symm
  have eo : (Raw.of L t).obj = obj (I := L.Leg) u := by
    apply Raw.obj_eq.mpr
    exact .inl ⟨L.legEquiv,L.local_legEquiv,fun i =>
      congrArg t (L.legEquiv.symm_apply_apply i).symm⟩
  have et : classOf L.setoid t = tensor (I := L.Leg) u := by
    refine classOf_congr L.legEquiv ?_ ?_
    · intro x
      exact congrArg t (L.legEquiv.symm_apply_apply x).symm
    · intro p x y
      exact L.coord_eq_iff p x y
  rw [eo,et]
  exact congrArg (fun V : Family ℚ P => V L.Leg u) hf

private lemma raw_direct {F : Functional Z P} (norm : F.ghzRate (id : P → P) = 1)
    {f : Obj ℚ P → ℝ} (hf : family f = evaluate F) (hz : f 0 = 0)
    {J X : Type} [Fintype J] [Finite X] (L : Layout P X) (t : J → X → ℚ)
    (h : ∀ p, Reads L t p) :
    f (Raw.of L (∑ j,t j)).obj = ∑ j,f (Raw.of L (t j)).obj := by
  classical
  cases isEmpty_or_nonempty J
  · rw [Fintype.sum_empty,Fintype.sum_empty,Raw.obj_zero.mpr rfl,hz]
  cases isEmpty_or_nonempty X
  · have e (u : X → ℚ) : f (Raw.of L u).obj = 0 := by
      rw [Raw.obj_zero.mpr (Subsingleton.elim _ _),hz]
    simp [e]
  let := Fintype.ofFinite X
  let q := Classical.arbitrary P
  let tag (x : X) := if hx : ∃ j, t j x ≠ 0 then hx.choose else Classical.arbitrary J
  have dec (j : J) (x : X) (hj : t j x ≠ 0) : tag x = j := by
    have hx : ∃ j, t j x ≠ 0 := ⟨j,hj⟩
    rw [show tag x = hx.choose from dite_eq_left hx]
    exact h q _ _ x x hx.choose_spec hj ((L.equivalence q).refl x)
  let μ := ∑ j,t j
  have single (x : X) : μ x = t (tag x) x := by
    unfold μ
    rw [Finset.sum_apply]
    exact sum_eq_single (tag x) (fun j _ hj => by
      by_contra hn
      exact hj (dec j x hn).symm) (by simp)
  have known : ∀ p x y, μ x ≠ 0 → μ y ≠ 0 → L.setoid p x y → tag x = tag y := by
    intro p x y hx hy e
    rw [single] at hx hy
    exact h p _ _ x y hx hy e
  rw [raw_eq hf, extend_by_label F norm L.setoid μ tag known]
  refine sum_congr rfl fun j _ => ?_
  have e : (fun x => if tag x = j then μ x else 0) = t j := by
    funext x
    split
    · next eq => rw [single,eq]
    · next ne => exact (of_not_not fun hn => ne (dec j x hn)).symm
  rw [e,raw_eq hf]

theorem point_of_spectral (hW : Paper.SpectralPoint W) :
    ∃! f : Obj ℚ P → ℝ, IsPoint f ∧ family f = W := by
  obtain ⟨f,hf,mono⟩ := lift_res hW.restricts
  obtain ⟨F,⟨norm,he⟩,_⟩ := (Paper.spectral_iff W).mp hW
  have eval : family f = evaluate F := hf.trans he.symm
  rw [← hf] at hW
  have hz : f 0 = 0 := by
    rw [← obj_zero]
    exact hW.zero
  refine ⟨f,⟨⟨?_,hz,?_,fun {x y} h => mono x y h,?_,?_⟩,hf⟩,?_⟩
  · intro x
    obtain ⟨I,fi,ne,u,rfl⟩ := obj_surjective x
    exact hW.nonneg I u
  · rw [← obj_one]
    exact hW.unit
  · intro x y
    obtain ⟨I,fi,ne,u,rfl⟩ := obj_surjective x
    obtain ⟨J,fj,nj,v,rfl⟩ := obj_surjective y
    rw [← obj_kron]
    exact hW.kron I J u v
  · exact fun L t h => raw_direct norm eval hz L t h
  · exact fun g hg => family_injective (hg.2.trans hf.symm)

end Lift
end
end Tensor.Actual
