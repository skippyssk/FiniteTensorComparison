/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

@[expose] public section

/-!
Convert OpenAI's finite mask alphabet to a single family of binary
images. Reindexing the product of the packet domains uses the equality
of powered objects and the local equivalence of nonzero representatives.
-/

namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Filter
open scoped Pointwise
noncomputable section

variable {K S : Type} [Field K]

/-- All presentations of an allowed ticket are binary images of this supply power. -/
def maskResults (y : Raw K S) (n : ℕ) : Set (Obj K S) :=
  {w | ∀ s : Raw K S, s.obj = w → Mask (y.power n) s}

private theorem zero_mask {r s : Raw K S} (h : s.obj = 0) : Mask r s := by
  refine ⟨fun _ => 0, Layout.pure_const _ _, fun _ => .inl rfl, ?_⟩
  intro j
  simp [Raw.obj_zero.mp h]

private theorem transfer_mask {a b r s : Raw K S} (h : Mask r s)
    (ha : a.obj = r.obj) (hb : b.obj = s.obj) : Mask a b := by
  classical
  by_cases z : b.obj = 0
  · exact zero_mask z
  have ne : s.obj ≠ 0 := hb ▸ z
  obtain ⟨e,he,u⟩ := Raw.iso_of ha (ha.symm ▸ h.res.ne ne)
  obtain ⟨d,hd,v⟩ := Raw.iso_of hb z
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite a.X
  obtain ⟨k,hk,hk',eq⟩ := h
  let t (p : a.X × b.X) := (e p.1,d p.2)
  have ht : (a.lay.prod b.lay).Local (r.lay.prod s.lay) t :=
    fun i _ _ h => ⟨he i h.1,hd i h.2⟩
  refine ⟨_,hk.pull ht,fun p => hk' _,?_⟩
  intro j
  simp only [v,eq,finsum_eq_sum_of_fintype]
  symm
  exact Fintype.sum_equiv e _ _ fun x => by rw [u]

private theorem pi_mask {I : Type} [Fintype I] {r s : I → Raw K S}
    (h : ∀ i, Mask (r i) (s i)) : Mask (Raw.pi r) (Raw.pi s) := by
  classical
  let (i : I) := Fintype.ofFinite (r i).X
  choose k hk hz eq using h
  let a (i : I) (p : (∀ i, (r i).X) × (∀ i, (s i).X)) := (p.1 i, p.2 i)
  have ha (i : I) :
      ((Raw.pi r).lay.prod (Raw.pi s).lay).Local ((r i).lay.prod (s i).lay) (a i) :=
    fun _ _ _ h => ⟨h.1 i,h.2 i⟩
  refine ⟨fun p => ∏ i, k i (a i p),
    Layout.pure_prod (fun i _ => (hk i).pull (ha i)),?_,?_⟩
  · intro p
    by_cases h : ∃ i, k i (a i p) = 0
    · obtain ⟨i,hi⟩ := h
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (hz i _).resolve_left (fun he => h ⟨i,he⟩))
  · intro j
    change tpi (fun i => (s i).val) j = ∑ᶠ x : ∀ i, (r i).X,
      tpi (fun i => (r i).val) x * ((∏ i, k i (x i,j i) : ℤ) : K)
    simp only [tpi_apply, eq, finsum_eq_sum_of_fintype, Int.cast_prod,
      Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem product_mask {I : Type} [Fintype I] (y : Raw K S)
    (l : I → ℕ) (w : I → Obj K S)
    (h : ∀ i, w i ∈ maskResults y (l i)) :
    ∏ i, w i ∈ maskResults y (∑ i, l i) := by
  choose z hz using fun i => (w i).exists_rep
  have m (i : I) : Mask (y.power (l i)) (z i) := h i _ (hz i)
  intro s hs
  refine transfer_mask (pi_mask m) ?_ ?_
  · rw [Raw.power_obj,Raw.pi_obj]
    simp only [Raw.power_obj,Finset.prod_pow_eq_pow_sum]
  · simp only [Raw.pi_obj,hz,hs]

private def maskAlphabet (y : Raw K S) : Alpha K S :=
  {p | p.2 ∈ maskResults y p.1}

private theorem receives (y : Raw K S) : Receives (maskAlphabet y) {y.obj} := by
  intro m _ x hx
  rw [Set.singleton_pow, Set.mem_singleton_iff] at hx
  refine ⟨y.power m, by rw [Raw.power_obj, hx], ?_⟩
  intro n _ z h s hs
  exact transfer_mask h (by rw [Raw.power_obj,Raw.power_obj,Raw.power_obj,pow_mul]) hs

private theorem words_masks (y : Raw K S) {n : ℕ} :
    Words (maskAlphabet y) n ⊆ maskResults y n := by
  rintro _ ⟨I,_,l,w,_,hw,rfl,rfl⟩
  exact product_mask y l w hw

/-- Extract the identity transaction. -/
theorem span_of_order [Finite S] [Nonempty S] {x y : Obj ℚ S}
    (h : AsymptoticOrder {x} {y}) : AsymptoticSpan x {y} :=
  h.buy (Set.mem_singleton _)

/-- Every dual test over a fixed menu can be made using binary images
of the actual supply power. The zero supply is included. -/
theorem maskDual [Finite S] {x y : Raw K S} (h : AsymptoticSpan x.obj {y.obj})
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n in atTop, DualBound (maskResults y n) (c * n) (ε * n) (x.obj ^ n) := by
  by_cases hy : y.obj = 0
  · obtain ⟨D,_,sd,t⟩ := h c ε he
    filter_upwards [t,eventually_gt_atTop 0] with n tn hn
    refine tn.mono ?_ le_rfl le_rfl
    intro w hw s hs
    obtain ⟨v,hv,r⟩ := goods_of_word (words_mono sd hw)
    change v ∈ ({y.obj} : Set _) ^ n at hv
    rw [Set.singleton_pow, Set.mem_singleton_iff, hy, zero_pow hn.ne'] at hv
    apply zero_mask
    by_contra z
    exact r.ne (hs ▸ z) hv
  obtain ⟨D,_,sd,t⟩ := h.mask (Live.singleton hy) (receives y) c hc ε he
  filter_upwards [t] with n tn
  rw [one_mul,zero_add] at tn
  exact tn.mono ((words_mono sd).trans (words_masks y)) le_rfl le_rfl

end
end Tensor.Actual
