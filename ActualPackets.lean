/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualSpan
public import PacketStatement
public import ActualTicket

@[expose] public section

/-!
Identify the coordinate packet dictionary with OpenAI's tagged objects.
A dictionary can be passed to the quotient or lifted back by choosing
one representative per tag. Only the object of a packet matters to a word.
-/

open Filter FinitePackets
open scoped Pointwise
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor (Layout tpow)
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

variable {P : Type} {I J : P → Type}

private abbrev packetRaw (D : Packet P) : Raw ℚ P :=
  Raw.of ⟨D.rel,D.equiv,D.separate,D.glue⟩ D.val

private def tag (D : Packet P) : ℕ × Obj ℚ P :=
  (D.len, (packetRaw D).obj)

private theorem tag_surj : Function.Surjective (tag (P := P)) := by
  rintro ⟨n,x⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨⟨n,r.X,r.lay.rel,r.lay.equivalence,r.lay.separate,r.lay.glue,r.val⟩,rfl⟩

private theorem same_iff {n : ℕ} {p : P} {a b : Index I n} :
    Same p a b ↔ ((cart I).pow n).rel p a b := by
  constructor
  · intro h i q hq
    subst q
    exact h i
  · exact fun h i => h i p rfl

variable [Fintype P] [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

private theorem packet_allowed [DecidableEq P] (y : (∀ p, J p) → ℚ) (D : Packet P) :
    Allowed y D ↔ tag D ∈ Packets {obj y} := by
  change _ ↔ ∃ v ∈ ({obj y} : Set _) ^ D.len, v.Res (packetRaw D).obj
  rw [Set.singleton_pow, Set.exists_mem_singleton]
  unfold obj
  rw [← Raw.power_obj,Obj.res_obj]
  change _ ↔ ((cart J).pow D.len).Res (tpow y D.len) (packetRaw D).lay D.val
  rw [Layout.res_iff]
  constructor
  · rintro ⟨B,d,f,hf,h⟩
    exact ⟨fun a => d * ∏ p ∈ B, f p a, ⟨B,d,f,
      fun p a b g => hf p a b (same_iff.mpr g.1) g.2, fun _ => rfl⟩, h⟩
  · rintro ⟨k,⟨B,d,f,hf,hk⟩,h⟩
    refine ⟨B,d,f,fun p a b e r => hf p a b ⟨same_iff.mp e,r⟩,?_⟩
    intro j
    simp_rw [hk] at h
    exact h j

private theorem packet_word (A : Set (Packet P)) (n : ℕ) (w : Index I n → ℚ) :
    Word A n w ↔ (Raw.of ((cart I).pow n) w).obj ∈ Words (tag '' A) n := by
  constructor
  · rintro ⟨T,ft,d,hd,ha,l,e⟩
    refine ⟨T,ft,fun i => (d i).len,fun i => (packetRaw (d i)).obj,
      hd,fun i => ⟨d i,ha i,rfl⟩,l,?_⟩
    rw [← Raw.pi_obj (fun i => packetRaw (d i)),eq_comm,Raw.obj_eq]
    rcases e with ⟨f,hf,h⟩ | z
    · exact .inl ⟨f,fun p a b h => hf p a b (same_iff.mpr h),h⟩
    · exact .inr z
  · rintro ⟨T,ft,l,v,hl,ha,h,e⟩
    choose d hd de using ha
    have l' (i : T) : (d i).len = l i := congrArg Prod.fst (de i)
    have v' (i : T) : (packetRaw (d i)).obj = v i := congrArg Prod.snd (de i)
    refine ⟨T,ft,d,by simp only [l']; exact hl,hd,by simp only [l']; exact h,?_⟩
    have r : (Raw.of ((cart I).pow n) w).obj = (Raw.pi (fun i => packetRaw (d i))).obj := by
      rw [Raw.pi_obj]
      simp only [v']
      exact e.symm
    rcases Raw.obj_eq.mp r with ⟨f,hf,hw⟩ | z
    · exact .inl ⟨f,fun p _ _ h => hf p (same_iff.mp h),hw⟩
    · exact .inr z

/-- Passing to the quotient preserves the allowed alphabet and all its words.
For the converse, choose just one representative of each tagged object.
No nonvanishing or nonempty-coordinate assumption is made. -/
theorem packet_iff_span [DecidableEq P] (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) :
    FiniteBlock x y ↔ AsymptoticSpan (obj x) {obj y} := by
  constructor
  · intro h c ε he
    obtain ⟨A,hA,goods,events⟩ := h c ε he
    refine ⟨tag '' A,hA.image _,?_,?_⟩
    · rintro _ ⟨D,hD,rfl⟩
      exact (packet_allowed y D).mp (goods D hD)
    filter_upwards [events] with n hn
    obtain ⟨W,count,words,test⟩ := hn
    unfold obj
    rw [← Raw.power_obj]
    exact Tests.ticket (L := (cart I).pow n) (t := tpow x n)
      ⟨W,count,fun w hw => (packet_word A n w).mp (words w hw),
        (integer_test_iff (c*n) W (tpow x n)).mp test⟩
  · intro h c ε he
    obtain ⟨A,hA,goods,events⟩ := h c ε he
    choose liftPack back using (tag_surj (P := P))
    have repr : tag '' (liftPack '' A) = A := by
      rw [Set.image_image]
      simpa only [back] using Set.image_id' A
    refine ⟨liftPack '' A,hA.image _,?_,?_⟩
    · intro D hD
      apply (packet_allowed y D).mpr
      apply goods
      exact repr ▸ Set.mem_image_of_mem tag hD
    filter_upwards [events] with n hn
    unfold obj at hn
    rw [← Raw.power_obj] at hn
    obtain ⟨W,count,words,test⟩ := hn _ ((cart I).pow n) (tpow x n) rfl
    refine ⟨W,count,?_,(integer_test_iff (c*n) W (tpow x n)).mpr test⟩
    intro w hw
    rw [packet_word,repr]
    exact words w hw

end

/-- The finite dictionary criterion in ordinary integer and rational coordinates. -/
theorem verified_packets : FinitePackets.Claim := by
  intro S fs de ne A B fa fb x y
  rw [packet_dyadic_iff, packet_iff_span, object_span, rational_order]

end Tensor.Actual
