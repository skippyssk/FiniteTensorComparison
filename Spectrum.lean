/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/-
Tensor spectrum comparison over integral representatives of rational tensors
AI-generated research code, 2026-12-19. See README.md for the exact scope.
Upstream: lsernau/abc-lean, 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The direct-sum proof adapts the word decomposition from New/Seed/Tensor/Sums.lean
and Lib/Entropy/MethodOfTypes.lean with changes. See LICENSE and NOTICE.
Copyright 2026 Anthropic, PBC (upstream). Apache-2.0.
-/
public import New.Seed.Tensor.Functional

@[expose] public section

/- ===== Comparison ===== -/
section
section
/-!
Bounded integral detection and weighted tensor comparison.
All images and tensor products below are those of the upstream library.
-/
open Real NumberField Fintype
open scoped Pointwise
namespace Tensor.Bridge
open TensorClass

variable {K : Type} [Field K] [NumberField K] {P : Type}
local notation "T" => TensorClass (𝓞 K) P
local notation "Pair" => (T × ℝ)

/-- A list chosen before the tests, with an absolute exponential cutoff for mass. -/
def Detect (p : Pair) (B : Set Pair) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∃ D : ℝ, ∀ k : ℕ,
  ∀ ⦃W A : Type⦄ [Fintype A] (g : P → W) (τ : Partitions W A),
  ∀ S ∈ (TensorClass.push g (k • p.1)).images τ,
    ∃ (J : Type) (_ : Fintype J) (q : J → Pair) (R : J → A → 𝓞 K),
      (card J : ℝ) ≤ exp (ε * k + D) ∧
      (∀ j, q j ∈ k • B) ∧
      (∀ j, R j ∈ (TensorClass.push g (q j).1).images τ) ∧
      ∀ φ : A → 𝓞 K, mass φ ≤ exp (r * k) →
      (∀ j, (q j).2 ≤ k * p.2 + (ε * k + D) → φ ⬝ᵥ R j = 0) → φ ⬝ᵥ S = 0

theorem detects_of_rel {p : Pair} {B : Set Pair} (h : p ≼ B) : Detect p B := by
  intro ε hε r hr
  let d := ε / (1 + r)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * (1 + r) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,H⟩ := h.exists_forall_imagesInHull hd
  refine ⟨D, ?_⟩
  intro k W A _ g τ S hS
  have hk : k • p ∈ k • ({p} : Set Pair) := by simp
  obtain ⟨J,inst,q,R,hcard,hq,hR,test⟩ := H k _ hk g τ S hS
  have hdle : d ≤ ε := by nlinarith
  refine ⟨J,inst,q,R,hcard.trans (exp_le_exp.mpr (by gcongr)), hq,hR,?_⟩
  intro φ hφ vanish
  apply (forall_abv_lt_exp_iff.mp (test φ ⟨r * k, by positivity⟩ hφ))
  intro j hj
  apply vanish j
  simp only [Prod.smul_snd, nsmul_eq_mul, zero_add] at hj
  convert hj using 1
  change _ = _ + _ + d * (r * (k : ℝ))
  linear_combination -(k : ℝ) * hd'

/-- The more expensive target can pay for the unbounded tests. -/
theorem rel_with_fallback {p : Pair} {B : Set Pair} (fin : B.Finite)
    (h : Detect p B) (b : ℝ) :
    p ≼ insert (p.1,b) B := by
  classical
  refine ⟨_,Set.Subset.rfl,fin.insert _,?_⟩
  intro ε he
  let r := (|b - p.2| + 1) / ε
  have hr : 0 < r := by unfold r; positivity
  have pay : b - p.2 ≤ ε * r := by
    rw [show ε * r = |b-p.2| + 1 from mul_div_cancel₀ _ he.ne']
    linarith [le_abs_self (b-p.2)]
  obtain ⟨D,H⟩ := h ε he r hr
  refine ⟨max 0 D + log 2,?_⟩
  intro k a ha
  rw [Set.nsmul_singleton, Set.mem_singleton_iff] at ha
  subst a
  intro W A _ g τ S hS
  obtain ⟨J,inst,q,R,hcard,hq,hR,test⟩ := H k g τ S hS
  let w : Option J → Pair := fun i => Option.elim i (k • (p.1,b)) q
  let Y : Option J → A → 𝓞 K := fun i => Option.elim i S R
  have hD : D ≤ max 0 D := le_max_right _ _
  have h0 : 0 ≤ max 0 D := le_max_left _ _
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨Option J,inferInstance,w,Y,?_,?_,?_,?_⟩
  · rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, ← add_assoc, exp_add,
        exp_log (by norm_num : (0:ℝ) < 2)]
    have ha := hcard.trans (exp_le_exp.mpr (add_le_add_right hD (ε * k)))
    have hb : 1 ≤ exp (ε * k + max 0 D) := one_le_exp_iff.mpr (by positivity)
    linarith
  · rintro (_|j)
    · exact Set.nsmul_subset_nsmul_left (Set.singleton_subset_iff.mpr
        (Set.mem_insert (p.1,b) B)) (by simp [w])
    · exact Set.nsmul_subset_nsmul_left (Set.subset_insert _ _) (hq j)
  · rintro (_|j)
    · exact hS
    · exact hR j
  · intro φ c hφ
    apply forall_abv_lt_exp_iff.mpr
    intro vanish
    simp only [Prod.smul_snd, nsmul_eq_mul, zero_add] at vanish
    by_cases small : (c : ℝ) ≤ r * k
    · apply test φ (hφ.trans (exp_le_exp.mpr small))
      intro j hj
      apply vanish (some j)
      change (q j).2 ≤ _
      linarith [mul_nonneg he.le c.coe_nonneg]
    · apply vanish none
      change k • b ≤ _
      rw [nsmul_eq_mul]
      have hc := mul_le_mul_of_nonneg_left (le_of_not_ge small) he.le
      have hk := mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (α := ℝ) k)
      linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) k)]

/-- This is a property of an arbitrary evaluator, independent of Weighted Hull. -/
def BoundedMonotone (f : T → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ ∀ (p : Pair) (B : Set Pair), B.Finite → Detect p B →
    (∀ q ∈ B, f q.1 ≤ exp q.2) → f p.1 ≤ exp p.2

theorem comparison_iff (f : T → ℝ) :
    IsAsympMonotone f ↔ BoundedMonotone f := by
  constructor
  · intro hf
    refine ⟨hf.nonneg, ?_⟩
    intro p B fin det bounds
    apply hf.le_exp (rel_with_fallback fin det (f p.1))
    intro q hq
    rcases hq with rfl | hq
    · exact le_trans (by linarith : f p.1 ≤ f p.1 + 1) (add_one_le_exp _)
    · exact bounds _ hq
  · rintro ⟨nn,tests⟩
    refine ⟨nn,?_⟩
    intro p B h bounds
    obtain ⟨C,sub,fin,rel⟩ := h.exists_finite
    exact tests p C fin (detects_of_rel rel) fun q hq => bounds q (sub hq)

end Tensor.Bridge
end
section
open Real NumberField Finset
namespace Tensor.Bridge
variable {K A J : Type} [Field K] [NumberField K] [Fintype A] [Fintype J]

theorem integral_gap (z : 𝓞 K) (h : ‖z‖ < 1) : z = 0 := by
  by_contra hn
  exact h.not_ge (one_le_house_of_isIntegral z.isIntegral_coe (by simpa using hn))

theorem dot_bound (u v : A → 𝓞 K) (M : ℝ) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖u ⬝ᵥ v‖ ≤ mass u * M := by
  unfold dotProduct mass
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))

/-- A two-error representation, after clearing a scalar denominator.
The modulus and the denominator are positive integers. -/
theorem two_errors (u s z : A → 𝓞 K) (R : J → A → 𝓞 K)
    (coeff : J → 𝓞 K) (Q D : ℕ) (M E : ℝ) (hd : 0 < D)
    (size : ∀ i, ‖s i‖ ≤ M)
    (low : ∀ i, ‖(D : 𝓞 K) * (s i - Q * z i) - ∑ j, coeff j * R j i‖ ≤ E)
    (bigQ : mass u * M < Q) (smallE : mass u * E < D)
    (vanish : ∀ j, u ⬝ᵥ R j = 0) : u ⬝ᵥ s = 0 := by
  let e (i : A) := (D : 𝓞 K) * (s i - Q * z i) - ∑ j, coeff j * R j i
  have hsum : u ⬝ᵥ e = (D : 𝓞 K) * (u ⬝ᵥ s - Q * (u ⬝ᵥ z)) := by
    have h : ∑ i, u i * ∑ j, coeff j * R j i = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      calc
        _ = coeff j * (u ⬝ᵥ R j) := by
          simp only [dotProduct, mul_sum]
          exact sum_congr rfl fun i _ => mul_left_comm ..
        _ = 0 := by rw [vanish, mul_zero]
    unfold dotProduct e
    simp only [mul_sub, sum_sub_distrib]
    rw [h, sub_zero]
    simp only [mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  have scale (n : ℕ) (a : 𝓞 K) : ‖(n : 𝓞 K) * a‖ = n * ‖a‖ := by
    change house (algebraMap (𝓞 K) K ((n : 𝓞 K) * a)) = n * house (algebraMap (𝓞 K) K a)
    rw [map_mul, map_natCast, ← nsmul_eq_mul, house, house, map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have small := (dot_bound u e E low).trans_lt smallE
  rw [hsum, scale] at small
  have eq : u ⬝ᵥ s = Q * (u ⬝ᵥ z) := by
    apply sub_eq_zero.mp
    apply integral_gap
    exact lt_of_mul_lt_mul_left (by simpa using small :
      (D : ℝ) * ‖u ⬝ᵥ s - Q * (u ⬝ᵥ z)‖ < D * (1 : ℝ)) (by positivity)
  have bound := (dot_bound u s M size).trans_lt bigQ
  rw [eq, scale] at bound
  rw [eq, integral_gap (u ⬝ᵥ z) (lt_of_mul_lt_mul_left (by simpa using bound :
    (Q : ℝ) * ‖u ⬝ᵥ z‖ < Q * (1 : ℝ)) (by positivity)), mul_zero]

end Tensor.Bridge
end
section
open Real NumberField Fintype
open scoped Pointwise
namespace Tensor.Bridge
variable {K : Type} [Field K] [NumberField K] {P : Type}
local notation "T" => TensorClass (𝓞 K) P

/-- A sufficient two-error condition on expanded images. Coefficients have
a common denominator. No a priori bound on their heights is needed here. -/
def ImageApprox (X Y : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 ≤ d ∧ ∀ k : ℕ,
  ∀ ⦃W A : Type⦄ [Fintype A] (g : P → W) (τ : Partitions W A),
  ∀ S ∈ (TensorClass.push g (k • X)).images τ,
    ∃ (J : Type) (_ : Fintype J) (R : J → A → 𝓞 K),
      (card J : ℝ) ≤ exp (ε * k + d) ∧
      (∀ j, R j ∈ (TensorClass.push g (k • Y)).images τ) ∧
      ∃ (coeff : J → 𝓞 K) (Q D : ℕ) (z : A → 𝓞 K) (M E : ℝ),
      0 ≤ M ∧ 0 ≤ E ∧ 0 < D ∧ exp (r * k) * M < Q ∧ exp (r * k) * E < D ∧
      (∀ i, ‖S i‖ ≤ M) ∧
      ∀ i, ‖(D : 𝓞 K) * (S i - Q * z i) - ∑ j, coeff j * R j i‖ ≤ E

theorem approx_detects {X Y : T} (h : ImageApprox X Y) (b : ℝ) :
    Detect (X,b) {(Y,b)} := by
  intro ε he r hr
  obtain ⟨d,hd,H⟩ := h ε he r hr
  refine ⟨d,?_⟩
  intro k W A _ g τ S hS
  obtain ⟨J,inst,R,hcard,hR,c,Q,D,z,M,E,hM,hE,hD,hQ,hsmall,sz,low⟩ := H k g τ S hS
  refine ⟨J,inst,fun _ => k • (Y,b),R,hcard,fun _ => by simp,hR,?_⟩
  intro u hu hv
  apply two_errors u S z R c Q D M E hD sz low
    ((mul_le_mul_of_nonneg_right hu hM).trans_lt hQ)
    ((mul_le_mul_of_nonneg_right hu hE).trans_lt hsmall)
  intro j
  apply hv j
  simp only [Prod.smul_snd,nsmul_eq_mul]
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 1500000 in
theorem image_monotone {X Y : T} (h : ImageApprox X Y) (F : Functional (𝓞 K) P) :
    F X ≤ F Y := by
  apply Real.le_of_forall_lt_exp (F.nonneg Y)
  intro b hb
  exact ((comparison_iff F).mp F.isAsympMonotone).2 (X,b) {(Y,b)} (Set.finite_singleton _)
    (approx_detects h b) (by intro q hq; rw [Set.mem_singleton_iff] at hq; subst q; exact hb.le)
end Tensor.Bridge
end
section
open Real NumberField Fintype
namespace Tensor.Bridge
variable {K : Type} [Field K] [NumberField K] {P : Type} [Fintype P] [Nonempty P]
/-- Positive scale normalizes without changing monotonicity. -/
theorem normalized (F : Functional (𝓞 K) P) (h : 0 < F.ghzRate (id : P → P)) :
    ∃ G : Functional (𝓞 K) P, G.ghzRate (id : P → P) = 1 ∧
      ∀ t, F t = (G t) ^ F.ghzRate (id : P → P) := by
  refine ⟨F.scale (inv_pos.mpr h), ?_, ?_⟩
  · unfold Functional.ghzRate
    rw [Functional.comap_scale,Functional.scale_apply,logb_rpow_eq_mul_logb_of_pos (Functional.apply_ghz_pos _ _)]
    exact inv_mul_cancel₀ h.ne'
  · intro t
    rw [Functional.scale_apply, ← Real.rpow_mul (F.nonneg t),inv_mul_cancel₀ h.ne',Real.rpow_one]
end Tensor.Bridge
end
section

open Finset Real Discrete MulAction NumberField
open scoped Pointwise
namespace Tensor.Bridge
open TensorClass Partitions
variable {K P Ω ι : Type} [ValuedSeminormedRing K] [Fintype P] [Nonempty P]
  [Fintype Ω] [Fintype ι] [Nonempty ι]

/-- Direct sums over a common sample presentation. The discrete partition
on the summand index makes the blocks visible at every site. -/
theorem direct_sum (F : Functional K P) (norm : F.ghzRate (id : P → P) = 1)
    (κ : Partitions P Ω) (μ : ι → Ω → K) :
    F (classOf (κ.prod ⊥) (fun s : Ω × ι => μ s.2 s.1)) =
      ∑ i, F (classOf κ (μ i)) := by
  classical
  let ν (s : Ω × ι) := μ s.2 s.1
  let a (i : ι) := F (classOf κ (μ i))
  let X := classOf (κ.prod ⊥) ν
  have ha (i) : 0 ≤ a i := F.nonneg _
  have sandwich (k : ℕ) :
      F X ^ k ≤ (∑ i, a i) ^ k * exp (0 + Fintype.card ι * log (k + 1)) ∧
      (∑ i, a i) ^ k ≤ F X ^ k * exp (0 + Fintype.card ι * log (k + 1)) := by
    let types := univ.image (rearrangements : (Fin k → ι) → _)
    let part (n) (s : Fin k → Ω × ι) :=
      if rearrangements (Prod.snd ∘ s) = n then ∏ l, ν (s l) else 0
    let parts := Partitions.pi fun _ : Fin k => κ.prod (⊥ : Partitions P ι)
    let b (n) := F (classOf parts (part n))
    have few : #types ≤ (k + 1) ^ Fintype.card ι := card_image_le_of_smul orbit_smul
    have size : (#types : ℝ) ≤ exp (0 + Fintype.card ι * log (k + 1)) := by
      rw [zero_add, ← Real.log_pow, Real.exp_log (by positivity)]
      exact_mod_cast few
    have val (ω : Fin k → ι) :
        b (rearrangements ω) = ∑ w with rearrangements w = rearrangements ω,
            ∏ l : Fin k, a (w l) := by
      have eq : F (classOf parts (part (rearrangements ω))) = F (
          (∑ l, classOf κ (μ (ω l))) + ghz (rearrangements ω)) := by
        rw [← classOf_pi, ghz, ← classOf_prod, kron_one]
        exact le_antisymm (F.isAsympMonotone.monotone (isSimulatedBy_pow_ite_rearrangements ω).2.classOf_le)
          (F.isAsympMonotone.monotone (isSimulatedBy_pow_ite_rearrangements ω).1.classOf_le)
      have gh := F.comap_ghz (rearrangements ω) (id : P → P)
      rw [norm, Functional.comap_id, one_mul, exp_log (by positivity)] at gh
      unfold b
      rw [eq, F.apply_add, F.apply_sum, gh, rearrangements.sum_prod_eq_card_mul, mul_comm]
    have total : ∑ n ∈ types, b n = (∑ i, a i) ^ k := by
      symm
      calc (∑ i, a i) ^ k = ∑ n ∈ types, ∑ w : Fin k → ι with rearrangements w = n, ∏ l, a (w l) := by
             rw [Fintype.sum_pow, sum_fiberwise_of_maps_to (by simp [types])]
           _ = _ := by
             symm
             apply sum_congr rfl
             exact forall_mem_image.2 fun ω _ => val ω
    have hnn : 0 ≤ (∑ i, a i) ^ k := pow_nonneg (sum_nonneg fun i _ => ha i) _
    have hpow : F X ^ k = F (classOf parts (fun s => ∏ l, ν (s l))) := by
      change _ = F (classOf (Partitions.pi fun _ : Fin k => κ.prod ⊥) (fun s => ∏ l, ν (s l)))
      rw [classOf_pow]
      exact (F.map_nsmul_eq_pow _ _).symm
    have hb (n) (hn : n ∈ types) : b n ≤ F X ^ k := by
      rw [hpow]
      apply F.isAsympMonotone.monotone
      let v : P := Classical.arbitrary P
      apply IsSimulatedBy.classOf_le
      apply IsSimulatedBy.ite (v := v)
      intro s t hst
      have e : Prod.snd ∘ s = Prod.snd ∘ t := funext fun l => (hst l).2
      exact congrArg (fun z => rearrangements z = n) e
    constructor
    · have hsum : (fun s : Fin k → Ω × ι => ∏ l, ν (s l)) = ∑ n ∈ types, part n := by
        funext s
        simp [part,types]
      have aux := F.apply_sum_le (id : P → P) types (κ := parts) (μ := part)
        (b := (∑ i, a i) ^ k) hnn (by
          rw [Functional.comap_id, ← total]
          exact fun i hi => single_le_sum (f := b) (fun j _ => F.nonneg _) hi)
      have pos : 0 < #types := Finset.card_pos.mpr (univ_nonempty.image _)
      rw [Functional.comap_id,norm,one_mul,exp_log (by positivity)] at aux
      rw [hpow,hsum]
      exact aux.trans (mul_le_mul_of_nonneg_left size hnn)
    · rw [← total]
      calc
        _ ≤ ∑ _n ∈ types, F X ^ k := sum_le_sum hb
        _ = F X ^ k * (#types : ℝ) := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left size (pow_nonneg (F.nonneg _) _)
  exact le_antisymm
    (le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card ι) (sum_nonneg fun i _ => ha i) fun k _ => (sandwich k).1)
    (le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card ι) (F.nonneg X) fun k _ => (sandwich k).2)

end Tensor.Bridge
end
section
open Filter Topology
namespace Tensor.Bridge

/-- Squared quadrilateral comparison on parallelograms forces equality. -/
theorem parallelogram (N : Seminorm ℝ (ℝ × ℝ))
    (quad : ∀ u v, N (u+v)^2 + N (u-v)^2 ≤ 2*N u^2 + 2*N v^2)
    (u v : ℝ × ℝ) :
    N (u+v)^2 + N (u-v)^2 = 2*N u^2 + 2*N v^2 := by
  have h := quad (u+v) (u-v)
  rw [show u + v + (u - v) = (2 : ℝ) • u by rw [two_smul]; abel,
      show u + v - (u - v) = (2 : ℝ) • v by rw [two_smul]; abel,
      map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact le_antisymm (quad _ _) (by linarith)

/-- Conditional on the quadrilateral inequality, the exact limit in
GeodesicFunctional.IsCurved fixes all coefficients, even the mixed term. -/
theorem plane_formula (N : Seminorm ℝ (ℝ × ℝ))
    (quad : ∀ u v, N (u+v)^2 + N (u-v)^2 ≤ 2*N u^2 + 2*N v^2)
    (unit : N (0,1) = 1)
    (curve : ∀ x : ℝ, Tendsto (fun y : ℝ => y * (N (x,y) - y)) atTop (𝓝 (x^2)))
    (x y : ℝ) : N (x,y)^2 = 2*x^2 + y^2 := by
  have sq (a : ℝ) : Tendsto (fun t : ℝ => N (a,t)^2 - t^2) atTop (𝓝 (2*a^2)) := by
    have h : Tendsto (fun t : ℝ => N (a,t) - t) atTop (𝓝 0) := by
      apply ((curve a).div_atTop tendsto_id).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_div_cancel_left₀ _ ht.ne'
    have H := ((curve a).const_mul 2).add (h.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at H
    exact H.congr (fun t => by ring)
  have vert (t : ℝ) : N (0,t)^2 = t^2 := by
    rw [show ((0,t) : ℝ × ℝ) = t • ((0,1) : ℝ × ℝ) by ext <;> simp,
        map_smul_eq_mul, unit, mul_one, Real.norm_eq_abs, sq_abs]
  have hp := (sq x).comp (tendsto_atTop_add_const_right atTop y tendsto_id)
  have hm := (sq (-x)).comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)
  have H : Tendsto (fun _ : ℝ => 2*N (x,y)^2 - 2*y^2) atTop (𝓝 (2*x^2 + 2*(-x)^2)) := by
    apply (hp.add hm).congr
    intro t
    have e := parallelogram N quad (x,y) (0,t)
    rw [vert, ← map_neg_eq_map N ((x,y) - (0,t)),
        show (x,y) + ((0,t) : ℝ × ℝ) = (x,t+y) by ext <;> simp [add_comm],
        show -((x,y) - ((0,t) : ℝ × ℝ)) = (-x,t + -y) by ext <;> simp [sub_eq_add_neg]] at e
    dsimp
    linarith
  have h := tendsto_nhds_unique H tendsto_const_nhds
  linarith

end Tensor.Bridge
end
section
open NumberField Real
namespace Tensor.Bridge
open TensorClass Partitions
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [Nonempty P]
local notation "T" => TensorClass (𝓞 K) P

/-- The exact intermediate class. This is *not* an alias for OpenAI's modular points.
The bounded tests are an additional hypothesis in the converse direction. -/
structure DetectorPoint (f : T → ℝ) : Prop where
  unit : f 0 = 1
  mul : ∀ X Y, f (X + Y) = f X * f Y
  binary : f (ghz Bool) = 2
  tests : BoundedMonotone f
  approx : ∀ X Y, ImageApprox X Y → f X ≤ f Y
  sums : ∀ (ι Ω : Type) [Fintype ι] [Nonempty ι] [Fintype Ω]
    (κ : Partitions P Ω) (μ : ι → Ω → 𝓞 K),
    f (classOf (κ.prod ⊥) (fun s : Ω × ι => μ s.2 s.1)) = ∑ i, f (classOf κ (μ i))

theorem point_of_normalized (G : Functional (𝓞 K) P)
    (hG : G.ghzRate (id : P → P) = 1) : DetectorPoint G := by
  refine ⟨G.apply_zero,G.apply_add,?_,(comparison_iff G).mp G.isAsympMonotone,
    fun X Y h => image_monotone h G, fun _ _ _ _ _ κ μ => direct_sum G hG κ μ⟩
  have h := G.comap_ghz Bool (id : P → P)
  simpa [hG, Real.exp_log (by norm_num : (0:ℝ) < 2)] using h

theorem point_iff (f : T → ℝ) : DetectorPoint f ↔
    ∃ G : Functional (𝓞 K) P, G.ghzRate (id : P → P) = 1 ∧ ∀ t, G t = f t := by
  constructor
  · intro hf
    let G : Functional (𝓞 K) P :=
      { toFun := f
        map_zero_eq_one' := hf.unit
        map_add_eq_mul' := hf.mul
        isAsympMonotone' := (comparison_iff f).mpr hf.tests }
    refine ⟨G,?_,fun _ => rfl⟩
    rw [Functional.ghzRate, Functional.comap_id]
    change logb 2 (f (ghz Bool)) = 1
    rw [hf.binary, logb, div_self (by positivity)]
  · rintro ⟨G,hG,h⟩
    rw [← show (⇑G) = f from funext h]
    exact point_of_normalized G hG

/-- Existence and pointwise uniqueness of the positive-scale representative. -/
theorem unique_point (F : Functional (𝓞 K) P)
    (ha : 0 < F.ghzRate (id : P → P)) :
    ∃! f : T → ℝ, DetectorPoint f ∧ ∀ t, F t = f t ^ F.ghzRate (id : P → P) := by
  obtain ⟨G,hG,recover⟩ := normalized F ha
  refine ⟨G,⟨point_of_normalized G hG,recover⟩,?_⟩
  rintro f ⟨hf,h⟩
  funext t
  have e := (h t).symm.trans (recover t)
  exact (Real.rpow_left_inj (hf.tests.1 t) (G.nonneg t) ha.ne').mp e

theorem power_of_point {f : T → ℝ} (hf : DetectorPoint f) {a : ℝ} (ha : 0 < a) :
    ∃ F : Functional (𝓞 K) P, F.ghzRate (id : P → P) = a ∧ ∀ t, F t = f t ^ a := by
  obtain ⟨G,hG,he⟩ := (point_iff f).mp hf
  refine ⟨G.scale ha, ?_, by intro t; rw [Functional.scale_apply, he]⟩
  unfold Functional.ghzRate at *
  rw [Functional.comap_scale, Functional.scale_apply,
    logb_rpow_eq_mul_logb_of_pos (Functional.apply_ghz_pos _ _), hG, mul_one]

end Tensor.Bridge
end
end

/- ===== Fourier ===== -/
section
open Finset Real
noncomputable section
namespace Tensor.Fourier
variable {A J : Type} [Fintype A] [Fintype J] {L : ℕ} [NeZero L]
local notation "Z" => ZMod L

def phase (u : A → ℤ) (x : A → Z) : ℂ :=
  ZMod.stdAddChar (∑ i, (u i : Z) * x i)

inductive Band (p : ℕ) : ((A → Z) → ℂ) → Prop where
| wave (u : A → ℤ) (h : ∀ i, |u i| ≤ (p:ℤ)) : Band p (phase u)
| plus {f g} : Band p f → Band p g → Band p (fun x => f x + g x)
| scale (c : ℂ) {f} : Band p f → Band p (fun x => c * f x)

variable {p q : ℕ} {f g : (A → ZMod L) → ℂ}

lemma Band.one : Band p (fun _ : A → Z => (1:ℂ)) := by
  have eq : phase (L:=L) (fun _ : A => (0:ℤ)) = (fun _ => 1) := by funext x; simp [phase]
  rw [← eq]
  exact Band.wave _ (by simp)

lemma Band.mul (hf : Band p f) (hg : Band q g) :
    Band (p+q) (fun x => f x * g x) := by
  induction hf with
  | plus _ _ a b => simpa only [add_mul] using a.plus b
  | scale c _ a => simpa only [mul_assoc] using a.scale c
  | wave u hu =>
    induction hg with
    | plus _ _ a b => simpa only [mul_add] using a.plus b
    | scale c _ a => simpa only [mul_left_comm (phase u _) c] using a.scale c
    | wave v hv =>
      have h : ∀ i, |(u+v) i| ≤ ((p+q:ℕ):ℤ) := by
        intro i
        rw [Pi.add_apply, Nat.cast_add]
        exact (abs_add_le ..).trans (add_le_add (hu i) (hv i))
      convert Band.wave (L:=L) _ h using 1
      funext x
      simp only [phase, Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib,
        AddChar.map_add_eq_mul]

lemma Band.pow (hf : Band p f) (n : ℕ) :
    Band (p*n) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Band.one
  | succ n ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hf

lemma Band.prod {ι : Type} (s : Finset ι) (F : ι → (A → Z) → ℂ)
    (h : ∀ i, Band p (F i)) :
    Band (p*s.card) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Band.one
  | @insert i s hi ih =>
    simpa only [card_insert_of_notMem hi, Nat.mul_succ, prod_insert hi, mul_comm (F i _)] using ih.mul (h i)

def kern (x : Z) : ℝ := (1 + (ZMod.stdAddChar x).re) / 2

lemma kern_val (x : Z) : kern x = 1 - sin (π * |(x.valMinAbs:ℝ)| / L)^2 := by
  unfold kern
  conv_lhs => rw [← ZMod.coe_valMinAbs x, ZMod.stdAddChar_coe]
  rw [show (2 * (π:ℂ) * Complex.I * (x.valMinAbs:ℂ) / L) =
    ((2 * (π * (x.valMinAbs:ℝ) / L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_two_mul']
  rcases le_total 0 (x.valMinAbs : ℝ) with h|h
  · rw [abs_of_nonneg h]; nlinarith [Real.sin_sq_add_cos_sq (π*(x.valMinAbs:ℝ)/L)]
  · rw [abs_of_nonpos h, mul_neg, neg_div, Real.sin_neg]; nlinarith [Real.sin_sq_add_cos_sq (π*(x.valMinAbs:ℝ)/L)]

lemma kern_band (i : A) : Band 1 (fun x : A → Z => (kern (x i) : ℂ)) := by
  classical
  let e : A → ℤ := Pi.single i 1
  have he : ∀ j, |e j| ≤ ((1:ℕ):ℤ) := by
    intro j; by_cases h : j = i <;> simp [e, h]
  have a := Band.wave (L:=L) e he
  have b := Band.wave (L:=L) (-e) (p:=1) (by simpa using he)
  have h := (Band.one (p:=1) |>.plus ((a.plus b).scale (1/2))).scale (1/2)
  convert h using 1
  funext x
  have eh : ∀ y : A → Z, (∑ j, (e j : Z) * y j) = y i := by
    intro y
    simp [e, Pi.single_apply, ite_mul]
  simp only [phase, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib, eh,
    AddChar.map_neg_eq_conj, Complex.add_conj, kern]
  push_cast
  ring

def lin (R : J → A → ℤ) (w : J → Z) (i : A) : Z := ∑ j, w j * (R j i : Z)

lemma phase_add (u : A → ℤ) (x y : A → Z) :
    phase u (x+y) = phase u x * phase u y := by
  simp only [phase, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

open scoped Classical in
lemma avg_eq (R : J → A → ℤ) (v : A → Z)
    (h : ∀ u : A → ℤ, (∀ i, |u i| ≤ (p:ℤ)) →
      (∀ j, ((u ⬝ᵥ R j : ℤ) : Z) = 0) → (∑ i, (u i : Z)*v i) = 0)
    (hf : Band p f) :
    ∑ w : J → Z, f (v + lin R w) = ∑ w : J → Z, f (lin R w) := by
  classical
  induction hf with
  | plus _ _ a b => simp only [sum_add_distrib,a,b]
  | scale c _ a => rw [← mul_sum, ← mul_sum, a]
  | wave u hu =>
    simp only [phase_add, ← mul_sum]
    by_cases hz : ∀ j, ((u ⬝ᵥ R j : ℤ) : Z) = 0
    · simp [phase, h u hu hz]
    push Not at hz
    obtain ⟨j,hj⟩ := hz
    let t : J → Z := Pi.single j 1
    have he : phase u (lin R t) ≠ 1 := by
      have e : lin R t = fun i => (R j i : Z) := by
        ext i; simp [lin,t,Pi.single_apply,ite_mul]
      rw [e,phase,← (ZMod.stdAddChar (N:=L)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [dotProduct] using hj
    have shift (w : J → Z) : lin R (w+t) = lin R w + lin R t := by
      ext i; simp [lin,add_mul,sum_add_distrib]
    have e := Equiv.sum_comp (Equiv.addRight t) (fun w => phase u (lin R w))
    simp only [Equiv.coe_addRight,shift,phase_add,← sum_mul] at e
    have z := (mul_eq_zero.mp (show (∑ w : J → Z, phase u (lin R w)) *
        (phase u (lin R t) - 1) = 0 by rw [mul_sub,e,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr he)
    rw [z,mul_zero]

lemma kern_range (x : Z) : 0 ≤ kern x ∧ kern x ≤ 1 := by
  rw [kern_val]
  constructor
  · nlinarith [Real.sin_sq_le_one (π * |(x.valMinAbs:ℝ)| / L)]
  · exact sub_le_self _ (sq_nonneg _)

lemma peak_bound (Q : ℕ) (hQ : 0 < Q) (x : Z)
    (hx : (L:ℝ) ≤ |(x.valMinAbs:ℝ)| * (Q:ℝ)^2) :
    kern x ^ (Q^4) ≤ 1/2 := by
  have hL : (0:ℝ) < L := by exact_mod_cast (NeZero.pos L)
  let z := |(x.valMinAbs:ℝ)|
  have hz : 2*z ≤ L := by
    have h := x.natAbs_valMinAbs_le
    have h' : 2*x.valMinAbs.natAbs ≤ L := by omega
    unfold z
    have h2 : (2:ℤ)*|x.valMinAbs| ≤ L := by rw [← Int.natCast_natAbs]; exact_mod_cast h'
    exact_mod_cast h2
  have lo : 0 ≤ π*z/L := by unfold z; positivity
  have hi : π*z/L ≤ π/2 := by
    rw [div_le_div_iff₀ hL (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left hz pi_pos.le]
  have hs : 1/(Q:ℝ)^2 ≤ sin (π*z/L) := by
    apply le_trans _ (Real.mul_le_sin lo hi)
    rw [show 2/π*(π*z/L) = 2*z/L by field_simp]
    rw [div_le_div_iff₀ (by positivity) hL]
    change (L:ℝ) ≤ z*(Q:ℝ)^2 at hx
    nlinarith
  have h1 : kern x * (1 + 1/(Q:ℝ)^4) ≤ 1 := by
    have h := pow_le_pow_left₀ (by positivity) hs 2
    rw [div_pow, one_pow, ← pow_mul] at h
    have hk : kern x ≤ 1 - 1/(Q:ℝ)^4 := by
      rw [kern_val]; exact sub_le_sub_left h _
    nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ 1/(Q:ℝ)^4 by positivity),
      sq_nonneg (1/(Q:ℝ)^4)]
  have h2 : (2:ℝ) ≤ (1+1/(Q:ℝ)^4)^(Q^4) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(Q:ℝ)^4 by linarith [show 0 ≤ 1/(Q:ℝ)^4 by positivity]) (Q^4)
    push_cast at h
    rw [mul_one_div_cancel (by positivity : (Q:ℝ)^4 ≠ 0)] at h
    linarith
  have h3 := pow_le_pow_left₀ (mul_nonneg (kern_range x).1 (by positivity)) h1 (Q^4)
  rw [mul_pow,one_pow] at h3
  nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (kern_range x).1 (Q^4))]

/-- Bounded frequency detection forces a near hit on the *finite* parameter grid. -/
theorem grid (R : J → A → ℤ) (v : A → Z) (Q k : ℕ) (hq : 0 < Q)
    (big : L ^ Fintype.card J < 2 ^ k)
    (h : ∀ u : A → ℤ, (∀ i, |u i| ≤ ((Q^4*k*Fintype.card A:ℕ):ℤ)) →
      (∀ j, ((u ⬝ᵥ R j : ℤ) : Z) = 0) → (∑ i, (u i : Z)*v i) = 0) :
    ∃ w : J → Z, ∀ i, |((v i + lin R w i).valMinAbs:ℝ)| * (Q:ℝ)^2 < L := by
  classical
  let n := Q^4*k
  let F (x : A → Z) := ∏ i, kern (x i) ^ n
  have hf : Band (n*Fintype.card A) (fun x => (F x:ℂ)) := by
    have w := Band.prod (p:=1*n) (univ : Finset A)
      (fun i x => (kern (x i) : ℂ)^n) (fun i => (kern_band (L:=L) i).pow n)
    simpa [F] using w
  have e : ∑ w : J → Z, F (v + lin R w) = ∑ w : J → Z, F (lin R w) := by
    exact_mod_cast avg_eq R v h hf
  have lower : 1 ≤ ∑ w : J → Z, F (lin R w) := by
    have h0 : F (lin R 0) = 1 := by simp [F,lin,kern]
    rw [← h0]
    exact single_le_sum (f:=fun w => F (lin R w))
      (fun w _ => prod_nonneg fun i _ => pow_nonneg (kern_range _).1 _) (mem_univ _)
  by_contra! bad
  have upper (w : J → Z) : F (v + lin R w) ≤ (1/2:ℝ)^k := by
    obtain ⟨i,hi⟩ := bad w
    let y := (v + lin R w)
    calc
      F y ≤ kern (y i) ^ n := by
        unfold F
        rw [← mul_prod_erase _ _ (mem_univ i)]
        apply mul_le_of_le_one_right (pow_nonneg (kern_range _).1 _)
        apply le_trans _ (show (∏ _i ∈ univ.erase i, (1:ℝ)) ≤ 1 by simp)
        exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (kern_range _).1 _) fun _ _ => pow_le_one₀ (kern_range _).1 (kern_range _).2
      _ ≤ _ := by
        rw [show n = Q^4*k from rfl,pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (kern_range _).1 _) (peak_bound Q hq _ hi) _
  rw [← e] at lower
  have B := lower.trans (sum_le_sum (fun w _ => upper w))
  rw [sum_const,card_univ,Fintype.card_fun,ZMod.card,nsmul_eq_mul,one_div,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by positivity), one_mul] at B
  exact big.not_ge (by exact_mod_cast B)

/-- An integral finite Fourier transference statement. D need not be a power of two,
but can be chosen so. The tests are taken before choosing the coefficients. -/
theorem finite_transfer (R : J → A → ℤ) (s : A → ℤ) (Q D k : ℕ)
    (hq : 0 < Q) (hd : 0 < D) (big : (Q*D) ^ Fintype.card J < 2 ^ k)
    (test : ∀ u : A → ℤ, (∀ i, |u i| ≤ ((Q^4*k*Fintype.card A:ℕ):ℤ)) →
      (∀ j, ((Q*D:ℕ):ℤ) ∣ u ⬝ᵥ R j) → u ⬝ᵥ s = 0) :
    ∃ (b : J → ℤ) (z : A → ℤ), (∀ j, |b j| < ((Q*D:ℕ):ℤ)) ∧
      ∀ i, |(D:ℤ) * (s i - Q * z i) - ∑ j, b j * R j i| * Q < D := by
  let N := Q*D
  have hN : 0 < N := Nat.mul_pos hq hd
  let : NeZero N := ⟨hN.ne'⟩
  let v (i : A) : ZMod N := (D:ZMod N) * (s i:ZMod N)
  have H : ∀ u : A → ℤ, (∀ i, |u i| ≤ ((Q^4*k*Fintype.card A:ℕ):ℤ)) →
      (∀ j, ((u ⬝ᵥ R j : ℤ) : ZMod N) = 0) → (∑ i, (u i : ZMod N)*v i) = 0 := by
    intro u hu h
    have e := test u hu fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (h j)
    have f : ((u ⬝ᵥ s : ℤ) : ZMod N) = 0 := by rw [e,Int.cast_zero]
    simp only [dotProduct,Int.cast_sum,Int.cast_mul] at f
    simp only [v,mul_left_comm (u _ : ZMod N) (D:ZMod N), ← mul_sum, f,mul_zero]
  obtain ⟨w,hw⟩ := grid R v Q k hq big H
  let b (j : J) : ℤ := -((w j).val:ℤ)
  have hbi (i : A) : ((N:ℤ) ∣ ((D:ℤ)*s i - ∑ j, b j * R j i) -
        (v i + lin R w i).valMinAbs) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simp [v,b,lin,neg_mul,sum_neg_distrib]
  choose z hz using hbi
  refine ⟨b,z,?_,?_⟩
  · intro j
    simp only [b,abs_neg,Int.abs_natCast]
    exact_mod_cast (w j).val_lt
  intro i
  have eq : (D:ℤ)*(s i - Q*z i) - ∑ j, b j * R j i = (v i + lin R w i).valMinAbs := by
    have e := hz i
    simp only [N,Nat.cast_mul] at e
    linear_combination e
  rw [eq]
  have h := hw i
  rw [show (N : ℝ) = (Q:ℝ)*D by simp [N]] at h
  have h' : |((v i + lin R w i).valMinAbs:ℝ)| * (Q:ℝ) < D := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ Q by positivity)
    linarith
  exact_mod_cast h'

/-- One uniform exponential budget controls the dimension, number of terms,
coefficient heights and desired precision. All constants are explicit. -/
theorem dyadic (R : J → A → ℤ) (s : A → ℤ) (e : ℕ)
    (he : 1 ≤ e) (dim : Fintype.card A ≤ 2^e) (terms : Fintype.card J ≤ 2^e)
    (entries : ∀ j i, |R j i| ≤ 2^e)
    (test : ∀ u : A → ℤ, (∑ i, |u i|) ≤ 2^(13*e) →
      (∀ j, u ⬝ᵥ R j = 0) → u ⬝ᵥ s = 0) :
    ∃ (b : J → ℤ) (z : A → ℤ), (∀ j, |b j| < 2^(17*e)) ∧
      ∀ i, |2^(16*e) * (s i - 2^e * z i) - ∑ j, b j * R j i| * 2^e < 2^(16*e) := by
  let Q := 2^e
  let D := Q^16
  let k := 17*e*Fintype.card J+1
  have h2 : 2 ≤ Q := by exact (show 2^1 ≤ 2^e from Nat.pow_le_pow_right (by decide) he)
  have hb : (Q*D)^Fintype.card J < 2^k := by
    rw [show Q*D = 2^(17*e) by unfold D Q; rw [mul_comm 17, pow_mul]; ring, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hk : k ≤ Q^7 := by
    have hq : e ≤ Q := (Nat.lt_two_pow_self (n:=e)).le
    have h1 : 1 ≤ Q^2 := Nat.one_le_pow _ _ (by omega)
    have h18 : 18 ≤ Q^5 := (by decide : 18 ≤ 2^5).trans (Nat.pow_le_pow_left h2 _)
    calc
      k ≤ 17*Q*Q+1 := by unfold k; gcongr
      _ ≤ 18*Q^2 := by linarith
      _ ≤ Q^5*Q^2 := Nat.mul_le_mul_right _ h18
      _ = Q^7 := by ring
  have H : ∀ u : A → ℤ, (∀ i, |u i| ≤ ((Q^4*k*Fintype.card A:ℕ):ℤ)) →
      (∀ j, ((Q*D:ℕ):ℤ) ∣ u ⬝ᵥ R j) → u ⬝ᵥ s = 0 := by
    intro u hu ht
    have hsum : (∑ i, |u i|) ≤ 2^(13*e) := by
      calc
        _ ≤ ∑ _ : A, ((Q^4*k*Fintype.card A:ℕ):ℤ) := sum_le_sum fun i _ => hu i
        _ = ((Fintype.card A * (Q^4*k*Fintype.card A):ℕ):ℤ) := by simp
        _ ≤ ((Q*(Q^4*Q^7*Q):ℕ):ℤ) := by exact_mod_cast (show Fintype.card A * (Q^4*k*Fintype.card A) ≤ Q*(Q^4*Q^7*Q) by gcongr)
        _ = 2^(13*e) := by rw [mul_comm 13, pow_mul]; simp [Q]; ring
    apply test u hsum
    intro j
    have hlt : |u ⬝ᵥ R j| < ((Q*D:ℕ):ℤ) := by
      calc
        _ ≤ ∑ i, |u i * R j i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |u i| * 2^e := sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact entries j i
        _ ≤ 2^(13*e) * 2^e := by rw [← sum_mul]; gcongr
        _ = 2^(14*e) := by rw [← pow_add]; ring_nf
        _ < 2^(17*e) := pow_lt_pow_right₀ (by norm_num) (by omega)
        _ = _ := by rw [mul_comm 17, pow_mul]; simp [D,Q]; ring
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (ht j) (by simpa [← Int.ofNat_lt, Int.natCast_natAbs] using hlt)
  obtain ⟨b,z,hb',hz⟩ := finite_transfer R s Q D k (by positivity) (by positivity) hb H
  refine ⟨b,z,?_,?_⟩
  · intro j
    rw [mul_comm 17,pow_mul]
    convert hb' j using 1
    simp [D,Q]; ring
  · intro i
    rw [mul_comm 16,pow_mul]
    simpa [Q,D] using hz i

end Tensor.Fourier
end
end

/- ===== Loose ===== -/
section
open NumberField Real Fintype Filter
namespace Tensor.Bridge
variable {P : Type}
local notation "T" => TensorClass (𝓞 ℚ) P

def LooseRows {A J : Type} [Fintype J] (R : J → A → 𝓞 ℚ) (S : A → 𝓞 ℚ) (e : ℕ) : Prop :=
  ∃ (D : ℕ) (b : J → 𝓞 ℚ) (z : A → 𝓞 ℚ), 0 < D ∧
    ∀ i, ‖(D:𝓞 ℚ) * (S i - 2^e * z i) - ∑ j, b j * R j i‖ * (2:ℝ)^e < D

def LooseCompare (X Y : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ C : ℕ, c ≤ C ∧
  ∀ᶠ n : ℕ in atTop, ∀ ⦃W A : Type⦄ [Fintype A] (g : P → W) (τ : Partitions W A),
  Fintype.card A ≤ 2^(c*n) → ∀ S ∈ (TensorClass.push g (n • X)).images τ,
    ∃ (J : Type) (_ : Fintype J) (R : J → A → 𝓞 ℚ),
      (card J : ℝ) ≤ exp (ε * n) ∧
      (∀ j, R j ∈ (TensorClass.push g (n • Y)).images τ) ∧
      LooseRows R S (C*n)
end Tensor.Bridge
end

/- ===== Growth ===== -/
section
open Real Filter Topology
namespace Tensor.Forward

theorem poly_le {ε : ℝ} (he : 0 < ε) (b p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((b*n+1:ℕ):ℝ)^p ≤ Real.exp (ε * n) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt p (Real.one_lt_exp_iff.mpr he)).const_mul
    (((b:ℝ)+1)^p)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with n hn h1
  change ((b:ℝ)+1)^p * ((n:ℝ)^p / Real.exp ε ^ n) < 1 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, ← mul_pow] at hn
  rw [mul_comm ε,exp_nat_mul]
  apply le_trans _ hn.le
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  rw [add_mul, one_mul]
  exact add_le_add_right (by exact_mod_cast h1) _

theorem exp_lt_two (r : ℝ) (b : ℕ) :
    ∃ c : ℕ, b ≤ c ∧ ∀ C : ℕ, c ≤ C → ∀ n : ℕ, 0 < n →
      Real.exp (r * n) < (2:ℝ)^(C*n) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (r / log 2)
  refine ⟨b+m, Nat.le_add_right _ _, ?_⟩
  intro C hC n hn
  have h : r < C*log 2 := (div_lt_iff₀ h2).mp (hm.trans_le
    (Nat.cast_le.mpr (by omega)))
  rw [← exp_log (by norm_num : (0:ℝ)<2), ←exp_nat_mul,exp_lt_exp,Nat.cast_mul]
  linarith [mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr hn)]

end Tensor.Forward
end

/- ===== Interface ===== -/
section
open NumberField Real Fintype Filter
open scoped Pointwise
namespace Tensor.Bridge
variable {P : Type}
local notation "T" => TensorClass (𝓞 ℚ) P

def DyadicRows {A J : Type} [Fintype J] (R : J → A → 𝓞 ℚ) (S : A → 𝓞 ℚ) (e : ℕ) : Prop :=
  ∃ (b : J → 𝓞 ℚ) (z : A → 𝓞 ℚ), (∀ j, ‖b j‖ < (2:ℝ)^(17*e)) ∧
    ∀ i, ‖(2:𝓞 ℚ)^(16*e) * (S i - 2^e * z i) - ∑ j, b j * R j i‖ * (2:ℝ)^e < 2^(16*e)

def DyadicCompare (X Y : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ C : ℕ, c ≤ C ∧
  ∀ᶠ n : ℕ in atTop, ∀ ⦃W A : Type⦄ [Fintype A] (g : P → W) (τ : Partitions W A),
  Fintype.card A ≤ 2^(c*n) → ∀ S ∈ (TensorClass.push g (n • X)).images τ,
    ∃ (J : Type) (_ : Fintype J) (R : J → A → 𝓞 ℚ),
      (card J : ℝ) ≤ exp (ε * n) ∧
      (∀ j, R j ∈ (TensorClass.push g (n • Y)).images τ) ∧
      DyadicRows R S (C*n)

theorem norm_intEquiv (x : 𝓞 ℚ) :
    ‖x‖ = (↑|Rat.ringOfIntegersEquiv x| : ℝ) := by
  change house (algebraMap (𝓞 ℚ) ℚ x) = _
  rw [← Rat.ringOfIntegersEquiv_apply_coe,house_intCast]

theorem dyadic_of_test {A J : Type} [Fintype A] [Fintype J]
    (R : J → A → 𝓞 ℚ) (S : A → 𝓞 ℚ) (e : ℕ)
    (he : 1 ≤ e) (dim : Fintype.card A ≤ 2^e) (terms : Fintype.card J ≤ 2^e)
    (entries : ∀ j i, ‖R j i‖ ≤ (2:ℝ)^e)
    (test : ∀ u : A → 𝓞 ℚ, mass u ≤ (2:ℝ)^(13*e) →
      (∀ j, u ⬝ᵥ R j = 0) → u ⬝ᵥ S = 0) :
    DyadicRows R S e := by
  let f := Rat.ringOfIntegersEquiv
  have hR (j i) : |f (R j i)| ≤ 2^e := by
    have h := entries j i
    rw [norm_intEquiv] at h
    exact_mod_cast h
  have ht (u : A → ℤ) (hu : (∑ i, |u i|) ≤ 2^(13*e))
      (hz : ∀ j, u ⬝ᵥ (f ∘ R j) = 0) : u ⬝ᵥ (f ∘ S) = 0 := by
    have hm : mass (f.symm ∘ u) ≤ (2:ℝ)^(13*e) := by
      simp only [mass, Function.comp_apply, norm_intEquiv, show Rat.ringOfIntegersEquiv = f from rfl,
        RingEquiv.apply_symm_apply]
      exact_mod_cast hu
    have hz' (j) : (f.symm ∘ u) ⬝ᵥ R j = 0 := by
      apply f.injective
      simpa [dotProduct] using hz j
    simpa [dotProduct] using congrArg f (test _ hm hz')
  obtain ⟨b,z,hb,hz⟩  := Tensor.Fourier.dyadic (fun j => f ∘ R j) (f ∘ S) e he dim terms hR ht
  refine ⟨f.symm ∘ b, f.symm ∘ z, ?_, ?_⟩
  · intro j
    simp only [Function.comp_apply, norm_intEquiv, show Rat.ringOfIntegersEquiv = f from rfl,
      RingEquiv.apply_symm_apply]
    exact_mod_cast hb j
  · intro i
    simp only [Function.comp_apply, norm_intEquiv, show Rat.ringOfIntegersEquiv = f from rfl,
      map_sub, map_mul, map_pow, map_ofNat, map_sum, RingEquiv.apply_symm_apply]
    exact_mod_cast hz i

open TensorClass
theorem image_entry_bound {Y : T} {h : ℝ} (hY : Y.mass ≤ exp h) {n : ℕ}
    {W A : Type} [Fintype A] {g : P → W} {τ : Partitions W A}
    {R : A → 𝓞 ℚ} (hR : R ∈ (TensorClass.push g (n • Y)).images τ) (i : A) :
    ‖R i‖ ≤ exp (n*h) := by
  classical
  have hy : (n • Y).mass ≤ exp (n*h) := by
    clear hR
    induction n with
    | zero => simpa using (TensorClass.mass_zero_le (K := 𝓞 ℚ) (V := P))
    | succ n ih =>
      rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
      exact TensorClass.mass_add_le_exp ih hY
  have hg : (TensorClass.push g (n • Y)).mass ≤ exp (n*h) := by rw [TensorClass.mass_push]; exact hy
  let u : A → 𝓞 ℚ := Pi.single i 1
  have hu : mass u ≤ exp 0 := by
    have t (a : A) : ‖u a‖ = if a = i then 1 else 0 := by
      by_cases ha : a = i
      · subst a
        unfold u
        rw [Pi.single_eq_same,ite_eq_left rfl]
        change house ((1:𝓞 ℚ) : ℚ) = 1
        simpa using (NumberField.house_intCast (K:=ℚ) 1)
      · simp [u,ha]
    simp only [mass,t,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Real.exp_zero,le_refl]
  have eq : u ⬝ᵥ R = R i := by simp [dotProduct,u,Pi.single_apply,ite_mul]
  simpa [eq] using norm_dotProduct_le_exp hu hg hR

set_option maxHeartbeats 1500000 in
theorem dyadic_blocks {p : T × ℝ} {B : Set (T × ℝ)} (det : Detect p B)
    {k : ℕ} (hk : 0 < k) {τ : ℝ} (ht : 0 < τ) {Y : T}
    (dom : ∀ n : ℕ, ∀ q ∈ (k*n) • B,
      q.2 ≤ ((k*n:ℕ):ℝ) * (p.2 + τ) → q.1 ≤ n • Y) :
    DyadicCompare (k • p.1) Y := by
  classical
  intro ε he c
  let h := Real.log Y.mass
  have hY : Y.mass ≤ exp h := Real.le_exp_log _
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (max h ε / log 2)
  let C := c+m+1
  have cc : c ≤ C := by unfold C; omega
  have cp : 0 < C := by unfold C; omega
  have hC : max h ε ≤ C * log 2 := by
    exact (div_lt_iff₀ h2).mp hm |>.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show m ≤ C by unfold C; omega)) h2.le)
  let δ := min (ε / k) τ / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by positivity
  have d1 : 2*δ*k ≤ ε := (le_div_iff₀ hk0).mp (by unfold δ; linarith [min_le_left (ε / k) τ])
  have d2 : 2*δ ≤ τ := by unfold δ; linarith [min_le_right (ε / k) τ]
  let r := (13 : ℝ) * C * log 2
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨D,H⟩ := det δ hd r hr
  refine ⟨C,cc,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (D / δ)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hpos
  have hn0 : 0 < n := hpos
  have hn1 : (n:ℝ) ≤ ((k*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]; simpa using mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (α:=ℝ) n)
  have hD : D ≤ δ * ((k*n:ℕ):ℝ) := by
    have h1 := (div_lt_iff₀ hd).mp hN
    rw [mul_comm] at h1
    exact h1.le.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hn).trans hn1) hd.le)
  have cheap : ((k*n:ℕ):ℝ) * p.2 + (δ * ((k*n:ℕ):ℝ) + D) ≤ ((k*n:ℕ):ℝ) * (p.2 + τ) := by
    linarith [mul_le_mul_of_nonneg_right d2 (Nat.cast_nonneg (α:=ℝ) (k*n))]
  have few : δ * ((k*n:ℕ):ℝ) + D ≤ ε * n := by
    have h1 := mul_le_mul_of_nonneg_right d1 (Nat.cast_nonneg (α:=ℝ) n)
    rw [Nat.cast_mul] at hD ⊢
    linarith
  intro W A _ g t dim S hS
  have target : n • (k • p.1) = (k*n) • p.1 := by rw [smul_smul,Nat.mul_comm]
  rw [target] at hS
  obtain ⟨J,inst,q,R,hcard,hq,hR,test⟩ := H (k*n) g t S hS
  let I := { j : J // (q j).2 ≤ ((k*n:ℕ):ℝ) * p.2 + (δ * ((k*n:ℕ):ℝ) + D) }
  have bound : (card I : ℝ) ≤ exp (ε * n) := by
    exact (Nat.cast_le.mpr (card_subtype_le _)).trans (hcard.trans (exp_le_exp.mpr few))
  have valid (i : I) : R i.1 ∈ (TensorClass.push g (n • Y)).images t :=
    dom n (q i.1) (hq i.1) (i.2.trans cheap) g t (hR i.1)
  refine ⟨I,inferInstance,fun i => R i.1,bound,valid,?_⟩
  have poweq : (2:ℝ)^(C*n) = exp (n * (C * log 2)) := by
    rw [← exp_log (by norm_num : (0:ℝ)<2), ←exp_nat_mul,log_exp,Nat.cast_mul]
    ring_nf
  have terms : card I ≤ 2^(C*n) := by
    have aux : (card I : ℝ) ≤ (2:ℝ)^(C*n) := by
      rw [poweq]
      refine bound.trans (exp_le_exp.mpr ?_)
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left ((le_max_right h ε).trans hC) (by positivity)
    exact_mod_cast aux
  apply dyadic_of_test _ _ _ (Nat.mul_pos cp hn0) (dim.trans (Nat.pow_le_pow_right
    (by decide) (Nat.mul_le_mul_right n cc))) terms
  · intro i a
    rw [poweq]
    exact (image_entry_bound hY (valid i) a).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_max_left h ε).trans hC) (by positivity)))
  · intro u hu vanish
    apply test u
    · refine hu.trans ?_
      rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul,exp_le_exp]
      simp only [r,Nat.cast_mul,Nat.cast_ofNat]
      rw [show (13:ℝ) * (C * n) * log 2 = r*n by unfold r; ring]
      exact mul_le_mul_of_nonneg_left (by simpa using hn1) hr.le
    · exact fun j hj => vanish ⟨j,hj⟩

end Tensor.Bridge
end

/- ===== Reverse ===== -/
section
/-!
Fixed-block compression for real-tagged general products. Allocate occurrences
of each alternative as evenly as possible across the rows. Row lengths need
not agree. Their tag deviations from the average are uniformly bounded.
-/
open Finset Real NumberField
open scoped Pointwise
noncomputable section
namespace Tensor.Bridge
namespace Packing

variable {n k : ℕ}

def deal (c : ℕ) (i : Fin n) : ℕ := c/n + if i.val < c%n then 1 else 0

lemma deal_sum (hn : 0 < n) (c : ℕ) : ∑ i : Fin n, deal c i = c := by
  simp only [deal, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_boole, Fin.card_filter_val_lt, Nat.cast_id, min_eq_right (Nat.mod_lt c hn).le]
  exact Nat.div_add_mod c n

lemma deal_le (_hn : 0 < n) {c : ℕ} (hc : c ≤ k*n) (i : Fin n) : deal c i ≤ k := by
  have h := Nat.div_add_mod c n
  unfold deal
  split
  · by_contra! bad
    have h' := Nat.mul_le_mul_left n (show k ≤ c/n by omega)
    rw [mul_comm n k] at h'
    omega
  · simpa using (Nat.div_le_of_le_mul (hc.trans_eq (mul_comm _ _)))

lemma deal_error (hn : 0 < n) (c : ℕ) (i : Fin n) (y : ℝ) :
    (n:ℝ) * (deal c i * y) ≤ c*y + n * |y| := by
  have h := Nat.div_add_mod c n
  have h1 := Nat.mod_lt c hn
  have h2 : n * deal c i ≤ c + n ∧ c ≤ n * deal c i + n := by
    unfold deal
    split <;> simp only [mul_add, mul_one, mul_zero] <;> omega
  have e : |(n:ℝ)*deal c i - c| ≤ n := by
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast h2.1),
      sub_le_iff_le_add'.mpr (by exact_mod_cast h2.2)⟩
  have pr := (abs_le.mp (show |((n:ℝ)*deal c i - c) * y| ≤ n*|y| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right e (abs_nonneg _))).2
  linarith

variable {T : Type*} [AddCommMonoid T] {B : Set (T × ℝ)} [Fintype B] {x : ℝ}

def width (B : Set (T × ℝ)) [Fintype B] := ∑ b : B, |b.val.2|

def row (v : B → Fin (k+1)) : T × ℝ := ∑ b : B, (v b).val • b.val

lemma counts {q : T × ℝ} (h : q ∈ (k*n) • B) :
    ∃ c : B → ℕ, (∀ b, c b ≤ k*n) ∧ (∑ b : B, c b • b.val) = q := by
  classical
  obtain ⟨w,hw,rfl⟩ := Set.mem_nsmul_iff_sum.mp h
  let v (i) : B := ⟨w i,hw i⟩
  refine ⟨fun b => #{i | v i = b},fun b => ?_,?_⟩
  · exact (card_filter_le _ _).trans (by simp)
  · rw [← sum_fiberwise_of_maps_to (g := v) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_const]
    apply sum_congr rfl
    intro i hi
    exact congrArg Subtype.val (mem_filter.mp hi).2.symm

/-- Every cheap word splits into n rows. The same family of candidate rows works
for all n, and its cardinality grows only polynomially in k. -/
lemma split_rows (hn : 0 < n) {q : T × ℝ} (h : q ∈ (k*n) • B)
    (cheap : q.2 ≤ ((k*n:ℕ):ℝ) * x) :
    ∃ v : Fin n → B → Fin (k+1), (∑ i, row (v i)) = q ∧
      ∀ i, (row (v i)).2 ≤ k * x + width B := by
  obtain ⟨c,hc,rfl⟩ := counts h
  let v (i : Fin n) (b : B) : Fin (k+1) := ⟨deal (c b) i,Nat.lt_succ_of_le (deal_le hn (hc b) i)⟩
  refine ⟨v,?_,?_⟩
  · unfold row
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by simp only [v,← sum_smul,deal_sum hn]
  intro i
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  simp only [row, Prod.snd_sum, Prod.smul_snd,nsmul_eq_mul, v, width, Nat.cast_mul] at cheap ⊢
  rw [mul_add (n:ℝ), mul_sum, mul_sum]
  refine (sum_le_sum (fun b _ => deal_error hn (c b) i b.val.2)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add_left (cheap.trans_eq (by ring)) _

variable {f : T → ℝ} (nn : ∀ t, 0 ≤ f t) (unit : f 0 = 1) (mul : ∀ u v, f (u + v) = f u * f v)

include unit mul in
theorem powers (k : ℕ) (a : T) : f (k • a) = f a ^ k := by
  induction k with
  | zero => simp [unit]
  | succ k ih => rw [succ_nsmul,mul,ih,pow_succ]

include nn unit mul in
lemma row_bound (bd : ∀ b ∈ B, f b.1 ≤ exp b.2) (v : B → Fin (k+1)) :
    f (row v).1 ≤ exp (row v).2 := by
  have sumle (s : Finset B) :
      f (∑ b ∈ s, (v b).val • b.val.1) ≤ exp (∑ b ∈ s, (v b).val • b.val.2) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [unit]
    | insert b s h ih =>
      rw [sum_insert h,sum_insert h,mul,exp_add]
      apply mul_le_mul _ ih (nn _) (exp_pos _).le
      rw [powers unit mul,nsmul_eq_mul,exp_nat_mul]
      exact pow_le_pow_left₀ (nn _) (bd b b.property) _
  simpa only [row,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd] using sumle univ

variable [Preorder T] [AddLeftMono T]

include nn unit mul in
lemma compression (envelope : ∀ U : Finset T, ∃ Y, (∀ t ∈ U, t ≤ Y) ∧ f Y ≤ ∑ t ∈ U, f t)
    (bd : ∀ b ∈ B, f b.1 ≤ exp b.2) (k : ℕ) (x : ℝ) :
    ∃ Y, (∀ n : ℕ, ∀ q ∈ (k*n) • B, q.2 ≤ ((k*n:ℕ):ℝ)*x → q.1 ≤ n • Y) ∧
      f Y ≤ exp x ^ k * exp (width B + Fintype.card B * log (k+1)) := by
  classical
  let U := univ.filter (fun v : B → Fin (k+1) => (row v).2 ≤ k*x + width B)
  let V := U.image (fun v => (row v).1)
  obtain ⟨Y,upper,val⟩ := envelope V
  refine ⟨Y,?_,?_⟩
  · intro n q h cheap
    by_cases hn : n = 0
    · subst n
      simp only [mul_zero,zero_smul] at h
      rw [h,zero_smul]; exact le_rfl
    obtain ⟨v,rfl,hv⟩ := split_rows (Nat.pos_of_ne_zero hn) h cheap
    rw [Prod.fst_sum]
    simpa using sum_le_card_nsmul univ (fun i => (row (v i)).1) Y
      (fun i _ => upper _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hv i⟩)))
  · have cardV : #V ≤ (k+1) ^ Fintype.card B := by
      exact card_image_le.trans ((card_filter_le _ _).trans (by simp))
    have pointwise : ∀ t ∈ V, f t ≤ exp (k*x + width B) := by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact (row_bound nn unit mul bd v).trans
        (exp_le_exp.mpr (mem_filter.mp hv).2)
    calc
      _ ≤ #V • exp (k*x + width B) := val.trans (sum_le_card_nsmul _ _ _ pointwise)
      _ ≤ ((k+1)^Fintype.card B) • exp (k*x + width B) := by gcongr
      _ = _ := by
        simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,exp_add,exp_nat_mul,
          exp_log (Nat.cast_add_one_pos k)]
        ring

end Packing

section criterion

variable {T : Type*} [AddCommMonoid T] [Preorder T] [AddLeftMono T] {f : T → ℝ}

theorem Packing.weight_bound (nn : ∀ t, 0 ≤ f t) (unit : f 0 = 1) (mul : ∀ u v, f (u + v) = f u * f v)
    (envelope : ∀ U : Finset T, ∃ Y, (∀ t ∈ U, t ≤ Y) ∧ f Y ≤ ∑ t ∈ U, f t)
    {p : T × ℝ} {B : Set (T × ℝ)} (fin : B.Finite) (bd : ∀ b ∈ B, f b.1 ≤ exp b.2)
    (blocks : ∀ {k : ℕ}, 0 < k → ∀ {τ : ℝ}, 0 < τ → ∀ {Y : T},
      (∀ n : ℕ, ∀ q ∈ (k*n) • B, q.2 ≤ ((k*n:ℕ):ℝ) * (p.2 + τ) → q.1 ≤ n • Y) →
      f (k • p.1) ≤ f Y) : f p.1 ≤ exp p.2 := by
  classical
  let _ := fin.fintype
  apply Real.le_of_forall_lt_exp (exp_pos _).le
  intro x hx
  let τ := x - p.2
  have ht : 0 < τ := sub_pos.mpr (exp_lt_exp.mp hx)
  apply le_of_forall_pow_le_pow_mul_exp (c := width B) (d := Fintype.card B) (exp_pos _).le
  intro k hk
  obtain ⟨Y,dom,cost⟩ := compression nn unit mul envelope bd k x
  rw [← powers unit mul]
  apply le_trans _ cost
  apply blocks hk ht
  simpa [τ] using dom

end criterion

variable {P : Type}
local notation "T" => TensorClass (𝓞 ℚ) P

/-- A single comparison against a fixed object suffices to test weighted,
heterogeneous alternatives. The block witness is independent of the word. -/
theorem reverse {f : T → ℝ}
    (nn : ∀ t, 0 ≤ f t) (unit : f 0 = 1) (mul : ∀ u v, f (u + v) = f u * f v)
    (envelope : ∀ U : Finset T, ∃ Y, (∀ t ∈ U, t ≤ Y) ∧ f Y ≤ ∑ t ∈ U, f t)
    (blocks : ∀ {p : T × ℝ} {B : Set (T × ℝ)}, Detect p B →
      ∀ {k : ℕ}, 0 < k → ∀ {τ : ℝ}, 0 < τ → ∀ {Y : T},
      (∀ n : ℕ, ∀ q ∈ (k*n) • B, q.2 ≤ ((k*n:ℕ):ℝ) * (p.2 + τ) → q.1 ≤ n • Y) →
      f (k • p.1) ≤ f Y) : BoundedMonotone f := by
  refine ⟨nn,?_⟩
  intro p B fin det bd
  exact Packing.weight_bound nn unit mul envelope fin bd (blocks det)

open TensorClass Partitions
namespace Packing

variable {K P Ω ι : Type} [CommRing K] [Fintype P] [Nonempty P] [Fintype Ω] [Fintype ι]

theorem le_block (κ : Partitions P Ω) (μ : ι → Ω → K) (i : ι) :
    classOf κ (μ i) ≤ classOf (κ.prod ⊥) (fun s : Ω × ι => μ s.2 s.1) := by
  apply IsSimulatedBy.classOf_le
  apply IsSimulatedBy.of_injective (h := fun s => (s,i)) (fun _ _ h => congrArg Prod.fst h)
  · exact fun _ _ => rfl
  · intro t _ ht
    obtain ⟨_,⟨s,hs,rfl⟩,hs'⟩ := ht (Classical.arbitrary P)
    have h : t.2 = i := hs'.2
    exact ⟨t.1,Prod.ext rfl h.symm⟩
  · exact fun _ _ _ _ _ e => e.1

variable {f : TensorClass K P → ℝ}

theorem two_envelope (mono : Monotone f)
    (sums : ∀ (ι Ω : Type) [Fintype ι] [Nonempty ι] [Fintype Ω]
      (κ : Partitions P Ω) (μ : ι → Ω → K),
      f (classOf (κ.prod ⊥) (fun s : Ω × ι => μ s.2 s.1)) = ∑ i, f (classOf κ (μ i)))
    (X Y : TensorClass K P) : ∃ Z, X ≤ Z ∧ Y ≤ Z ∧ f Z = f X + f Y := by
  obtain ⟨x,rfl⟩ := X.exists_classOf_eq
  obtain ⟨y,rfl⟩ := Y.exists_classOf_eq
  let κ : Partitions P (x.Ω ⊕ y.Ω) := fun v =>
    Setoid.ker (Sum.map (Quotient.mk (x.partitions v)) (Quotient.mk (y.partitions v)))
  let μ (b : Bool) : x.Ω ⊕ y.Ω → K :=
    if b then Sum.elim x.weight (fun _ => 0) else Sum.elim (fun _ => 0) y.weight
  have X' : IsSimulatedBy x.partitions x.weight κ (μ true) ∧
      IsSimulatedBy κ (μ true) x.partitions x.weight := by
    apply IsSimulatedBy.and_of_injective (f := Sum.inl) Sum.inl_injective
    · rintro (s | t) h
      · exact ⟨s,rfl⟩
      · simp [μ] at h
    · exact fun _ => rfl
    · intro v s t _ _
      simp only [κ,Setoid.ker_def,Sum.map_inl,Sum.inl.injEq,Quotient.eq]
  have Y' : IsSimulatedBy y.partitions y.weight κ (μ false) ∧
      IsSimulatedBy κ (μ false) y.partitions y.weight := by
    apply IsSimulatedBy.and_of_injective (f := Sum.inr) Sum.inr_injective
    · rintro (s | t) h
      · simp [μ] at h
      · exact ⟨t,rfl⟩
    · exact fun _ => rfl
    · intro v s t _ _
      simp only [κ,Setoid.ker_def,Sum.map_inr,Sum.inr.injEq,Quotient.eq]
  refine ⟨_,X'.1.classOf_le.trans (le_block κ μ true),Y'.1.classOf_le.trans (le_block κ μ false),?_⟩
  rw [sums,Fintype.sum_bool]
  exact congrArg₂ (· + ·) (le_antisymm (mono X'.2.classOf_le) (mono X'.1.classOf_le))
    (le_antisymm (mono Y'.2.classOf_le) (mono Y'.1.classOf_le))

theorem envelope_of_sums (mono : Monotone f) (zero : f (scalar 0) = 0)
    (sums : ∀ (ι Ω : Type) [Fintype ι] [Nonempty ι] [Fintype Ω]
      (κ : Partitions P Ω) (μ : ι → Ω → K),
      f (classOf (κ.prod ⊥) (fun s : Ω × ι => μ s.2 s.1)) = ∑ i, f (classOf κ (μ i)))
    (U : Finset (TensorClass K P)) : ∃ Y, (∀ t ∈ U, t ≤ Y) ∧ f Y ≤ ∑ t ∈ U, f t := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨scalar 0,by simp,by simp [zero]⟩
  | @insert X U h ih =>
    obtain ⟨Y,dom,cost⟩ := ih
    obtain ⟨Z,hX,hY,eq⟩ := two_envelope mono sums X Y
    refine ⟨Z,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact hX
      · exact (dom t ht).trans hY
    · rw [eq,sum_insert h]
      exact add_le_add_right cost _

end Packing
end Tensor.Bridge
end
end

/- ===== Core ===== -/
section
/-!
From dyadic image comparisons back to tensor functionals.

The relation in the spectral point definition is a parameter. The theorem
works for any relation between the unit-precision loose comparison and the
fixed-height dyadic comparison. No weighted tests occur in ModularPoint.
-/
open NumberField Real Filter
namespace Tensor.Bridge
open TensorClass Partitions
variable {P : Type}
local notation "T" => TensorClass (𝓞 ℚ) P

theorem dyadic_implies_loose {X Y : T} (h : DyadicCompare X Y) : LooseCompare X Y := by
  intro ε he c
  obtain ⟨C,hC,H⟩ := h ε he c
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n hn
  intro W A _ g τ dim S hS
  obtain ⟨J,inst,R,hcard,valid,b,z,_,low⟩ := hn g τ dim S hS
  refine ⟨J,inst,R,hcard,valid,2^(16*(C*n)),b,z,by positivity,?_⟩
  simpa using low

section Spectrum
variable [Fintype P] [Nonempty P]

/-- Normalized spectral axioms in sample coordinates. The order used is
simulation by 0–1 maps after every merging. -/
structure ModularPoint (M : T → T → Prop) (f : T → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ f t
  unit : f 0 = 1
  zero : f (scalar 0) = 0
  mul : ∀ X Y, f (X + Y) = f X * f Y
  binary : f (ghz Bool) = 2
  mono : Monotone f
  sums : ∀ (ι Ω : Type) [Fintype ι] [Nonempty ι] [Fintype Ω]
    (κ : Partitions P Ω) (μ : ι → Ω → 𝓞 ℚ),
    f (classOf (κ.prod ⊥) (fun s : Ω × ι => μ s.2 s.1)) = ∑ i, f (classOf κ (μ i))
  respects : ∀ X Y, M X Y → f X ≤ f Y

/-- The direction from modular evaluations uses Fourier approximation and
a family of block witnesses with polynomial overhead. -/
theorem detector_of_modular {M : T → T → Prop}
    (lower : ∀ {X Y}, DyadicCompare X Y → M X Y) {f : T → ℝ} (h : ModularPoint M f) :
    DetectorPoint f := by
  have tests : BoundedMonotone f :=
    reverse h.nonneg h.unit h.mul (Packing.envelope_of_sums h.mono h.zero h.sums)
      (fun {_} {_} det {_} hk {_} ht {_} dom => h.respects _ _ (lower (dyadic_blocks det hk ht dom)))
  let F : Functional (𝓞 ℚ) P :=
    { toFun := f
      map_zero_eq_one' := h.unit
      map_add_eq_mul' := h.mul
      isAsympMonotone' := (comparison_iff f).mpr tests }
  exact ⟨h.unit,h.mul,h.binary,tests,fun X Y hXY => image_monotone hXY F,h.sums⟩

theorem modular_iff {M : T → T → Prop}
    (lower : ∀ {X Y}, DyadicCompare X Y → M X Y)
    (upper : ∀ {X Y}, M X Y → LooseCompare X Y)
    (sound : ∀ X Y, LooseCompare X Y → ∀ F : Functional (𝓞 ℚ) P, F X ≤ F Y)
    (f : T → ℝ) : ModularPoint M f ↔ DetectorPoint f := by
  refine ⟨detector_of_modular lower,?_⟩
  intro hf
  obtain ⟨G,_,eq⟩ := (point_iff f).mp hf
  refine ⟨hf.tests.1,hf.unit,?_,hf.mul,hf.binary,?_,hf.sums,?_⟩
  · rw [← eq]
    exact le_antisymm (by simpa using G.apply_scalar_le 0) (G.nonneg _)
  · intro X Y h
    rw [← eq,← eq]
    exact G.isAsympMonotone.monotone h
  · intro X Y h
    rw [← eq,← eq]
    exact sound X Y (upper h) G

end Spectrum

/-- Every sufficiently accurate image certificate has a replacement with
uniformly bounded dyadic coefficients and common denominator. The new row
uses the same images. -/
theorem height_reduce {A J : Type} [Fintype J] [Fintype A]
    {R : J → A → 𝓞 ℚ} {S : A → 𝓞 ℚ} {e b : ℕ}
    (he : 1 ≤ e) (high : 14*e < b)
    (dim : Fintype.card A ≤ 2^e) (terms : Fintype.card J ≤ 2^e)
    (entries : ∀ j i, ‖R j i‖ ≤ (2:ℝ)^e) (size : ∀ i, ‖S i‖ ≤ (2:ℝ)^e)
    (loose : LooseRows R S b) : DyadicRows R S e := by
  obtain ⟨D,w,z,hD,h⟩ := loose
  apply dyadic_of_test R S e he dim terms entries
  intro u hu hz
  have up : (2:ℝ)^(13*e) < (2:ℝ)^b := pow_lt_pow_right₀ (by norm_num) (by omega)
  apply two_errors u S z R w (2^b) D ((2:ℝ)^e) (D / (2:ℝ)^b) hD size _ _ _ hz
  · intro i
    rw [le_div_iff₀ (by positivity)]
    simpa using (h i).le
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity), mul_comm (mass u)]
    exact mul_lt_mul_of_pos_left (hu.trans_lt up) (by positivity)

/-- Asymptotically the two approximations define the same relation. Choose
a fresh rate that bounds both entry sizes, then ask the loose comparison
for more than fourteen times that rate. -/
theorem loose_implies_dyadic {X Y : T} (h : LooseCompare X Y) : DyadicCompare X Y := by
  intro ε he c
  let t := max (log X.mass) (max (log Y.mass) ε)
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (t / log 2)
  let C := c+m+1
  have hc : c ≤ C := by unfold C; omega
  have cp : 0 < C := by unfold C; omega
  have hC : t ≤ C * log 2 := by
    exact (div_lt_iff₀ h2).mp hm |>.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show m ≤ C by unfold C; omega)) h2.le)
  obtain ⟨L,hL,H⟩ := h ε he (14*C+1)
  refine ⟨C,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hn hp
  intro W A _ g τ dim S hS
  have hnc : Fintype.card A ≤ 2^(C*n) :=
    dim.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n hc))
  have hunt : C*n ≤ (14*C+1)*n := Nat.mul_le_mul_right n (by omega)
  have hnl : Fintype.card A ≤ 2^((14*C+1)*n) := hnc.trans (Nat.pow_le_pow_right (by decide) hunt)
  obtain ⟨J,inst,R,hcard,valid,row⟩ := hn g τ hnl S hS
  refine ⟨J,inst,R,hcard,valid,?_⟩
  have bound : exp (n*t) ≤ (2:ℝ)^(C*n) := by
    rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul,exp_le_exp,Nat.cast_mul]
    convert mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α:=ℝ) n) using 1
    ring
  have hx : X.mass ≤ exp t := (Real.le_exp_log _).trans (exp_le_exp.mpr (le_max_left _ _))
  have hy : Y.mass ≤ exp t := (Real.le_exp_log _).trans (exp_le_exp.mpr
    ((le_max_left _ _).trans (le_max_right _ _)))
  have hj : Fintype.card J ≤ 2^(C*n) := by
    have hε : ε ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have h' := hcard.trans ((exp_le_exp.mpr (show ε*n ≤ n*t by rw [mul_comm ε]; gcongr)).trans bound)
    exact_mod_cast h'
  have high : 14*(C*n) < L*n := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hL hp
  exact height_reduce (Nat.mul_pos cp hp) high hnc hj
    (fun j i => (image_entry_bound hy (valid j) i).trans bound)
    (fun i => (image_entry_bound hx hS i).trans bound) row

theorem loose_iff_dyadic {X Y : T} : LooseCompare X Y ↔ DyadicCompare X Y :=
  ⟨loose_implies_dyadic,dyadic_implies_loose⟩

end Tensor.Bridge
end

/- ===== Forward ===== -/
section
open Real NumberField Finset
open scoped Pointwise
namespace Tensor.Forward
open TensorClass Partitions
noncomputable section

local notation "Z" => (𝓞 ℚ)
variable {P W A B Ω : Type}

lemma has_bits (h : ℕ) (n : ℕ) (lt : n < 2^h) :
    ∃ b : Fin h → Bool, (∑ i, if b i then (2:ℕ)^i.val else 0) = n := by
  induction h generalizing n with
  | zero => exact ⟨Fin.elim0, by simp; omega⟩
  | succ h ih =>
    rw [pow_succ] at lt
    by_cases hn : n < 2^h
    · obtain ⟨b,hb⟩ := ih n hn
      refine ⟨Fin.snoc b false, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simpa using hb
    · obtain ⟨b,hb⟩ := ih (n-2^h) (by omega)
      refine ⟨Fin.snoc b true, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [hb, Nat.sub_add_cancel (le_of_not_gt hn)]

open Classical in
def bits (h n : ℕ) (i : Fin h) : Bool :=
  if hn : n < 2^h then (has_bits h n hn).choose i else false

lemma bits_sum (h n : ℕ) (lt : n < 2^h) :
    (∑ i, if bits h n i then (2:Z)^i.val else 0) = n := by
  have hx := congrArg (Nat.cast : ℕ → Z) (has_bits h n lt).choose_spec
  simpa [bits, lt, apply_ite (Nat.cast : ℕ → Z)] using hx

open Classical in
def boxTest (κ : Partitions W Ω) (E : Set Ω) (w : W) (s : Ω) : Prop :=
  ∃ t ∈ E, κ w s t

lemma knows {κ : Partitions W Ω} {E : Set Ω} {w : W} {s t : Ω} (h : κ w s t) :
    boxTest κ E w s ↔ boxTest κ E w t := by
  exact ⟨fun ⟨u,hu,e⟩ => ⟨u,hu,(κ w).trans ((κ w).symm h) e⟩,
    fun ⟨u,hu,e⟩ => ⟨u,hu,(κ w).trans h e⟩⟩
lemma boxTest_iff {κ : Partitions W Ω} {E : Set Ω} (h : κ.IsBox E) (s : Ω) :
    s ∈ E ↔ ∀ w, boxTest κ E w s :=
  ⟨fun hs => subset_boxHull hs, h s⟩

open Classical
variable {ι : Type} [Fintype ι]
@[instance_reducible] def proj (ι Ω : Type) : Partitions ι (ι → Ω) := fun i => Setoid.ker (· i)

def repr (κ : Partitions ι Ω) (s : Ω) (i : ι) : Ω := (Quotient.mk (κ i) s).out
omit [Fintype ι] in
lemma repr_eq {κ : Partitions ι Ω} {s t : Ω} {i : ι} (h : κ i s t) :
    repr κ s i = repr κ t i := congrArg Quotient.out (Quotient.sound h)
omit [Fintype ι] in
lemma repr_rel (κ : Partitions ι Ω) (s : Ω) (i : ι) :
    κ i (repr κ s i) s := Quotient.exact (Quotient.out_eq _)

variable [Fintype Ω]
def canonical (κ : Partitions ι Ω) (μ : Ω → Z) (b : ι → Ω) : Z :=
  ∑ s with repr κ s = b, μ s

lemma canonical_mem (κ : Partitions ι Ω) (μ : Ω → Z) :
    canonical κ μ ∈ (classOf κ μ).images (proj ι Ω) := by
  refine ⟨{x | repr κ x.2 = x.1}, ?_, by ext a; simp [canonical]⟩
  intro x hx
  apply funext
  intro i
  obtain ⟨t,ht,hxt⟩ := hx i
  change repr κ t.2 = t.1 at ht
  exact (repr_eq hxt.2).trans ((congrFun ht i).trans hxt.1.symm)

variable (τ : Partitions ι A)
def post (m : ι → A → Ω → Prop) (U : (ι → Ω) → Z) (a : A) :=
  ∑ b with ∀ i, m i a (b i), U b

def Visible (τ : Partitions ι A) (m : ι → A → Ω → Prop) : Prop :=
  ∀ i a b, τ i a b → ∀ s, m i a s ↔ m i b s

lemma post_rep (κ : Partitions ι Ω) (μ : Ω → Z) {S : A → Z}
    (h : S ∈ (classOf κ μ).images τ) :
    ∃ m : ι → A → Ω → Prop, Visible τ m ∧ S = post m (canonical κ μ) := by
  obtain ⟨E,he,rfl⟩ := h
  let m (i : ι) (a : A) (s : Ω) := boxTest (τ.prod κ) E i (a,s)
  refine ⟨m,fun i a b hab s => knows ⟨hab,(κ i).refl s⟩,?_⟩
  funext a
  have test (s : Ω) : (a,s) ∈ E ↔ ∀ i, m i a (repr κ s i) := by
    rw [boxTest_iff he]
    exact forall_congr' fun i => (knows (κ:=τ.prod κ) (E:=E) (w:=i) (s:=(a,repr κ s i)) (t:=(a,s)) ⟨(τ i).refl a,repr_rel κ s i⟩).symm
  unfold post canonical
  rw [sum_fiberwise_eq_sum_filter]
  simp [test]

variable {Θ : Type} [Fintype Θ]

lemma expand_post {κ : Partitions ι Θ} {μ : Θ → Z} {m : ι → A → Ω → Prop}
    (hm : Visible τ m) (h : ℕ) (big : Fintype.card Ω < 2^h) {V : (ι → Ω) → Z}
    (mem : V ∈ (classOf κ μ).images (proj ι Ω)) :
    ∃ R : (ι → Fin h) → A → Z, (∀ d, R d ∈ (classOf κ μ).images τ) ∧
      ∀ a, post m V a = ∑ d : ι → Fin h, (∏ i, (2:Z)^(d i).val) * R d a := by
  obtain ⟨E,hE,rfl⟩ := mem
  let T (i : ι) (o : Ω) (s : Θ) := ∃ t ∈ E, t.1 i = o ∧ κ i s t.2
  let C (i : ι) (a : A) (s : Θ) := #{o | m i a o ∧ T i o s}
  have test (b : ι → Ω) (s : Θ) : (b,s) ∈ E ↔ ∀ i, T i (b i) s := by
    rw [boxTest_iff hE]
    exact forall_congr' fun i => exists_congr fun t => and_congr_right fun _ =>
      and_congr_left' (show b i = t.1 i ↔ t.1 i = b i from eq_comm)
  let G (d : ι → Fin h) := {t : A × Θ | ∀ i, bits h (C i t.1 t.2) (d i)}
  have box (d : ι → Fin h) : (τ.prod κ).IsBox (G d) := by
    intro x hx i
    obtain ⟨t,ht,hxt⟩ := hx i
    have e : C i x.1 x.2 = C i t.1 t.2 := by
      unfold C
      congr 1
      apply filter_congr
      intro o _
      rw [hm i _ _ hxt.1]
      exact and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ =>
        and_congr_right fun _ => ⟨fun f => (κ i).trans ((κ i).symm hxt.2) f,
          fun f => (κ i).trans hxt.2 f⟩
    change bits h (C i x.1 x.2) (d i) = true
    rw [e]
    exact ht i
  refine ⟨fun d => fibreSum (G d) μ, fun d => ⟨G d,box d,rfl⟩,?_⟩
  intro a
  have lhs (s : Θ) : (∑ b : ι → Ω, if ∀ i, m i a (b i) then
      (if (b,s) ∈ E then μ s else 0) else 0) = (∏ i, (C i a s : Z)) * μ s := by
    unfold C
    simp only [← sum_boole]
    rw [Fintype.prod_sum,sum_mul]
    simp only [Fintype.prod_boole]
    simp [test,ite_and,forall_and,ite_mul]
  have rhs (s : Θ) : (∏ i, (C i a s : Z)) * μ s = ∑ d : ι → Fin h,
      (∏ i, (2:Z)^(d i).val) * (if (a,s) ∈ G d then μ s else 0) := by
    have b (i : ι) := bits_sum h (C i a s) ((card_filter_le ..).trans_lt big)
    simp_rw [← b]
    rw [Fintype.prod_sum,sum_mul]
    apply sum_congr rfl
    intro d _
    by_cases hmem : (a,s) ∈ G d
    · rw [ite_eq_left hmem,prod_ite_of_true (fun i _ => hmem i)]
    · rw [ite_eq_right hmem,mul_zero]
      simp only [G,Set.mem_ofPred_eq,not_forall] at hmem
      obtain ⟨i,hi⟩ := hmem
      rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_right hi]),zero_mul]
  change (∑ b with ∀ i, m i a (b i), ∑ s with (b,s) ∈ E, μ s) = _
  simp only [fibreSum_apply, sum_filter, ite_sum_zero, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (ι → Fin h)))]
  apply sum_congr rfl
  intro s _
  simpa using! (lhs s).trans (rhs s)

@[instance_reducible] def Active (g : P → W) (τ : Partitions W A)  : Partitions (Set.range g) A := fun w => τ w.val

omit [Fintype Ω] in
lemma active_push {g : P → W} {κ : Partitions P Ω} {w : Set.range g} {s t : Ω} :
    (κ.push (Set.rangeFactorization g)) w s t ↔ κ.push g w.val s t := by
  simp [push_apply, Set.rangeFactorization, Subtype.ext_iff]

def onMask (E : Set A) (M : A → Z) : A → Z := fun a => if a ∈ E then M a else 0

def outside (g : P → W) (τ : Partitions W A) (E : Set A) : Prop :=
  ∀ a, (∀ w ∉ Set.range g, ∃ b ∈ E, τ w a b) → a ∈ E

lemma cut {g : P → W} {τ : Partitions W A} {S : A → Z}
    (X : TensorClass Z P) (hx : S ∈ (TensorClass.push g X).images τ) :
    ∃ (E : Set A) (T : A → Z), outside g τ E ∧
      T ∈ (TensorClass.push (Set.rangeFactorization g) X).images (Active g τ) ∧
      S = onMask E T := by
  obtain ⟨M,rfl⟩ := X.exists_classOf_eq
  obtain ⟨G,hG,rfl⟩ := hx
  let H := τ.prod (M.partitions.push g)
  let E := {a | ∀ w ∉ Set.range g, ∃ t ∈ G, τ w a t.1}
  let V := {t | ∀ w : Set.range g, boxTest H G w.val t}
  have ok : outside g τ E := by
    intro a h w hw
    obtain ⟨b,hb,e⟩ := h w hw
    obtain ⟨u,hu,e'⟩ := hb w hw
    exact ⟨u,hu,(τ w).trans e e'⟩
  have box : ((Active g τ).prod (M.partitions.push (Set.rangeFactorization g))).IsBox V := by
    intro x h i
    obtain ⟨t,ht,e⟩ := h i
    exact (knows (κ:=H) (E:=G) (w:=i.val) (s:=x) (t:=t) ⟨e.1,active_push.mp e.2⟩).mpr (ht i)
  have test (a : A) (s : M.Ω) : (a,s) ∈ G ↔ a ∈ E ∧ (a,s) ∈ V := by
    rw [boxTest_iff hG]
    refine ⟨fun h => ⟨fun w _ => (h w).imp fun t ht => ⟨ht.1,ht.2.1⟩, fun i => h i.val⟩,?_⟩
    rintro ⟨e,v⟩ w
    by_cases hw : w ∈ Set.range g
    · exact v ⟨w,hw⟩
    · obtain ⟨t,ht,f⟩ := e w hw
      exact ⟨t,ht,f,push_apply.mpr fun i hi => (hw ⟨i,hi⟩).elim⟩
  refine ⟨E,fibreSum V M.weight,ok,⟨V,box,rfl⟩,?_⟩
  funext a
  by_cases ha : a ∈ E <;> simp [onMask,ha,test,sum_filter]

lemma extend {g : P → W} {τ : Partitions W A} {T : A → Z}
    {Y : TensorClass Z P} {E : Set A} (ok : outside g τ E)
    (ht : T ∈ (TensorClass.push (Set.rangeFactorization g) Y).images (Active g τ)) :
    onMask E T ∈ (TensorClass.push g Y).images τ := by
  obtain ⟨M,rfl⟩ := Y.exists_classOf_eq
  obtain ⟨V,hV,rfl⟩ := ht
  let G := {t : A × M.Ω | t.1 ∈ E ∧ t ∈ V}
  refine ⟨G,?_,?_⟩
  · intro t h
    constructor
    · apply ok
      intro w _
      obtain ⟨u,hu,e⟩ := h w
      exact ⟨u.1,hu.1,e.1⟩
    · apply hV
      intro w
      obtain ⟨u,hu,e⟩ := h w.val
      exact ⟨u,hu.2,e.1,active_push.mpr e.2⟩
  · funext a
    by_cases ha : a ∈ E <;> simp [onMask,ha,G,sum_filter]

def Detects {U : Type} (X Y : TensorClass Z U) (r d : ℝ) :=
  ∀ ⦃A : Type⦄ [Fintype A] (τ : Partitions U A), ∀ S ∈ X.images τ,
    ∃ (J : Type) (_ : Fintype J) (R : J → A → Z),
      (Fintype.card J : ℝ) ≤ d ∧ (∀ j, R j ∈ Y.images τ) ∧
      ∀ u : A → Z, mass u ≤ r → (∀ j, u ⬝ᵥ R j = 0) → u ⬝ᵥ S = 0

lemma lift_detects {g : P → W} {X Y : TensorClass Z P} {r d : ℝ}
    (h : Detects (TensorClass.push (Set.rangeFactorization g) X)
      (TensorClass.push (Set.rangeFactorization g) Y) r d) :
    Detects (TensorClass.push g X) (TensorClass.push g Y) r d := by
  intro A _ τ S hS
  obtain ⟨E,T,ok,hT,rfl⟩ := cut X hS
  obtain ⟨J,inst,R,card,mem,det⟩ := h _ _ hT
  refine ⟨J,inst,fun j => onMask E (R j),card,fun j => extend ok (mem j),?_⟩
  intro u hu hv
  have eq (v : A → Z) : u ⬝ᵥ onMask E v = onMask E u ⬝ᵥ v := by
    simp [dotProduct,onMask,ite_mul,mul_ite]
  rw [eq]
  apply det
  · apply le_trans _ hu
    exact sum_le_sum fun i _ => by
      by_cases hi : i ∈ E
      · simp only [onMask, hi, ite_true, le_refl]
      · simp only [onMask, hi, ite_false, norm_zero]
        exact norm_nonneg _
  · exact fun j => (eq _).symm.trans (hv j)

def pull {m : ι → A → Ω → Prop} [Fintype A] (u : A → Z) (b : ι → Ω) : Z :=
  ∑ a with ∀ i, m i a (b i), u a

variable [Fintype A]

theorem pull_bound (m : ι → A → Ω → Prop) (u : A → Z) :
    mass (pull (m:=m) u) ≤ Fintype.card (ι → Ω) * mass u := by
  calc
    _ ≤ ∑ _b : ι → Ω, mass u := by
      apply sum_le_sum
      intro b _
      unfold pull
      exact (norm_sum_le ..).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => norm_nonneg _))
    _ = _ := by simp

theorem pull_eval (m : ι → A → Ω → Prop) (u : A → Z) (v : (ι → Ω) → Z) :
    pull (m:=m) u ⬝ᵥ v = u ⬝ᵥ post m v := by
  simp only [post,pull,dotProduct,sum_mul,mul_sum,sum_filter]
  simp only [ite_mul,mul_ite,mul_zero,zero_mul]
  rw [sum_comm]

omit [Fintype A] in
theorem image_bound {M : ℝ} {κ : Partitions ι Ω} {μ : Ω → Z} (hm : mass μ ≤ M)
    {S : A → Z} (h : S ∈ (classOf κ μ).images τ) (a : A) : ‖S a‖ ≤ M := by
  obtain ⟨E,_,rfl⟩ := h
  simp only [fibreSum_apply]
  apply le_trans _ hm
  exact (norm_sum_le ..).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => norm_nonneg _))

open Tensor.Bridge Filter
lemma loose_detection {J : Type} [Fintype J] (V : J → A → Z)
    (S : A → Z) (e : ℕ) (h : LooseRows V S e)
    (u : A → Z) (M : ℝ) (hm : 1 ≤ M) (hs : ∀ i, ‖S i‖ ≤ M)
    (hu : mass u * M < (2:ℝ)^e) (hv : ∀ j, u ⬝ᵥ V j = 0) : u ⬝ᵥ S = 0 := by
  obtain ⟨D,b,z,hd,low⟩ := h
  refine two_errors u S z V b (2^e) D M (D / (2:ℝ)^e) hd hs ?_ ?_ ?_ hv
  · intro i
    push_cast
    exact (le_div_iff₀ (by positivity)).mpr (low i).le
  · push_cast
    exact hu
  · have lt : mass u < (2:ℝ)^e := (le_mul_of_one_le_right mass_nonneg hm).trans_lt hu
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [mul_comm (D:ℝ)]
    exact mul_lt_mul_of_pos_right lt (by positivity)

theorem detect_by_canonical {J : Type} [Fintype J] (e h : ℕ) (r M d : ℝ)
    (κ : Partitions ι Ω) (μ : Ω → Z) (Y : TensorClass Z ι) (V : J → (ι → Ω) → Z)
    (himg : ∀ j, V j ∈ Y.images (proj ι Ω)) (hrow : LooseRows V (canonical κ μ) e)
    (hM : 1 ≤ M) (hμ : mass μ ≤ M)
    (hcard : (Fintype.card J : ℝ) * (h:ℝ)^Fintype.card ι ≤ d)
    (big : Fintype.card Ω < 2^h)
    (small : Fintype.card (ι → Ω) * r * M < (2:ℝ)^e) :
    Detects (classOf κ μ) Y r d := by
  intro A _ τ S hs
  obtain ⟨m,hm,rfl⟩ := post_rep τ κ μ hs
  obtain ⟨T,rfl⟩ := Y.exists_classOf_eq
  choose R mem eq using fun j => expand_post τ hm h big (himg j)
  refine ⟨J × (ι → Fin h),inferInstance,fun t => R t.1 t.2,?_,fun t => mem _ _,?_⟩
  · simpa [Fintype.card_fun] using hcard
  intro u hu hv
  rw [← pull_eval]
  apply loose_detection V (canonical κ μ) e hrow _ M hM
    (image_bound (proj ι Ω) hμ (canonical_mem κ μ))
  · have h' := (pull_bound m u).trans
      (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h' (by linarith)).trans_lt small
  intro j
  rw [pull_eval]
  have g : post m (V j) = ∑ d : ι → Fin h, (∏ i, (2:Z)^(d i).val) • R j d := by
    funext a
    simpa [sum_apply] using eq j a
  rw [g,dotProduct_sum]
  apply sum_eq_zero
  intro z _
  rw [dotProduct_smul,show u ⬝ᵥ R j z = 0 from hv (j,z),smul_zero]

local notation "T" => TensorClass Z P
open scoped Pointwise

def EventuallyDetect (X Y : T) :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
    ∀ ⦃W : Type⦄ (g : P → W),
      Detects (TensorClass.push g (n • X)) (TensorClass.push g (n • Y))
        (exp (r*n)) (exp (ε*n))

theorem monotone_of_eventually {X Y : T} (H : EventuallyDetect X Y)
    (F : Functional Z P) : F X ≤ F Y := by
  apply Real.le_of_forall_lt_exp (F.nonneg Y)
  intro b hb
  let B : Set (T × ℝ) := {(Y,b),(X,F X)}
  apply ((comparison_iff F).mp F.isAsympMonotone).2 (X,b) B (by simp [B])
  · intro ε he r hr
    obtain ⟨N,f⟩ := eventually_atTop.mp (H ε he r hr)
    let D := (N:ℝ)*|F X-b|
    have d0 : 0 ≤ D := by unfold D; positivity
    refine ⟨D,?_⟩
    intro k W A _ g τ S hS
    by_cases hk : N ≤ k
    · obtain ⟨J,inst,R,len,mem,h⟩ := f k hk g τ _ hS
      refine ⟨J,inst,fun _ => k • (Y,b),R,len.trans (exp_le_exp.mpr (le_add_of_nonneg_right d0)),
        fun _ => ?_,mem,?_⟩
      · exact Set.nsmul_subset_nsmul_left (show {(Y,b)} ⊆ B by simp [B]) (by simp)
      · intro u hm hv
        apply h u hm
        intro j
        apply hv j
        simp only [Prod.smul_snd,nsmul_eq_mul]
        exact le_add_of_nonneg_right (by positivity)
    · refine ⟨Unit,inferInstance,fun _ => k • (X,F X),fun _ => S,?_,fun _ => ?_,fun _ => hS,?_⟩
      · simpa using one_le_exp_iff.mpr (show 0 ≤ ε*k+D by positivity)
      · exact Set.nsmul_subset_nsmul_left (show {(X,F X)} ⊆ B by simp [B]) (by simp)
      · intro u _ hv
        apply hv ()
        simp only [Prod.smul_snd,nsmul_eq_mul]
        have hk' := Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_ge hk)
        have pay : (k:ℝ) * (F X-b) ≤ D := by
          exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hk' (abs_nonneg _))
        linarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) k)]
  · intro q hq
    simp only [B,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl
    · exact hb.le
    · exact le_trans (by linarith : F X ≤ F X + 1) (add_one_le_exp _)

/-- After postcomposition through every merging of the sites, there are still
subexponentially many binary images uniformly in the final row count. -/
theorem loose_eventually [Fintype P] {X Y : T} (H : LooseCompare X Y) :
    EventuallyDetect X Y := by
  intro ε he r hr
  obtain ⟨U,rfl⟩ := X.exists_classOf_eq
  let X' := classOf U.partitions U.weight
  let b := Fintype.card U.Ω
  let p := Fintype.card P
  let a := max 0 (log (mass U.weight))
  have ha : 0 ≤ a := le_max_left _ _
  have hm : X'.mass ≤ exp a :=
    (le_exp_log _).trans (exp_le_exp.mpr (le_max_right _ _))
  have hε := half_pos he
  obtain ⟨c,hc,A⟩ := exp_lt_two ((b*p:ℕ)*(log 2)+r+a) (b*p)
  obtain ⟨C,hC,L⟩ := H (ε/2) hε c
  filter_upwards [L,poly_le hε b p,eventually_gt_atTop 0] with n hn poly hn0
  intro W g
  apply lift_detects
  let ι := Set.range g
  let ρ : P → ι := Set.rangeFactorization g
  let Ω := Fin n → U.Ω
  let κ := Partitions.pi fun _ : Fin n => U.partitions
  let μ : Ω → Z := fun s => ∏ i, U.weight (s i)
  have hnX : n • X' = classOf κ μ := (classOf_pow n).symm
  let S := canonical (κ.push ρ) μ
  have hS : S ∈ (TensorClass.push ρ (n • X')).images (proj ι Ω) := by
    rw [hnX, push_classOf_eq]
    exact canonical_mem _ _
  have hi : Fintype.card ι ≤ p := Fintype.card_range_le g
  have ho : Fintype.card Ω ≤ 2^(b*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have hdim : Fintype.card (ι → Ω) ≤ 2^((b*p)*n) := by
    rw [Fintype.card_fun]
    calc
      _ ≤ (2^(b*n))^(Fintype.card ι) := Nat.pow_le_pow_left ho _
      _ ≤ (2^(b*n))^p := Nat.pow_le_pow_right (by positivity) hi
      _ = _ := by rw [← pow_mul, Nat.mul_right_comm]
  obtain ⟨J,inst,V,l,hV,row⟩ := hn ρ _ (hdim.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n hc))) S hS
  change Detects (TensorClass.push ρ (n • X')) _ _ _
  rw [hnX,push_classOf_eq]
  apply detect_by_canonical (C*n) (b*n+1) _ (exp (a*n)) _ _ _ _ V hV row
  · exact one_le_exp_iff.mpr (by positivity)
  · change (classOf κ μ).mass ≤ _
    rw [← hnX]
    have hh := TensorClass.mass_sum_le_exp (Ω:=Fin n)
      (a:=fun _ => X') (h:=fun _ => a) (fun _ => hm)
    simpa [mul_comm] using hh
  · have pol : ((b*n+1:ℕ):ℝ)^Fintype.card ι ≤ exp (ε/2*n) :=
      (pow_le_pow_right₀ (by simp; positivity) hi).trans poly
    calc
      _ ≤ exp (ε/2*n)*exp (ε/2*n) := mul_le_mul l pol (by positivity) (by positivity)
      _ = _ := by rw [← exp_add]; congr 1; ring
  · exact ho.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  · have dim' : (Fintype.card (ι → Ω):ℝ) ≤ exp (((b*p:ℕ):ℝ)*log 2*n) := by
      rw [show ((b*p:ℕ):ℝ)*log 2*n = (((b*p)*n:ℕ):ℝ) * log 2 by push_cast; ring,
        exp_nat_mul, exp_log (by norm_num)]
      exact_mod_cast hdim
    apply lt_of_le_of_lt _ (A C hC n hn0)
    calc
      _ ≤ exp (((b*p:ℕ):ℝ)*log 2*n) * exp (r*n) * exp (a*n) := by
        gcongr
        convert dim' using 4
      _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem monotone [Fintype P] {X Y : T} (h : LooseCompare X Y) (F : Functional Z P) :
    F X ≤ F Y := monotone_of_eventually (loose_eventually h) F

end
end Tensor.Forward
end

/- ===== FromDetect ===== -/
section

open NumberField Real Filter Fintype
namespace Tensor.Bridge

/-- With arbitrary exponential cutoffs for the annihilating forms, the dyadic
certificates can be chosen at linear height, uniformly over all groupings. -/
theorem eventually_implies_dyadic {P : Type} {X Y : TensorClass (𝓞 ℚ) P}
    (h : Tensor.Forward.EventuallyDetect X Y) : DyadicCompare X Y := by
  intro ε he c
  let a := Real.log Y.mass
  have hY : Y.mass ≤ exp a := Real.le_exp_log _
  obtain ⟨C,hC,H⟩ := Tensor.Forward.exp_lt_two (max a ε) (max 1 c)
  have cp : 0 < C := (le_max_left _ _).trans hC
  have cc : c ≤ C := (le_max_right _ _).trans hC
  let r := (13:ℝ) * C * log 2
  have hr : 0 < r := by unfold r; positivity
  refine ⟨C,cc,?_⟩
  filter_upwards [h ε he r hr, eventually_gt_atTop 0] with n hn hn0
  intro W A _ g τ dim S hS
  obtain ⟨J,inst,R,count,valid,test⟩ := hn g τ S hS
  refine ⟨J,inst,R,count,valid,?_⟩
  have bound := (H C le_rfl n hn0).le
  have terms : Fintype.card J ≤ 2^(C*n) := by
    have h' : (card J : ℝ) ≤ (2:ℝ)^(C*n) :=
      count.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_max_right a ε) (Nat.cast_nonneg _))).trans bound)
    exact_mod_cast h'
  apply dyadic_of_test _ _ _ (Nat.mul_pos cp hn0) (dim.trans (Nat.pow_le_pow_right
    (by decide) (Nat.mul_le_mul_right n cc))) terms
  · intro i x
    apply (image_entry_bound hY (valid i) x).trans
    rw [mul_comm]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a ε)
      (Nat.cast_nonneg _))).trans bound
  · intro u hu
    apply test u
    refine hu.trans ?_
    rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul]
    apply exp_le_exp.mpr
    unfold r
    push_cast
    exact le_of_eq (by ring)

end Tensor.Bridge
end

/- ===== Single ===== -/
section
open NumberField Real Fintype Filter
open scoped Pointwise
namespace Tensor.Bridge
open TensorClass Partitions
variable {P : Type} [Fintype P]
local notation "Z" => (𝓞 ℚ)
local notation "T" => TensorClass Z P

/-- Test the single unmerged full-coordinate array in a presentation. No quantification
over output samples, local projections, or mergers of the target is required. -/
def SingleCompare (X Y : T) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (κ : Partitions P Ω) (μ : Ω → Z), X = classOf κ μ →
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ C : ℕ, c ≤ C ∧
  ∀ᶠ n : ℕ in atTop, ∃ (J : Type) (_ : Fintype J) (R : J → (P → Fin n → Ω) → Z),
    (card J : ℝ) ≤ exp (ε*n) ∧
    (∀ j, R j ∈ (n • Y).images (Forward.proj P (Fin n → Ω))) ∧
    LooseRows R (Forward.canonical (Partitions.pi fun _ : Fin n => κ)
      (fun s => ∏ i, μ (s i))) (C*n)

namespace Coordinate
noncomputable section
open Classical

variable {Ω W : Type} [Fintype Ω] [Fintype W] (κ : Partitions P Ω) (g : P → W)

def valid (a : W → Ω) : Prop := ∀ w, Forward.repr (κ.push g) (a w) w = a w

def split (a : W → Ω) (p : P) : Ω := Forward.repr κ (a (g p)) p

def group (V : (P → Ω) → Z) (a : W → Ω) : Z :=
  if valid κ g a then V (split κ g a) else 0

omit [Fintype P] [Fintype Ω] [Fintype W] in
theorem encode (s : Ω) (a : W → Ω) :
    Forward.repr (κ.push g) s = a ↔ valid κ g a ∧ Forward.repr κ s = split κ g a := by
  constructor
  · rintro rfl
    constructor
    · exact fun w => Forward.repr_eq (Forward.repr_rel _ _ w)
    · funext p
      exact (Forward.repr_eq (push_apply.mp (Forward.repr_rel (κ.push g) s (g p)) p rfl)).symm
  · rintro ⟨ha,h⟩
    funext w
    have e : κ.push g w s (a w) := by
      apply push_apply.mpr
      intro p hp
      have eq := congrFun h p
      unfold split at eq
      rw [hp] at eq
      exact (κ p).trans ((κ p).symm (Forward.repr_rel κ s p))
        (by rw [eq]; exact Forward.repr_rel κ (a w) p)
    exact (Forward.repr_eq e).trans (ha w)

theorem canonical (μ : Ω → Z) :
    Forward.canonical (κ.push g) μ = group κ g (Forward.canonical κ μ) := by
  funext a
  unfold Forward.canonical group
  by_cases good : valid κ g a
  · simp only [encode, good, true_and, ite_true]
  · simp [encode,good]

omit [Fintype P] [Fintype Ω] [Fintype W] in
theorem image {V : (P → Ω) → Z} {Y : T} (mem : V ∈ Y.images (Forward.proj P Ω)) :
    group κ g V ∈ (TensorClass.push g Y).images (Forward.proj W Ω) := by
  obtain ⟨U,rfl⟩ := Y.exists_classOf_eq
  obtain ⟨E,hE,rfl⟩ := mem
  let B : Set ((W → Ω) × U.Ω) := {x | valid κ g x.1 ∧ (split κ g x.1, x.2) ∈ E}
  refine ⟨B,?_,?_⟩
  · intro x hx
    constructor
    · intro w
      obtain ⟨y,hy,hxy⟩ := hx w
      have eq : x.1 w = y.1 w := hxy.1
      rw [eq]
      exact hy.1 w
    · apply hE
      intro p
      obtain ⟨y,hy,hxy⟩ := hx (g p)
      have eq : x.1 (g p) = y.1 (g p) := hxy.1
      refine ⟨(split κ g y.1,y.2),hy.2,?_,push_apply.mp hxy.2 p rfl⟩
      change split κ g x.1 p = split κ g y.1 p
      simp only [split,eq]
  · funext a
    by_cases ok : valid κ g a <;> simp [B,group,ok]

omit [Fintype P] [Fintype Ω] [Fintype W] in
theorem group_rows {J : Type} [Fintype J] {S : (P → Ω) → Z} {V : J → (P → Ω) → Z}
    {e : ℕ} (rows : LooseRows V S e) :
    LooseRows (fun j => group κ g (V j)) (group κ g S) e := by
  obtain ⟨D,b,z,hD,h⟩ := rows
  refine ⟨D,b,group κ g z,hD,?_⟩
  intro a
  by_cases ok : valid κ g a
  · simpa only [group,ok,ite_true] using h (split κ g a)
  · simp [group,ok,hD]

end
end Coordinate

open Tensor.Forward
def SingleAt {Ω : Type} [Fintype Ω] (κ : Partitions P Ω) (μ : Ω → Z) (Y : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ C : ℕ, c ≤ C ∧
  ∀ᶠ n : ℕ in atTop, ∃ (J : Type) (_ : Fintype J) (R : J → (P → Fin n → Ω) → Z),
    (card J : ℝ) ≤ exp (ε*n) ∧
    (∀ j, R j ∈ (n • Y).images (Forward.proj P (Fin n → Ω))) ∧
    LooseRows R (Forward.canonical (Partitions.pi fun _ : Fin n => κ)
      (fun s => ∏ i, μ (s i))) (C*n)

theorem single_at_eventually {Δ : Type} [Fintype Δ] {φ : Partitions P Δ} {x : Δ → Z} {Y : T}
    (H : SingleAt φ x Y) :
    EventuallyDetect (classOf φ x) Y := by
  classical
  intro ε he r hr
  let X' := classOf φ x
  let b := Fintype.card Δ
  let p := Fintype.card P
  let a := max 0 (log (mass x))
  have ha : 0 ≤ a := le_max_left _ _
  have hm : X'.mass ≤ exp a :=
    (le_exp_log _).trans (exp_le_exp.mpr (le_max_right _ _))
  have hε := half_pos he
  obtain ⟨c,_,A⟩ := exp_lt_two ((b*p:ℕ)*(log 2)+r+a) (b*p)
  obtain ⟨C,hC,L⟩ := H (ε/2) hε c
  filter_upwards [L,poly_le hε b p,eventually_gt_atTop 0] with n hn poly hn0
  intro W g
  apply lift_detects
  let ι := Set.range g
  let ρ : P → ι := Set.rangeFactorization g
  let Ω := Fin n → Δ
  let κ := Partitions.pi fun _ : Fin n => φ
  let μ : Ω → Z := fun s => ∏ i, x (s i)
  have hnX : n • X' = classOf κ μ := (classOf_pow n).symm
  have hi : Fintype.card ι ≤ p := Fintype.card_range_le g
  have ho : Fintype.card Ω ≤ 2^(b*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have hdim : Fintype.card (ι → Ω) ≤ 2^((b*p)*n) := by
    rw [Fintype.card_fun]
    calc
      _ ≤ (2^(b*n))^(Fintype.card ι) := Nat.pow_le_pow_left ho _
      _ ≤ (2^(b*n))^p := Nat.pow_le_pow_right (by positivity) hi
      _ = _ := by rw [← pow_mul, Nat.mul_right_comm]
  obtain ⟨J,inst,U',l,hU,row'⟩ := hn
  let V := fun j => Coordinate.group κ ρ (U' j)
  have hV : ∀ j, V j ∈ (TensorClass.push ρ (n • Y)).images (proj ι Ω) :=
    fun j => Coordinate.image κ ρ (hU j)
  have row : LooseRows V (canonical (κ.push ρ) μ) (C*n) := by
    rw [Coordinate.canonical]
    exact Coordinate.group_rows κ ρ row'
  change Detects (TensorClass.push ρ (n • X')) _ _ _
  rw [hnX,push_classOf_eq]
  apply detect_by_canonical (C*n) (b*n+1) _ (exp (a*n)) _ _ _ _ V hV row
  · exact one_le_exp_iff.mpr (by positivity)
  · change (classOf κ μ).mass ≤ _
    rw [← hnX]
    have hh := TensorClass.mass_sum_le_exp (Ω:=Fin n)
      (a:=fun _ => X') (h:=fun _ => a) (fun _ => hm)
    simpa [mul_comm] using hh
  · have pol : ((b*n+1:ℕ):ℝ)^Fintype.card ι ≤ exp (ε/2*n) :=
      (pow_le_pow_right₀ (by simp; positivity) hi).trans poly
    calc
      _ ≤ exp (ε/2*n)*exp (ε/2*n) := mul_le_mul l pol (by positivity) (by positivity)
      _ = _ := by rw [← exp_add]; congr 1; ring
  · exact ho.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  · have dim' : (Fintype.card (ι → Ω):ℝ) ≤ exp (((b*p:ℕ):ℝ)*log 2*n) := by
      rw [show ((b*p:ℕ):ℝ)*log 2*n = (((b*p)*n:ℕ):ℝ) * log 2 by push_cast; ring,
        exp_nat_mul, exp_log (by norm_num)]
      exact_mod_cast hdim
    apply lt_of_le_of_lt _ (A C hC n hn0)
    calc
      _ ≤ exp (((b*p:ℕ):ℝ)*log 2*n) * exp (r*n) * exp (a*n) := by
        gcongr
        convert dim' using 4
      _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem single_eventually {X Y : T} (H : SingleCompare X Y) :
    EventuallyDetect X Y := by
  obtain ⟨U,rfl⟩ := X.exists_classOf_eq
  exact single_at_eventually (H U.Ω U.partitions U.weight rfl)

theorem single_implies_loose {X Y : T} (h : SingleCompare X Y) : LooseCompare X Y :=
  dyadic_implies_loose (eventually_implies_dyadic (single_eventually h))

theorem loose_implies_single {X Y : T} (H : LooseCompare X Y) : SingleCompare X Y := by
  classical
  intro Ω _ κ μ eq ε he c
  subst X
  let b := Fintype.card Ω
  let p := Fintype.card P
  obtain ⟨C,hC,L⟩ := H ε he (max c (b*p))
  refine ⟨C,(le_max_left _ _).trans hC,?_⟩
  filter_upwards [L] with n hn
  let Ξ := Fin n → Ω
  let K : Partitions P Ξ := Partitions.pi fun _ : Fin n => κ
  let ν : Ξ → Z := fun s => ∏ i, μ (s i)
  have ho : Fintype.card Ξ ≤ 2^(b*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have hdim : Fintype.card (P → Ξ) ≤ 2^((max c (b*p))*n) := by
    rw [Fintype.card_fun]
    calc
      _ ≤ (2^(b*n))^p := Nat.pow_le_pow_left ho _
      _ = 2^((b*p)*n) := by rw [← pow_mul,Nat.mul_right_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n (le_max_right _ _))
  specialize hn id (proj P Ξ) hdim
  simp only [TensorClass.push_id] at hn
  exact hn (canonical K ν) (by rw [← classOf_pow]; exact canonical_mem _ _)

end Tensor.Bridge
end

/- ===== Envelope ===== -/
section
open NumberField Real Filter Finset
namespace Tensor.Bridge
open TensorClass Partitions
noncomputable section
open Classical
variable {P W A Ω : Type} [Fintype P]
local notation "Z" => (𝓞 ℚ)
local notation "T" => TensorClass Z P

/-- One local restriction on grouped sites.  E permits extra 0-1 filters
(including output slots at sites with no input). Each integer matrix entry
depends on the output and input indices at its own site only. -/
def Local (g : P → W) (τ : Partitions W A) (Y : TensorClass Z W)
    (V : A → Z) (h : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (κ : Partitions W Ω) (_ : κ.HasFiniteSupport)
    (μ : Ω → Z) (E : Set (A × Ω)) (M : P → A × Ω → Z),
    Y = classOf κ μ ∧ (τ.prod κ).IsBox E ∧
    (∀ p s t, τ.prod κ (g p) s t → M p s = M p t) ∧
    (∀ p s, ‖M p s‖ < (2:ℝ)^h) ∧
    ∀ a, V a = ∑ s, (∏ p, M p (a,s)) * (if (a,s) ∈ E then μ s else 0)

/-- Local dyadic comparison with independent accuracy and height rates.
All denominators have been cleared using a single power of two. -/
def LocalCompare (X Y : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∀ ⦃W A : Type⦄ [Fintype A] (g : P → W) (τ : Partitions W A),
  Fintype.card A ≤ 2^(c*n) → ∀ S ∈ (TensorClass.push g (n • X)).images τ,
    ∃ (J : Type) (_ : Fintype J) (V : J → A → Z) (b : J → Z) (d : ℕ) (z : A → Z),
      (Fintype.card J : ℝ) ≤ exp (ε * n) ∧ d ≤ H*n ∧
      (∀ j, ‖b j‖ < (2:ℝ)^(H*n)) ∧
      (∀ j, Local g τ (TensorClass.push g (n • Y)) (V j) (H*n)) ∧
      ∀ i, ‖(2:Z)^d * (S i - 2^(c*n) * z i) - ∑ j, b j * V j i‖ * (2:ℝ)^(c*n) < 2^d

theorem local_of_image (g : P → W) (τ : Partitions W A) (Y : TensorClass Z W)
    (V : A → Z) {h : ℕ} (pos : 0 < h) (mem : V ∈ Y.images τ) : Local g τ Y V h := by
  obtain ⟨T₀,rfl⟩ := Y.exists_classOf_eq
  obtain ⟨E,box,rfl⟩ := mem
  refine ⟨T₀.Ω,T₀.fintype,T₀.partitions,T₀.finite,T₀.weight,E,fun _ _ => 1,rfl,box,
    fun _ _ _ _ => rfl,?_,?_⟩
  · intro p s
    rw [norm_intEquiv]
    simpa using (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) pos.ne')
  · intro a
    simp [fibreSum_apply, sum_filter]

theorem to_local {X Y : T} (h : DyadicCompare X Y) : LocalCompare X Y := by
  intro ε he c
  obtain ⟨C,hC,approx⟩ := h ε he c
  refine ⟨17*C+1, ?_⟩
  filter_upwards [approx,eventually_gt_atTop (0:ℕ)] with n hn hn0
  intro W A _ g τ dim S mem
  obtain ⟨J,inst,R,count,hR,b,z,hb,hz⟩ := hn g τ dim S mem
  refine ⟨J,inst,R,b,16*(C*n),fun i => 2^((C-c)*n)*z i,count,?_,?_,?_,?_⟩
  · nlinarith
  · intro j
    exact (hb j).trans_le (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  · exact fun j => local_of_image g τ _ _ (by positivity) (hR j)
  · intro i
    rw [← mul_assoc ((2:Z)^(c*n)),← pow_add,show c*n+(C-c)*n = C*n by rw [← add_mul,Nat.add_sub_of_le hC]]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n hC)) (norm_nonneg _)) (hz i)

private lemma decompose (h : ℕ) (n : ℕ) (hn : n < 2^h) :
    ∃ b : Fin h → Bool, (∑ i, if b i then (2:ℕ)^i.val else 0) = n := by
  induction h generalizing n with
  | zero => exact ⟨Fin.elim0, by simp; omega⟩
  | succ h ih =>
    rw [pow_succ] at hn
    by_cases hlt : n < 2^h
    · obtain ⟨v,hv⟩ := ih n hlt
      refine ⟨Fin.snoc v false, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simpa using hv
    · obtain ⟨v,hv⟩ := ih (n-2^h) (by omega)
      refine ⟨Fin.snoc v true, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [hv,Nat.sub_add_cancel (le_of_not_gt hlt)]

private abbrev Digit (h : ℕ) := Option (Fin (h+1))
private def place (h : ℕ) : Digit h → Z
  | none => -2^h
  | some i => 2^i.val

private lemma encode (h : ℕ) (t : Z) (ht : ‖t‖ < (2:ℝ)^h) :
    ∃ b : Digit h → Bool, (∑ i, if b i then place h i else 0) = t := by
  let a := Rat.ringOfIntegersEquiv t
  have ha : |a| < (2:ℤ)^h := by rw [norm_intEquiv] at ht; exact_mod_cast ht
  let n := (a + (2:ℤ)^h).toNat
  have hn : (n:ℤ) = a + (2:ℤ)^h := Int.toNat_of_nonneg (by linarith [(abs_lt.mp ha).1])
  have hlt : n < 2^(h+1) := by
    have : (n:ℤ) < 2^(h+1) := by rw [hn,pow_succ]; linarith [(abs_lt.mp ha).2]
    exact_mod_cast this
  obtain ⟨b,hb⟩ := decompose (h+1) n hlt
  refine ⟨fun i => i.elim true b, ?_⟩
  have cast := congrArg (Nat.cast : ℕ → ℤ) hb
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,hn] at cast
  apply Rat.ringOfIntegersEquiv.injective
  rw [Fintype.sum_option]
  have two : Rat.ringOfIntegersEquiv (2:Z) = 2 := by rw [show (2:Z) = 1+1 by norm_num,map_add,map_one]; norm_num
  simp [place, two]
  have bit (x : Fin (h+1)) : Rat.ringOfIntegersEquiv (if b x then (2:Z)^x.val else 0) =
      (if b x then (2:ℤ)^x.val else 0) := by split <;> simp [two]
  refine congrArg ((-2^h : ℤ) + ·) (sum_congr rfl (fun x _ => bit x)) |>.trans ?_
  rw [cast]
  unfold a
  ring

private def flag (h : ℕ) (t : Z) : Digit h → Bool :=
  if H : ‖t‖ < (2:ℝ)^h then (encode h t H).choose else fun _ => false

private lemma rebuild (h : ℕ) (t : Z) (ht : ‖t‖ < (2:ℝ)^h) :
    (∑ i, if flag h t i then place h i else 0) = t := by
  simpa only [flag,dite_eq_left ht] using (encode h t ht).choose_spec

private lemma expand {g : P → W} {τ : Partitions W A} {Y : TensorClass Z W}
    {V : A → Z} {h : ℕ} (hV : Local g τ Y V h) :
    ∃ R : (P → Digit h) → A → Z, (∀ d, R d ∈ Y.images τ) ∧
      ∀ a, V a = ∑ d : P → Digit h, (∏ p, place h (d p)) * R d a := by
  obtain ⟨Ω,inst,κ,fin,μ,E,M,rfl,box,vis,bound,eq⟩ := hV
  let B (d : P → Digit h) : Set (A × Ω) :=
      {x | x ∈ E ∧ ∀ p, flag h (M p x) (d p) = true}
  have hb (d : P → Digit h) : (τ.prod κ).IsBox (B d) := by
    intro x hx
    constructor
    · apply box
      intro w
      obtain ⟨t,ht,r⟩ := hx w
      exact ⟨t,ht.1,r⟩
    · intro p
      obtain ⟨t,ht,r⟩ := hx (g p)
      rw [vis p _ _ r]
      exact ht.2 p
  refine ⟨fun d => fibreSum (B d) μ, fun d => ⟨B d,hb d,rfl⟩,?_⟩
  intro a
  rw [eq]
  simp only [fibreSum_apply,sum_filter,mul_sum]
  rw [sum_comm (s := (univ : Finset (P → Digit h)))]
  apply Finset.sum_congr rfl
  intro s _
  have form := fun p => rebuild h (M p (a,s)) (bound p _)
  rw [← prod_congr (s₁:=univ) rfl (fun p _ => form p)]
  rw [Fintype.prod_sum,sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases mem : (a,s) ∈ E
  · by_cases hF : ∀ p, flag h (M p (a,s)) (d p) = true
    · simp [B,mem,hF]
    · have hh := hF
      push Not at hh
      obtain ⟨p,hp⟩ := hh
      have z : (∏ i, if flag h (M i (a,s)) (d i) then place h (d i) else 0) = 0 :=
        prod_eq_zero (mem_univ p) (by simp [hp])
      simp [B,mem,hF,z]
  · simp [B,mem]

lemma to_loose {X Y : T} (h : LocalCompare X Y) : LooseCompare X Y := by
  intro ε he c
  obtain ⟨H,approx⟩ := h (ε/2) (half_pos he) c
  refine ⟨c,le_rfl,?_⟩
  filter_upwards [approx, Tensor.Forward.poly_le (half_pos he) (H+1) (Fintype.card P),
    eventually_ge_atTop 1] with n hn poly h1
  intro W A _ g τ dim S mem
  obtain ⟨J,inst,V,b,d,z,count,_,_,loc,low⟩ := hn g τ dim S mem
  choose R hR expn using fun j => expand (loc j)
  let U := P → Digit (H*n)
  refine ⟨J × U,inferInstance,fun j => R j.1 j.2, ?_,fun j => hR _ _,?_⟩
  · have size : (Fintype.card U : ℝ) ≤ exp (ε/2*n) := by
      apply le_trans _ poly
      unfold U Digit
      rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
      exact_mod_cast (Nat.pow_le_pow_left (show H*n+1+1 ≤ (H+1)*n+1 by nlinarith) (Fintype.card P))
    rw [Fintype.card_prod,Nat.cast_mul,show ε * n = ε/2 * n + ε/2 * n by ring, exp_add]
    exact mul_le_mul count size (by positivity) (by positivity)
  · refine ⟨2^d,fun j => b j.1 * ∏ p, place (H*n) (j.2 p),z,by positivity,?_⟩
    intro i
    have e : ∑ j, b j * V j i =
        ∑ j : J × U, b j.1 * (∏ p, place (H*n) (j.2 p)) * R j.1 j.2 i := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [expn, mul_sum]
      exact Finset.sum_congr rfl fun l _ => (mul_assoc ..).symm
    simpa only [Nat.cast_pow,Nat.cast_ofNat,← e] using low i

open Fintype

def MatrixMaps {Θ U : Type} [Fintype Θ] (σ : Partitions P Θ) (ν : Θ → Z)
    (V : (P → U) → Z) (h : ℕ) : Prop :=
  ∃ M : P → U → Θ → Z, (∀ p i s, ‖M p i s‖ < (2:ℝ)^h) ∧
    (∀ p i s t, σ p s t → M p i s = M p i t) ∧
    ∀ a, V a = ∑ s, (∏ p, M p (a p) s) * ν s

/-- One unmerged full array. Each input leg is described by the
partition classes of the sample tuples. Each factor matrix is integer
after clearing a common dyadic denominator, with independent height H. -/
def MatrixCompare (X Y : T) : Prop :=
  ∀ (Ω Θ : Type) [Fintype Ω] [Fintype Θ] (κ : Partitions P Ω) (μ : Ω → Z)
    (σ : Partitions P Θ) (ν : Θ → Z), X = classOf κ μ → Y = classOf σ ν →
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (J : Type) (_ : Fintype J) (V : J → (P → Fin n → Ω) → Z)
      (b : J → Z) (d : ℕ) (z : (P → Fin n → Ω) → Z),
      (card J : ℝ) ≤ exp (ε*n) ∧ d ≤ H*n ∧
      (∀ j, ‖b j‖ < (2:ℝ)^(H*n)) ∧
      (∀ j, MatrixMaps (Partitions.pi fun _ : Fin n => σ) (fun s => ∏ i, ν (s i)) (V j) (H*n)) ∧
      ∀ a, ‖(2:Z)^d * (Forward.canonical (Partitions.pi fun _ : Fin n => κ)
        (fun s => ∏ i, μ (s i)) a - 2^(c*n) * z a) - ∑ j, b j * V j a‖ * (2:ℝ)^(c*n) < 2^d

lemma maps_of_image {Θ U : Type} [Fintype Θ] (σ : Partitions P Θ) (ν : Θ → Z)
    (V : (P → U) → Z) {h : ℕ} (pos : 0 < h)
    (mem : V ∈ (classOf σ ν).images (Forward.proj P U)) : MatrixMaps σ ν V h := by
  obtain ⟨E,box,rfl⟩ := mem
  let F (p : P) (i : U) (s : Θ) := ∃ x ∈ E, i = x.1 p ∧ σ p s x.2
  refine ⟨fun p i s => if F p i s then 1 else 0,?_,?_,?_⟩
  · intro p i s
    dsimp only
    split
    · rw [norm_intEquiv]
      simpa using (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) pos.ne')
    · simp
  · intro p i s t hst
    have heq : F p i s ↔ F p i t :=
      exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
        ⟨(σ p).trans ((σ p).symm hst), (σ p).trans hst⟩
    simp only [heq]
  · intro a
    simp only [fibreSum_apply,sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    have e : (a,s) ∈ E ↔ ∀ p, F p (a p) s := Forward.boxTest_iff box _
    by_cases m : (a,s) ∈ E
    · simp [m,e.mp m]
    · obtain ⟨p,hp⟩ := not_forall.mp (mt e.mpr m)
      rw [ite_eq_right m, prod_eq_zero (mem_univ p) (by simp [hp]),zero_mul]

lemma local_of_maps {Θ U : Type} [Fintype Θ] {σ : Partitions P Θ} {ν : Θ → Z}
    {V : (P → U) → Z} {h : ℕ} (m : MatrixMaps σ ν V h) :
    Local id (Forward.proj P U) (classOf σ ν) V h := by
  obtain ⟨M,b,vis,eq⟩ := m
  refine ⟨Θ,_,σ,_,ν,Set.univ, fun p x => M p (x.1 p) x.2,
    rfl,fun _ _ => trivial, ?_,fun _ _ => b _ _ _,?_⟩
  · intro p x y hxy
    have hx : x.1 p = y.1 p := hxy.1
    dsimp only
    rw [hx]
    exact vis _ _ _ _ hxy.2
  · simpa using eq

theorem matrix_of_dyadic {X Y : T} (h : DyadicCompare X Y) : MatrixCompare X Y := by
  intro Ω Θ _ _ κ μ σ ν hx hy ε he c
  subst X Y
  let b := Fintype.card Ω * Fintype.card P
  obtain ⟨C,hC,approx⟩ := h ε he (c+b)
  have hc : c ≤ C := by omega
  refine ⟨17*C+1, ?_⟩
  filter_upwards [approx,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have cnt : Fintype.card (P → Fin n → Ω) ≤ 2^((c+b)*n) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    calc
      _ ≤ ((2 ^ Fintype.card Ω)^n)^Fintype.card P := by
        gcongr; exact (Nat.lt_two_pow_self (n:=Fintype.card Ω)).le
      _ = 2^(b*n) := by unfold b; rw [← pow_mul,← pow_mul]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  obtain ⟨J,inst,R,count,hR,bj,z,hb,hz⟩ := hn id (Forward.proj P (Fin n → Ω)) cnt
    (Forward.canonical (Partitions.pi fun _ : Fin n => κ) (fun s => ∏ i, μ (s i)))
    (by rw [TensorClass.push_id,← classOf_pow]; exact Forward.canonical_mem ..)
  refine ⟨J,inst,R,bj,16*(C*n),fun i => 2^((C-c)*n)*z i,count,?_,?_,?_,?_⟩
  · nlinarith
  · intro j
    exact (hb j).trans_le (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  · intro j
    apply maps_of_image _ _ _ (by positivity)
    rw [classOf_pow]
    simpa only [TensorClass.push_id] using hR j
  · intro i
    rw [← mul_assoc ((2:Z)^(c*n)),← pow_add,show c*n+(C-c)*n = C*n by rw [← add_mul,Nat.add_sub_of_le hc]]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n hc)) (norm_nonneg _)) (hz i)

/-- A matrix comparison for a single fixed pair of presentations. -/
def MatrixAt {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    (κ : Partitions P Ω) (μ : Ω → Z) (σ : Partitions P Θ) (ν : Θ → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (J : Type) (_ : Fintype J) (V : J → (P → Fin n → Ω) → Z)
      (b : J → Z) (d : ℕ) (z : (P → Fin n → Ω) → Z),
      (card J : ℝ) ≤ exp (ε*n) ∧ d ≤ H*n ∧
      (∀ j, ‖b j‖ < (2:ℝ)^(H*n)) ∧
      (∀ j, MatrixMaps (Partitions.pi fun _ : Fin n => σ) (fun s => ∏ i, ν (s i)) (V j) (H*n)) ∧
      ∀ a, ‖(2:Z)^d * (Forward.canonical (Partitions.pi fun _ : Fin n => κ)
        (fun s => ∏ i, μ (s i)) a - 2^(c*n) * z a) - ∑ j, b j * V j a‖ * (2:ℝ)^(c*n) < 2^d

theorem single_at_of_matrix {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    {κ : Partitions P Ω} {μ : Ω → Z} {σ : Partitions P Θ} {ν : Θ → Z}
    (h : MatrixAt κ μ σ ν) : SingleAt κ μ (classOf σ ν) := by
  classical
  intro ε he c
  obtain ⟨H,approx⟩ := h (ε/2) (half_pos he) c
  refine ⟨c,le_rfl,?_⟩
  filter_upwards [approx, Tensor.Forward.poly_le (half_pos he) (H+1) (Fintype.card P),
    eventually_ge_atTop 1] with n hn poly h1
  obtain ⟨J,inst,V,b,d,z,count,_,_,loc,low⟩ := hn
  choose R hR expn using fun j => expand (local_of_maps (loc j))
  let U := P → Digit (H*n)
  refine ⟨J × U,inferInstance,fun j => R j.1 j.2, ?_,?_,?_⟩
  · have size : (Fintype.card U : ℝ) ≤ exp (ε/2*n) := by
      apply le_trans _ poly
      unfold U Digit
      rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
      exact_mod_cast (Nat.pow_le_pow_left (show H*n+1+1 ≤ (H+1)*n+1 by nlinarith) (Fintype.card P))
    rw [Fintype.card_prod,Nat.cast_mul,show ε * n = ε/2 * n + ε/2 * n by ring, exp_add]
    exact mul_le_mul count size (by positivity) (by positivity)
  · intro j
    simpa only [classOf_pow] using hR j.1 j.2
  · refine ⟨2^d,fun j => b j.1 * ∏ p, place (H*n) (j.2 p),z,by positivity,?_⟩
    intro i
    have e : ∑ j, b j * V j i =
        ∑ j : J × U, b j.1 * (∏ p, place (H*n) (j.2 p)) * R j.1 j.2 i := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [expn, mul_sum]
      exact Finset.sum_congr rfl fun l _ => (mul_assoc ..).symm
    simpa only [Nat.cast_pow,Nat.cast_ofNat,← e] using low i

theorem matrix_at_iff {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    (κ : Partitions P Ω) (μ : Ω → Z) (σ : Partitions P Θ) (ν : Θ → Z) :
    MatrixAt κ μ σ ν ↔ MatrixCompare (classOf κ μ) (classOf σ ν) :=
  ⟨fun h => matrix_of_dyadic (eventually_implies_dyadic
    (single_at_eventually (single_at_of_matrix h))),fun h => h Ω Θ κ μ σ ν rfl rfl⟩

theorem single_of_matrix {X Y : T} (h : MatrixCompare X Y) : SingleCompare X Y := by
  intro Ω _ κ μ hx ε he c
  obtain ⟨T₀,hy⟩ := Y.exists_classOf_eq
  have l : MatrixAt κ μ T₀.partitions T₀.weight :=
    h Ω T₀.Ω κ μ T₀.partitions T₀.weight hx hy.symm
  rw [← hy]
  exact single_at_of_matrix l ε he c

/-- One unmerged matrix comparison suffices, despite the universal
quantifiers over groupings in the definition of the tested images. -/
theorem matrix_iff_dyadic {X Y : T} : MatrixCompare X Y ↔ DyadicCompare X Y :=
  ⟨fun m => loose_implies_dyadic (single_implies_loose (single_of_matrix m)), matrix_of_dyadic⟩

theorem matrix_iff_local {X Y : T} : MatrixCompare X Y ↔ LocalCompare X Y :=
  matrix_iff_dyadic.trans ⟨to_local, fun m => loose_implies_dyadic (to_loose m)⟩

variable [Nonempty P]

theorem matrix_detector (f : T → ℝ) : ModularPoint MatrixCompare f ↔ DetectorPoint f :=
  modular_iff matrix_of_dyadic (fun m => single_implies_loose (single_of_matrix m))
    (fun _ _ h F => Tensor.Forward.monotone h F) f

/-- Normalized functional equivalence, on the sample domain over O_Q. -/
theorem matrix_iff_normalized (f : T → ℝ) :
    ModularPoint MatrixCompare f ↔
      ∃ G : Functional Z P, G.ghzRate (id : P → P) = 1 ∧ ∀ t, G t = f t :=
  (matrix_detector f).trans (point_iff f)

/-- No bounded-test or Fourier hypothesis remains on the right. -/
theorem unique_matrix_point (F : Functional Z P) (ha : 0 < F.ghzRate (id : P → P)) :
    ∃! f : T → ℝ, ModularPoint MatrixCompare f ∧
      ∀ t, F t = f t ^ F.ghzRate (id : P → P) := by
  simp only [matrix_detector]
  exact unique_point F ha

theorem matrix_power {f : T → ℝ} (hf : ModularPoint MatrixCompare f) {a : ℝ} (ha : 0 < a) :
    ∃ F : Functional Z P, F.ghzRate (id : P → P) = a ∧ ∀ t, F t = f t ^ a :=
  power_of_point ((matrix_detector f).mp hf) ha

end
end Tensor.Bridge
end

/- ===== Scalar ===== -/
section

/-!
Every functional over the ring of integers of a number field has a unique
multiplicative extension to tensor classes over the field.  The extension is
monotone for the ordinary binary-image preorder.  We do not assume a topology or
an asymptotic preorder on field-valued samples here.
-/
open Real NumberField Finset
open scoped Pointwise
namespace Tensor.Scaling
open TensorClass Partitions Bridge
noncomputable section

variable {L : Type} [Field L] [NumberField L]
local notation "Z" => (𝓞 L)
local notation "ι" => (algebraMap Z L)
variable {P W A Ω : Type}

theorem scalar_mul {K : Type} [CommRing K] (c d : K) :
    (scalar (c*d) : TensorClass K P) = scalar c + scalar d :=
  classOf_smul (κ := ⊤) (μ := fun _ : Unit => d) c

theorem scalar_pow {K : Type} [CommRing K] (c : K) (k : ℕ) :
    k • (scalar c : TensorClass K P) = scalar (c^k) := by
  induction k with
  | zero => rw [pow_zero,zero_smul]; rfl
  | succ k ih => rw [pow_succ,scalar_mul,succ_nsmul,ih]

theorem scale_image {K : Type} [CommRing K] {X : TensorClass K P}
    {g : P → W} {τ : Partitions W A} {S : A → K}
    (h : S ∈ (TensorClass.push g X).images τ) (c : K) :
    c • S ∈ (TensorClass.push g (scalar c + X)).images τ := by
  obtain ⟨T,rfl⟩ := X.exists_classOf_eq
  rw [← classOf_smul]
  obtain ⟨E,box,rfl⟩ := h
  exact ⟨E, box, (fibreSum E).map_smul c T.weight⟩

/-- Any nonzero scalar detects the unit, since its powers preserve the
vanishing of dot products with every integral test vector. -/
theorem detects_scalar {c : Z} (hc : c ≠ 0) (b : ℝ) :
    Detect ((0 : TensorClass Z P),b) {(scalar c,b)} := by
  intro ε he r _
  refine ⟨0,?_⟩
  intro k W A _ g τ S hS
  refine ⟨Unit,inferInstance,fun _ => k • ((scalar c : TensorClass Z P),b),
    fun _ => (c^k) • S, ?_,fun _ => by simp,fun _ => ?_,?_⟩
  · simp; positivity
  · simp only [Prod.smul_fst,scalar_pow]
    rw [← add_zero (scalar _)]
    simp only [smul_zero] at hS
    exact scale_image hS _
  · intro u _ hv
    have h := hv () (by
      simp only [Prod.smul_snd,nsmul_eq_mul]
      exact le_add_of_nonneg_right (by positivity))
    simpa [dotProduct_smul,hc] using h

theorem apply_scalar (F : Functional Z P) {c : Z} (hc : c ≠ 0) :
    F (scalar c) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa [abv,Valuation.one_apply_of_ne_zero,hc] using F.apply_scalar_le c
  · apply Real.le_of_forall_lt_exp (F.nonneg _)
    intro b hb
    simpa using ((comparison_iff F).mp F.isAsympMonotone).2 (0,b) {(scalar c,b)}
      (Set.finite_singleton _) (detects_scalar hc b) (by
        intro q hq
        rw [Set.mem_singleton_iff] at hq
        subst q
        exact hb.le)

theorem apply_smul (F : Functional Z P) [Fintype Ω] (κ : Partitions P Ω)
    [κ.HasFiniteSupport] (μ : Ω → Z) {c : Z} (hc : c ≠ 0) :
    F (classOf κ (c • μ)) = F (classOf κ μ) := by
  rw [classOf_smul,F.apply_add,apply_scalar F hc,one_mul]

/-- An integral model of a tensor up to a nonzero integral scale. -/
def Clears (X : TensorClass L P) (A : TensorClass Z P) : Prop :=
  ∃ d : Z, d ≠ 0 ∧ TensorClass.map ι A = scalar (ι d) + X

theorem clear_weights [Fintype Ω] (μ : Ω → L) :
    ∃ (d : Z) (ν : Ω → Z), d ≠ 0 ∧ ∀ s, ι (ν s) = ι d * μ s := by
  obtain ⟨d,hd⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors Z) univ μ
  have h (s : Ω) : ∃ a : Z, ι a = ι d.val * μ s := by
    rw [← Algebra.smul_def]
    exact hd s (mem_univ _)
  choose ν hν using h
  exact ⟨d.val,ν,nonZeroDivisors.ne_zero d.property,hν⟩

theorem has_model (X : TensorClass L P) : ∃ A, Clears X A := by
  obtain ⟨T,rfl⟩ := X.exists_classOf_eq
  obtain ⟨d,μ,hd,hμ⟩ := clear_weights T.weight
  refine ⟨classOf T.partitions μ,d,hd,?_⟩
  rw [map_classOf,← classOf_smul]
  congr 1
  funext s
  exact hμ s

omit [NumberField L] in
theorem reflects_le {A B : TensorClass Z P} (h : TensorClass.map ι A ≤ TensorClass.map ι B) :
    A ≤ B := by
  intro W I g τ
  have hv := h g τ
  rw [images_push_map,images_push_map,Set.image_subset_image_iff] at hv
  · exact hv
  · intro t u he
    exact funext fun i => RingOfIntegers.coe_injective (congrFun he i)

omit [NumberField L] in
theorem map_scalar (d : Z) :
    TensorClass.map ι (scalar d : TensorClass Z P) = scalar (ι d) := rfl

theorem value_le (F : Functional Z P) {X Y : TensorClass L P} {A B : TensorClass Z P}
    (hA : Clears X A) (hB : Clears Y B) (h : X ≤ Y) : F A ≤ F B := by
  obtain ⟨d,hd,hX⟩ := hA
  obtain ⟨e,he,hY⟩ := hB
  have hle : scalar e + A ≤ scalar d + B := by
    apply reflects_le
    rw [map_add,map_add,map_scalar,map_scalar,hX,hY,← add_assoc,← add_assoc,
      add_comm (scalar (ι e)) (scalar (ι d))]
    exact add_le_add le_rfl h
  simpa [apply_scalar F hd,apply_scalar F he] using F.isAsympMonotone.monotone hle

omit [NumberField L] in
theorem model_product {X Y : TensorClass L P} {A B : TensorClass Z P}
    (hA : Clears X A) (hB : Clears Y B) : Clears (X + Y) (A + B) := by
  obtain ⟨d,hd,hX⟩ := hA
  obtain ⟨e,he,hY⟩ := hB
  refine ⟨d*e, mul_ne_zero hd he,?_⟩
  rw [map_add,hX,hY,map_mul,scalar_mul]
  ac_rfl

omit [NumberField L] in
theorem self_model (A : TensorClass Z P) : Clears (TensorClass.map ι A) A := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [map_one]
  exact (zero_add _).symm

def value (F : Functional Z P) (X : TensorClass L P) : ℝ :=
  F (has_model X).choose

private theorem value_eq (F : Functional Z P) {X : TensorClass L P}
    {A : TensorClass Z P} (hA : Clears X A) : value F X = F A :=
  le_antisymm (value_le F (has_model X).choose_spec hA le_rfl)
    (value_le F hA (has_model X).choose_spec le_rfl)

/-- Extension of an integral tensor functional to tensors over the fraction field.
The additive notation on tensor classes denotes Kronecker product. -/
def extend (F : Functional Z P) : AddChar (TensorClass L P) ℝ where
  toFun := value F
  map_zero_eq_one' := by
    simpa using value_eq F (self_model 0)
  map_add_eq_mul' X Y := by
    rw [value_eq F (model_product (has_model X).choose_spec (has_model Y).choose_spec),
        F.apply_add]
    rfl

theorem extend_eq (F : Functional Z P) {X : TensorClass L P} {A : TensorClass Z P}
    (hA : Clears X A) : extend F X = F A := value_eq F hA

@[simp] theorem extend_map (F : Functional Z P) (A : TensorClass Z P) :
    extend F (TensorClass.map ι A) = F A := extend_eq F (self_model A)

theorem extend_mono (F : Functional Z P) : Monotone (extend F) :=
  fun X Y h => value_le F (has_model X).choose_spec (has_model Y).choose_spec h

theorem extend_nonneg (F : Functional Z P) (X : TensorClass L P) : 0 ≤ extend F X :=
  F.nonneg _

/-- Agreement on integral classes suffices for uniqueness of the extension. -/
theorem extend_unique (F : Functional Z P) (G : AddChar (TensorClass L P) ℝ)
    (h : ∀ A, G (TensorClass.map ι A) = F A) : G = extend F := by
  ext X
  obtain ⟨A,hA⟩ := has_model X
  rw [extend_eq F hA]
  obtain ⟨d,hd,hX⟩ := hA
  rw [← h A,hX,G.map_add_eq_mul,← map_scalar,h,apply_scalar F hd,one_mul]

theorem extend_scalar (F : Functional Z P) {c : L} (hc : c ≠ 0) :
    extend F (scalar c) = 1 := by
  obtain ⟨⟨x,y⟩,h⟩ := IsLocalization.surj (nonZeroDivisors Z) c
  change c * ι y.val = ι x at h
  have hy := nonZeroDivisors.ne_zero y.property
  have hx : x ≠ 0 := by
    rw [ne_eq,← IsFractionRing.to_map_eq_zero_iff (K := L),← h]
    exact mul_ne_zero hc (mt IsFractionRing.to_map_eq_zero_iff.mp hy)
  have hA : Clears (scalar c : TensorClass L P) (scalar x) := by
    exact ⟨y.val,hy,by rw [map_scalar,← h,mul_comm,scalar_mul]⟩
  rw [extend_eq F hA,apply_scalar F hx]

theorem extend_smul (F : Functional Z P) [Fintype Ω] (κ : Partitions P Ω)
    [κ.HasFiniteSupport] (μ : Ω → L) {c : L} (hc : c ≠ 0) :
    extend F (classOf κ (c • μ)) = extend F (classOf κ μ) := by
  rw [classOf_smul,AddChar.map_add_eq_mul,extend_scalar F hc,one_mul]

/-- Compute the field-valued tensor's value with any simultaneous clearing of
the sample weights by a nonzero factor. -/
theorem extend_of_clearing (F : Functional Z P) [Fintype Ω] (κ : Partitions P Ω)
    [κ.HasFiniteSupport] (μ : Ω → L) (ν : Ω → Z) {d : L} (hd : d ≠ 0)
    (h : ∀ s, ι (ν s) = d * μ s) :
    extend F (classOf κ μ) = F (classOf κ ν) := by
  rw [← extend_smul F κ μ hd,← extend_map F (classOf κ ν),map_classOf]
  have he : ι ∘ ν = d • μ := funext h
  rw [he]

variable [Fintype P] [Nonempty P] {I : Type} [Fintype I] [Nonempty I]

theorem extend_ghz (F : Functional Z P) (norm : F.ghzRate (id : P → P) = 1) :
    extend F (ghz I) = (Fintype.card I : ℝ) := by
  rw [← map_ghz (f := ι),extend_map]
  have h := F.comap_ghz I (id : P → P)
  rw [norm,Functional.comap_id,one_mul,exp_log (by positivity)] at h
  exact h

theorem extend_direct_sum (F : Functional Z P) (norm : F.ghzRate (id : P → P) = 1)
    [Fintype Ω] (κ : Partitions P Ω) (μ : I → Ω → L) :
    extend F (classOf (κ.prod ⊥) (fun s : Ω × I => μ s.2 s.1)) =
      ∑ i, extend F (classOf κ (μ i)) := by
  obtain ⟨d,ν,hd,hν⟩ := clear_weights (fun s : Ω × I => μ s.2 s.1)
  have hd' : ι d ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hd
  rw [extend_of_clearing F _ _ ν hd' hν]
  have hs := direct_sum F norm κ (fun i u => ν (u,i))
  refine hs.trans (sum_congr rfl ?_)
  exact fun i _ => (extend_of_clearing F κ (μ i) (fun u => ν (u,i)) hd'
    (fun u => hν (u,i))).symm

end
end Tensor.Scaling
end

/- ===== Arrays ===== -/
section

/-!
Ordinary finite arrays with one possibly different index type at each site.
We prove that coalescing indistinguishable samples, including cancellation,
and padding the index sets by zeros preserve every monotone tensor value.
-/

open NumberField Finset
namespace Tensor.Arrays
open TensorClass Partitions
noncomputable section

variable {K : Type} [CommRing K] {P Ω Θ : Type}

section Coalesce
variable [Fintype Ω] [Fintype Θ] {κ : Partitions P Ω} {σ : Partitions P Θ}
  {μ : Ω → K} {ν : Θ → K}

/-- When the partitions are pulled back along `f`, replacing each fibre by its
total weight preserves all binary images, after every merging of sites. -/
theorem coalesce [DecidableEq Θ] (f : Ω → Θ)
    (eq : ∀ t, ν t = ∑ s with f s = t, μ s)
    (coord : ∀ p s t, κ p s t ↔ σ p (f s) (f t)) :
    IsSimulatedBy κ μ σ ν ∧ IsSimulatedBy σ ν κ μ := by
  classical
  refine ⟨?_, IsSimulatedBy.of_sum_fiber f eq fun p s _ t _ => (coord p s t).mp⟩
  rintro W A g τ _ ⟨E, box, rfl⟩
  let E' := (τ.prod (σ.push g)).boxHull (Prod.map id f '' E)
  have mem (a : A) (s : Ω) : (a,f s) ∈ E' ↔ (a,s) ∈ E := by
    refine ⟨fun h => box _ fun w => ?_, fun h => subset_boxHull ⟨_,h,rfl⟩⟩
    obtain ⟨_,⟨y,hy,rfl⟩,row,part⟩ := h w
    exact ⟨y,hy,row,push_apply.mpr fun p hp =>
      (coord p s y.2).mpr (push_apply.mp part p hp)⟩
  refine ⟨E',isBox_boxHull,funext fun a => ?_⟩
  simp only [fibreSum_apply,eq,sum_fiberwise_eq_sum_filter,Finset.mem_filter,Finset.mem_univ,true_and,mem]

theorem monotone_coalesce [κ.HasFiniteSupport] [σ.HasFiniteSupport] [DecidableEq Θ]
    {G : TensorClass K P → ℝ} (hG : Monotone G) (f : Ω → Θ)
    (eq : ∀ t, ν t = ∑ s with f s = t, μ s)
    (coord : ∀ p s t, κ p s t ↔ σ p (f s) (f t)) :
    G (classOf κ μ) = G (classOf σ ν) := by
  have h := coalesce f eq coord
  exact le_antisymm (hG h.1.classOf_le) (hG h.2.classOf_le)

end Coalesce

@[instance_reducible]
def legs (I : P → Type) : Partitions P (∀ p, I p) := fun p => Setoid.ker (· p)

section Full

variable [Finite P] {I J : P → Type} [Fintype (∀ p, I p)] [Fintype (∀ p, J p)]

def tensor (u : (∀ p, I p) → K) : TensorClass K P := classOf (legs I) u

theorem presentation [Fintype Ω] [DecidableEq (∀ p, I p)]
    {κ : Partitions P Ω} {μ : Ω → K} {u : (∀ p, I p) → K}
    {G : TensorClass K P → ℝ} (hG : Monotone G) (f : Ω → ∀ p, I p)
    (eq : ∀ a, u a = ∑ s with f s = a, μ s)
    (coord : ∀ p s t, κ p s t ↔ f s p = f t p) :
    G (classOf κ μ) = G (tensor u) :=
  monotone_coalesce hG f eq coord

/-- Embed each index set independently. Zero padding includes permutations of labels. -/
theorem padding {u : (∀ p, I p) → K} {v : (∀ p, J p) → K}
    {G : TensorClass K P → ℝ} (hG : Monotone G) (e : ∀ p, I p ↪ J p)
    (eq : ∀ a, u a = v (fun p => e p (a p)))
    (supp : ∀ b, v b ≠ 0 → ∀ p, b p ∈ Set.range (e p)) :
    G (tensor u) = G (tensor v) := by
  classical
  let f (a : ∀ p, I p) (p) := e p (a p)
  apply presentation hG f _ (fun p _ _ => ((e p).injective.eq_iff).symm)
  intro b
  by_cases h : b ∈ Set.range f
  · obtain ⟨a,rfl⟩ := h
    have hf : Function.Injective f :=
      fun _ _ he => funext fun p => (e p).injective (congrFun he p)
    simp [hf.eq_iff, sum_filter]
    exact (eq a).symm
  · have hb : v b = 0 := by
      by_contra hb
      choose a ha using supp b hb
      exact h ⟨a, funext ha⟩
    rw [hb]
    exact (sum_eq_zero fun a ha => (h ⟨a,(mem_filter.mp ha).2⟩).elim).symm

theorem tensor_kron [Fintype (∀ p, I p × J p)] (u : (∀ p, I p) → K)
    (v : (∀ p, J p) → K) :
    tensor (fun a : ∀ p, I p × J p =>
      u (fun p => (a p).1) * v (fun p => (a p).2)) = tensor u + tensor v := by
  let e : (∀ p, I p × J p) ≃ ((∀ p, I p) × (∀ p, J p)) :=
    ⟨fun a => (fun p => (a p).1, fun p => (a p).2),
      fun b p => (b.1 p,b.2 p),fun _ => rfl,fun _ => rfl⟩
  unfold tensor
  rw [← classOf_prod]
  refine classOf_congr e (fun _ => rfl) ?_
  exact fun p s t => Prod.ext_iff.symm

end Full

section BlockSum

variable {L S : Type} [Field L] [NumberField L] [Fintype S] [Nonempty S]

/-- If each site can read the same block label on every nonzero sample,
a normalized functional sums the values of the individual blocks. -/
theorem extend_by_label [Fintype P] [Nonempty P] [Fintype Ω]
    (F : Functional (𝓞 L) P) (norm : F.ghzRate (id : P → P) = 1)
    (κ : Partitions P Ω) (μ : Ω → L) (tag : Ω → S) [DecidableEq S]
    (known : ∀ p s t, μ s ≠ 0 → μ t ≠ 0 → κ p s t → tag s = tag t) :
    Scaling.extend F (classOf κ μ) =
      ∑ i, Scaling.extend F (classOf κ fun s => if tag s = i then μ s else 0) := by
  let ν (i : S) (s : Ω) := if tag s = i then μ s else 0
  let f (s : Ω) := (s,tag s)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have h : IsSimulatedBy κ μ (κ.prod ⊥) (fun b : Ω × S => ν b.2 b.1) ∧
      IsSimulatedBy (κ.prod ⊥) (fun b : Ω × S => ν b.2 b.1) κ μ := by
    apply IsSimulatedBy.and_of_injective hf
    · rintro ⟨s,i⟩ hi
      exact ⟨s,Prod.ext rfl (ite_ne_right_iff.mp hi).1⟩
    · intro s
      simp [f,ν]
    · exact fun p s t hs ht =>
        ⟨fun h => h.1,fun h => ⟨h,known p s t hs ht h⟩⟩
  refine Eq.trans ?_ (Scaling.extend_direct_sum F norm κ ν)
  exact le_antisymm (Scaling.extend_mono F h.1.classOf_le) (Scaling.extend_mono F h.2.classOf_le)

/-- Additivity on ordinary block-diagonal sums. The index type may vary with
both the block and the leg. A tuple with unequal block labels has weight zero. -/
theorem extend_block_sum [Fintype P] [Nonempty P]
    (F : Functional (𝓞 L) P) (norm : F.ghzRate (id : P → P) = 1)
    {D : S → P → Type} [∀ i, Fintype (∀ p, D i p)] [Fintype (∀ p, Σ i, D i p)]
    (u : ∀ i, (∀ p, D i p) → L) (v : (∀ p, Σ i, D i p) → L)
    (eq : ∀ i a, u i a = v (fun p => ⟨i,a p⟩))
    (supp : ∀ b, v b ≠ 0 → ∀ p q, (b p).1 = (b q).1) :
    Scaling.extend F (tensor v) = ∑ i, Scaling.extend F (tensor (u i)) := by
  classical
  let q := Classical.arbitrary P
  let tag (b : ∀ p, Σ i, D i p) := (b q).1
  have known : ∀ p s t, v s ≠ 0 → v t ≠ 0 →
      legs (fun p => Σ i, D i p) p s t → tag s = tag t :=
    fun p s t hs ht h => (supp s hs q p).trans
      ((congrArg Sigma.fst h).trans (supp t ht p q))
  refine (extend_by_label F norm _ v tag known).trans (sum_congr rfl ?_)
  intro i _
  symm
  apply padding (Scaling.extend_mono F) (fun p => Function.Embedding.sigmaMk i)
  · intro a
    exact (eq i a).trans (ite_eq_left (show tag (fun p => ⟨i,a p⟩) = i from rfl)).symm
  · intro b hb p
    obtain ⟨hi,hv⟩ := ite_ne_right_iff.mp hb
    have he := (supp b hv p q).trans hi
    clear hi
    subst i
    exact ⟨(b p).2,rfl⟩

/-- Normalization on diagonal arrays, including nonzero rescalings of the whole array. -/
theorem extend_diagonal [Fintype P] [Nonempty P] [Fintype (P → S)]
    (F : Functional (𝓞 L) P) (norm : F.ghzRate (id : P → P) = 1)
    (u : (P → S) → L) {c : L} (hc : c ≠ 0)
    (diag : ∀ i, u (fun _ => i) = c)
    (off : ∀ a, u a ≠ 0 → ∃ i, a = fun _ => i) :
    Scaling.extend F (tensor (I := fun _ => S) u) = (Fintype.card S : ℝ) := by
  classical
  let f (s : S) (_ : P) := s
  have hf : Function.Injective f :=
    fun _ _ h => congrFun h (Classical.arbitrary P)
  have he (a : P → S) : u a = ∑ s with f s = a, c := by
    by_cases h : a ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      rw [sum_filter]
      simp [hf.eq_iff]
      exact diag i
    · have hz : u a = 0 := by
        by_contra hn
        obtain ⟨i,hi⟩ := off a hn
        exact h ⟨i,hi.symm⟩
      rw [hz]
      exact (sum_eq_zero fun i hi => (h ⟨i,(mem_filter.mp hi).2⟩).elim).symm
  rw [← presentation (κ := ⊥) (μ := fun _ => c) (Scaling.extend_mono F) f he
    (fun _ _ _ => Iff.rfl)]
  have hs : (fun _ : S => c) = c • (1 : S → L) := by ext; simp
  rw [hs, Scaling.extend_smul F _ _ hc]
  exact Scaling.extend_ghz F norm

end BlockSum

end
end Tensor.Arrays
end

/- ===== Universal ===== -/
section

/-!
Ordinary arrays indexed by equal, nonempty finite sets suffice to determine all
monotone tensor functionals. This remains true when the sample presentation has
no samples, since the representing array can be padded by zeros.
-/

open Finset
namespace Tensor.Arrays
open TensorClass Partitions
noncomputable section

structure Square (K P : Type) where
  n : ℕ
  entries : (P → Fin (n + 1)) → K

variable {P K Ω : Type}

/-- A simultaneous choice of index labels for all weight functions on this
sample space. The same nonempty finite alphabet works at each site. -/
theorem encoding [Fintype Ω] (κ : Partitions P Ω) :
    ∃ f : Ω → P → Fin (Fintype.card Ω + 1),
      ∀ p s t, κ p s t ↔ f s p = f t p := by
  let f (s : Ω) (p : P) : Fin (Fintype.card Ω+1) :=
    ((Fintype.equivFin Ω) (Quotient.mk (κ p) s).out).succ
  refine ⟨f,?_⟩
  intro p s t
  unfold f
  rw [Fin.succ_inj, Equiv.apply_eq_iff_eq]
  exact ⟨fun h => congrArg Quotient.out (Quotient.sound h),
    fun h => Quotient.exact (Quotient.out_injective h)⟩

variable [Fintype P] [DecidableEq P] [CommRing K]

def Square.toClass (a : Square K P) : TensorClass K P :=
  tensor (I := fun _ => Fin (a.n+1)) a.entries

/-- All sample presentations are mutually simulated with an ordinary array
of positive side length. Coordinate 0 may be left unused at every site. -/
theorem exists_square (X : TensorClass K P) :
    ∃ a : Square K P, X ≤ a.toClass ∧ a.toClass ≤ X := by
  classical
  obtain ⟨T,rfl⟩ := X.exists_classOf_eq
  let n := Fintype.card T.Ω
  obtain ⟨f,coord⟩ := encoding T.partitions
  let u (b : P → Fin (n+1)) := ∑ s with f s = b, T.weight s
  have h := coalesce (μ := T.weight) (ν := u) (σ := legs (fun _ => Fin (n+1)))
    f (fun _ => rfl) coord
  exact ⟨⟨n,u⟩,h.1.classOf_le,h.2.classOf_le⟩

def square (X : TensorClass K P) : Square K P := (exists_square X).choose

theorem le_square (X : TensorClass K P) : X ≤ (square X).toClass :=
  (exists_square X).choose_spec.1

theorem square_le (X : TensorClass K P) : (square X).toClass ≤ X :=
  (exists_square X).choose_spec.2

variable {R : Type*} [PartialOrder R]

theorem eval_square {F : TensorClass K P → R} (hF : Monotone F) (X : TensorClass K P) :
    F (square X).toClass = F X :=
  le_antisymm (hF (square_le X)) (hF (le_square X))

theorem ext_square {F G : TensorClass K P → R} (hF : Monotone F) (hG : Monotone G)
    (eq : ∀ a : Square K P, F a.toClass = G a.toClass) : F = G := by
  funext X
  rw [← eval_square hF X,← eval_square hG X,eq]

/-- The square-array data, when monotone for binary simulation, has a unique
monotone extension to the full sample model. -/
theorem lift_square (h : Square K P → R)
    (mono : ∀ a b : Square K P, a.toClass ≤ b.toClass → h a ≤ h b) :
    ∃! F : TensorClass K P → R, Monotone F ∧ ∀ a : Square K P, F a.toClass = h a := by
  let F (X : TensorClass K P) := h (square X)
  have hm : Monotone F := fun X Y hXY =>
    mono _ _ ((square_le X).trans (hXY.trans (le_square Y)))
  have he (a : Square K P) : F a.toClass = h a :=
    le_antisymm (mono _ _ (square_le a.toClass)) (mono _ _ (le_square a.toClass))
  exact ⟨F,⟨hm,he⟩,fun G ⟨hG,e⟩ => ext_square hG hm fun a => (e a).trans (he a).symm⟩

end
end Tensor.Arrays
end

/- ===== Common ===== -/
section

/-!
Recovering the sample laws from the Kronecker and direct-sum laws on full
arrays. All coordinates of the full arrays use finite, nonempty index sets.
-/

open Finset
namespace Tensor.Arrays
open TensorClass Partitions
noncomputable section

variable {P K : Type} [Fintype P] [DecidableEq P] [CommRing K]

def KronLaw (G : TensorClass K P → ℝ) : Prop :=
  ∀ (I J : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)]
    (u : (∀ p, I p) → K) (v : (∀ p, J p) → K),
    G (tensor (fun a : ∀ p, I p × J p =>
      u (fun p => (a p).1) * v (fun p => (a p).2))) = G (tensor u) * G (tensor v)

def BlockLaw (G : TensorClass K P → ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S] (D : S → P → Type)
    [∀ i p, Fintype (D i p)] [∀ i p, Nonempty (D i p)]
    (u : ∀ i, (∀ p, D i p) → K) (v : (∀ p, Σ i, D i p) → K),
    (∀ i a, u i a = v (fun p => ⟨i,a p⟩)) →
    (∀ b, v b ≠ 0 → ∀ p q, (b p).1 = (b q).1) →
    G (tensor v) = ∑ i, G (tensor (u i))

variable {G : TensorClass K P → ℝ}

theorem add_of_kron (hG : Monotone G) (k : KronLaw G) (X Y : TensorClass K P) :
    G (X + Y) = G X * G Y := by
  have h := k (fun _ => Fin ((square X).n+1)) (fun _ => Fin ((square Y).n+1))
    (square X).entries (square Y).entries
  rw [tensor_kron] at h
  have hxy : G ((square X).toClass + (square Y).toClass) = G (X + Y) :=
    le_antisymm (hG (add_le_add (square_le X) (square_le Y)))
      (hG (add_le_add (le_square X) (le_square Y)))
  rw [← hxy,← eval_square hG X,← eval_square hG Y]
  exact h

variable [Nonempty P] {Ω S : Type} [Fintype Ω] [Fintype S] [Nonempty S]

theorem sums_of_block (hG : Monotone G) (k : BlockLaw G)
    (κ : Partitions P Ω) (μ : S → Ω → K) :
    G (classOf (κ.prod ⊥) (fun s : Ω × S => μ s.2 s.1)) = ∑ i, G (classOf κ (μ i)) := by
  classical
  obtain ⟨f,coord⟩ := encoding κ
  let I := Fin (Fintype.card Ω + 1)
  let D (_ : S) (_ : P) := I
  let F (x : Ω × S) (p : P) : Σ i, D i p := ⟨x.2,f x.1 p⟩
  let v (b : ∀ p, Σ i, D i p) := ∑ x with F x = b, μ x.2 x.1
  let u (i : S) (a : P → I) := ∑ s with f s = a, μ i s
  have hc (p : P) (x y : Ω × S) :
      κ.prod (⊥ : Partitions P S) p x y ↔ F x p = F y p := by
    change κ p x.1 y.1 ∧ x.2 = y.2 ↔ _
    rw [coord]
    simp only [F,Sigma.mk.inj_iff,heq_eq_eq,and_comm]
  have he (i : S) (a : P → I) : u i a = v (fun p => ⟨i,a p⟩) := by
    have hf (s : Ω) (j : S) :
        F (s,j) = (fun p => ⟨i,a p⟩) ↔ j = i ∧ f s = a := by
      constructor
      · intro h
        exact ⟨congrArg Sigma.fst (congrFun h (Classical.arbitrary P)),funext fun p =>
          eq_of_heq (Sigma.mk.inj (congrFun h p)).2⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    simp only [u,v,sum_filter,Fintype.sum_prod_type_right,hf,ite_and]
    simp
  have hs (b : ∀ p, Σ i, D i p) (h : v b ≠ 0) (p q : P) : (b p).1 = (b q).1 := by
    by_contra hn
    apply h
    apply sum_eq_zero
    intro x hx
    have hx' := (mem_filter.mp hx).2
    rw [← hx'] at hn
    exact (hn rfl).elim
  refine (presentation (u := v) hG F (fun _ => rfl) hc).trans ?_
  refine (k S D u v he hs).trans (sum_congr rfl ?_)
  exact fun i _ => (presentation (u := u i) hG f (fun _ => rfl) coord).symm

end
end Tensor.Arrays
end

/- ===== Binary ===== -/
section

/-!
Extracting ordinary restriction matrices from binary simulation on full arrays.
All coefficients are 0 or 1 and no regrouping of sites is needed.
-/

open Finset
namespace Tensor.Arrays
open TensorClass Partitions
noncomputable section

variable {P K : Type} [Fintype P] [DecidableEq P] [CommRing K]
  {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

theorem self_image (u : (∀ p, I p) → K) : u ∈ (tensor u).images (legs I) := by
  classical
  refine ⟨{x | x.2 = x.1},?_,funext fun a => ?_⟩
  · intro x hx
    apply funext
    intro p
    obtain ⟨y,hy,h₁,h₂⟩ := hx p
    exact h₂.trans ((congrFun hy p).trans h₁.symm)
  · simp [fibreSum_apply,sum_filter]

theorem binary_maps {u : (∀ p, I p) → K} {v : (∀ p, J p) → K}
    (h : tensor u ≤ tensor v) :
    ∃ M : ∀ p, I p → J p → K,
      (∀ p i j, M p i j = 0 ∨ M p i j = 1) ∧
      ∀ i, u i = ∑ j : (∀ p, J p), (∏ p, M p (i p) (j p)) * v j := by
  classical
  have hh := h id (legs I)
  rw [TensorClass.push_id,TensorClass.push_id] at hh
  obtain ⟨E,box,eq⟩ := (show u ∈ Tensor.images (legs J) v (legs I) from hh (self_image u))
  let ok (p : P) (i : I p) (j : J p) := ∃ x ∈ E, i = x.1 p ∧ j = x.2 p
  let M (p : P) (i : I p) (j : J p) : K := if ok p i j then 1 else 0
  refine ⟨M,fun p i j => by unfold M; split <;> simp,?_⟩
  intro i
  change fibreSum E v = u at eq
  rw [← congrFun eq i,fibreSum_apply,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hm : (i,j) ∈ E
  · have ha (p) : ok p (i p) (j p) := ⟨(i,j),hm,rfl,rfl⟩
    simp [hm,M,ha]
  · have hn : ¬ ∀ p, ok p (i p) (j p) := fun a => hm (box (i,j) a)
    obtain ⟨p,hp⟩ := not_forall.mp hn
    have hz : (∏ q, M q (i q) (j q)) = 0 :=
      prod_eq_zero (mem_univ p) (by simp [M,hp])
    simp [hm,hz]

def RestrictionLaw (G : TensorClass K P → ℝ) : Prop :=
  ∀ (I J : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)]
    (u : (∀ p, I p) → K) (v : (∀ p, J p) → K) (M : ∀ p, I p → J p → K),
    (∀ i, u i = ∑ j : (∀ p, J p), (∏ p, M p (i p) (j p)) * v j) →
    G (tensor u) ≤ G (tensor v)

theorem monotone_of_restriction {G : TensorClass K P → ℝ} (r : RestrictionLaw G)
    (e : ∀ X Y, X ≤ Y → Y ≤ X → G X = G Y) : Monotone G := by
  intro X Y h
  have hs := (square_le X).trans (h.trans (le_square Y))
  rw [e _ _ (le_square X) (square_le X), e _ _ (le_square Y) (square_le Y)]
  unfold Square.toClass at *
  obtain ⟨M,_,he⟩ := binary_maps hs
  exact r _ _ _ _ M he

end
end Tensor.Arrays
end

/- ===== Family ===== -/
section

/-!
A family defined directly on ordinary arrays extends uniquely to all sample
tensors as soon as it is monotone under local linear restrictions. In
particular, the family needs no prior invariance assumption on samples.
-/

namespace Tensor.Arrays
noncomputable section

abbrev Family (K P : Type) :=
  ∀ (I : P → Type), [∀ p, Fintype (I p)] → [∀ p, Nonempty (I p)] →
    ((∀ p, I p) → K) → ℝ

variable {K P : Type} [CommRing K] [Fintype P] [DecidableEq P]

def Family.Restricts (W : Family K P) : Prop :=
  ∀ (I J : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)]
    (u : (∀ p, I p) → K) (v : (∀ p, J p) → K) (M : ∀ p, I p → J p → K),
    (∀ i, u i = ∑ j : (∀ p, J p), (∏ p, M p (i p) (j p)) * v j) →
    W I u ≤ W J v

theorem Family.Restricts.le {W : Family K P} (h : W.Restricts)
    {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)]
    {u : (∀ p, I p) → K} {v : (∀ p, J p) → K} (hxy : tensor u ≤ tensor v) :
    W I u ≤ W J v := by
  obtain ⟨M,_,he⟩ := binary_maps hxy
  exact h I J u v M he

theorem Family.lift {W : Family K P} (h : W.Restricts) :
    ∃! G : TensorClass K P → ℝ, Monotone G ∧
      ∀ (I : P → Type) [∀ p, Fintype (I p)] [∀ p,Nonempty (I p)]
      (u : (∀ p, I p) → K), G (tensor u) = W I u := by
  let G (X : TensorClass K P) :=
    W (fun _ => Fin ((square X).n + 1)) (square X).entries
  have hm : Monotone G := fun X Y hXY =>
    h.le ((square_le X).trans (hXY.trans (le_square Y)))
  refine ⟨G,⟨hm,?_⟩,?_⟩
  · intro I _ _ u
    exact le_antisymm (h.le (square_le (tensor u))) (h.le (le_square (tensor u)))
  · rintro H ⟨hH,eq⟩
    funext X
    rw [← eval_square hH X]
    exact eq _ _

end
end Tensor.Arrays
end

/- ===== Exact ===== -/
section

/-!
Exact tensor restriction over number fields. This is a statement about
extended normalized functionals, with no restriction on the sizes of
the matrix entries and no asymptotic error hypothesis.
-/

open NumberField Real Finset Discrete MulAction
namespace Tensor.Exact
open TensorClass Partitions Scaling
noncomputable section
variable {L P Ω α : Type} [Field L] [NumberField L] [Fintype P] [Nonempty P] [Fintype Ω] [Fintype α]

variable (F : Functional (𝓞 L) P) (norm : F.ghzRate (id : P → P) = 1)
include norm in
theorem sum_le {I : Type} [Fintype I] [Nonempty I] (κ : Partitions P Ω) (μ : I → Ω → L) :
    extend F (classOf κ (∑ i, μ i)) ≤ ∑ i, extend F (classOf κ (μ i)) := by
  rw [← extend_direct_sum F norm κ μ]
  exact extend_mono F (IsSimulatedBy.sum μ ⊥).classOf_le

omit [Nonempty P] in
private theorem mask (p : P) (κ : Partitions P Ω) (μ : Ω → L) (c : L)
    (E : Ω → Prop) [DecidablePred E] (known : κ p ≤ Setoid.ker E) :
    extend F (classOf κ (c • (fun s => if E s then μ s else 0))) ≤ extend F (classOf κ μ) := by
  by_cases hc : c = 0
  · have bad : κ p ≤ Setoid.ker (fun _ => False) := fun _ _ _ => rfl
    simpa [hc, Pi.zero_def] using extend_mono F (IsSimulatedBy.ite (μ := μ) (v := p) bad).classOf_le
  rw [extend_smul F _ _ hc]
  exact extend_mono F (IsSimulatedBy.ite (v := p) known).classOf_le

include norm in
/-- A local diagonal cannot increase the value. On a tensor power,
group the samples by the histogram of their local labels.
On each group the factor is constant, and there are only polynomially many groups. -/
theorem weight_le (p : P) (κ : Partitions P Ω) (μ : Ω → L) (a : Ω → α) (f : α → L)
    (knows : ∀ s t, κ p s t → a s = a t) :
    extend F (classOf κ (fun s => f (a s) * μ s)) ≤ extend F (classOf κ μ) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl he =>
    have eq : (fun s => f (a s) * μ s) = μ := funext fun s => isEmptyElim s
    rw [eq]
  | inr hΩ =>
    have : Nonempty α := hΩ.map a
    apply le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card α) (extend_nonneg F _)
    intro k _
    let types := univ.image (rearrangements : (Fin k → α) → _)
    have : Nonempty ↥types := (univ_nonempty.image _).to_subtype
    let E (n : Set (Fin k → α)) (s : Fin k → Ω) := rearrangements (a ∘ s) = n
    let part (n : Set (Fin k → α)) (s : Fin k → Ω) :=
      if E n s then ∏ l, f (a (s l)) * μ (s l) else 0
    let parts := Partitions.pi fun _ : Fin k => κ
    let ν (s : Fin k → Ω) := ∏ l, μ (s l)
    have few : #types ≤ (k + 1) ^ Fintype.card α := card_image_le_of_smul orbit_smul
    have size : (#types : ℝ) ≤ exp (0 + Fintype.card α * log (k + 1)) := by
      rw [zero_add, ← Real.log_pow, Real.exp_log (by positivity)]
      exact_mod_cast few
    have bound (n : ↥types) :
        extend F (classOf parts (part n.val)) ≤ extend F (classOf parts ν) := by
      obtain ⟨ω,_,hω⟩ := mem_image.mp n.property
      have known : parts p ≤ Setoid.ker (E n.val) := by
        intro s t hst
        have e : a ∘ s = a ∘ t := funext fun l => knows _ _ (hst l)
        exact congrArg (fun z => rearrangements z = n.val) e
      have eq : part n.val = (∏ l, f (ω l)) • (fun s => if E n.val s then ν s else 0) := by
        funext s
        simp only [part, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
        by_cases he : E n.val s
        · rw [ite_eq_left he, ite_eq_left he]
          have he' : rearrangements (a ∘ s) = rearrangements ω := he.trans hω.symm
          have hp : ∏ l, f (a (s l)) = ∏ l, f (ω l) :=
            rearrangements.prod_comp (w₀ := ω) ⟨a ∘ s, orbit_eq_iff.mp he'⟩ f
          rw [hp]
        rw [ite_eq_right he, ite_eq_right he, mul_zero]
      rw [eq]
      exact mask F p parts ν _ _ known
    have split : (fun s : Fin k → Ω => ∏ l, f (a (s l)) * μ (s l)) =
        ∑ n : ↥types, part n.val := by
      rw [← sum_subtype types (fun _ => Iff.rfl) part]
      funext s
      simp [part, E, types]
    rw [← (extend F).map_nsmul_eq_pow, ← (extend F).map_nsmul_eq_pow, ← classOf_pow,
      ← classOf_pow, split]
    refine (sum_le F norm parts (fun n : ↥types => part n.val)).trans ?_
    refine (sum_le_card_nsmul _ _ _ (fun n _ => bound n)).trans ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_coe, mul_comm]
    exact mul_le_mul_of_nonneg_left size (extend_nonneg F _)

open Arrays
variable [DecidableEq P]

omit [Nonempty P] in
private theorem all_ones (I : P → Type) [∀ p, Fintype (I p)] :
    extend F (classOf (legs I) (1 : (∀ p, I p) → L)) ≤ 1 := by
  let κ (p : P) : Partitions P (I p) := Partitions.single (I p) p
  let ν (p : P) : I p → 𝓞 L := 1
  have finer : Partitions.pi κ ≤ legs I := by
    intro p s t h
    exact push_apply.mp (h p) () rfl
  refine (extend_mono F (IsSimulatedBy.of_le finer).classOf_le).trans ?_
  rw [extend_of_clearing F _ _ (fun s => ∏ p, ν p (s p)) (one_ne_zero : (1:L) ≠ 0)
    (by simp [ν]), classOf_pi, F.apply_sum]
  apply Finset.prod_le_one₀ (fun _ _ => F.nonneg _)
  intro p _
  exact F.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp [ν]) p)

variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

include norm in
/-- Arbitrary local linear maps over a number field cannot increase the
extended normalized value. Duplicate the source along all output indices, apply one
local diagonal per site, then sum over the input indices. -/
theorem restrict_le {u : (∀ p, I p) → L} {v : (∀ p, J p) → L}
    (M : ∀ p, I p → J p → L)
    (eq : ∀ i, u i = ∑ j : (∀ p, J p), (∏ p, M p (i p) (j p)) * v j) :
    extend F (tensor u) ≤ extend F (tensor v) := by
  classical
  let κ := (legs I).prod (legs J)
  let ν (S : Finset P) (s : (∀ p, I p) × (∀ p, J p)) :=
    (∏ p ∈ S, M p (s.1 p) (s.2 p)) * v s.2
  have bound (S : Finset P) : extend F (classOf κ (ν S)) ≤ extend F (tensor v) := by
    induction S using Finset.induction_on with
    | empty =>
      have e : ν ∅ = kron (1 : (∀ p, I p) → L) v := by
        funext s
        simp [ν,kron]
      rw [e, classOf_prod, AddChar.map_add_eq_mul]
      exact mul_le_of_le_one_left (extend_nonneg F _) (all_ones F I)
    | @insert p S hp ih =>
      have e : ν (insert p S) = fun s => M p (s.1 p) (s.2 p) * ν S s := by
        funext s
        simp only [ν, prod_insert hp, mul_assoc]
      rw [e]
      exact (weight_le F norm p κ (ν S) (fun s => (s.1 p, s.2 p))
        (fun x => M p x.1 x.2) (fun _ _ h => Prod.ext h.1 h.2)).trans ih
  refine le_trans (extend_mono F ?_) (bound univ)
  refine (IsSimulatedBy.of_sum_fiber (κ := legs I) (κ' := κ) (μ := u) (ν := ν univ)
    Prod.fst ?_ (fun _ _ _ _ _ h => h.1)).classOf_le
  intro i
  simp [eq, sum_filter, Fintype.sum_prod_type, ν]

end
end Tensor.Exact
end

/- ===== RatSpec ===== -/
section
open NumberField Real Filter
namespace Tensor.Bridge
open TensorClass Scaling
noncomputable section
variable {P : Type} [Fintype P]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
local notation "T" => TensorClass Z P
local notation "U" => TensorClass ℚ P

theorem matrix_of_simulation {X Y : T} (h : X ≤ Y) : MatrixCompare X Y := by
  apply matrix_of_dyadic
  apply loose_implies_dyadic
  intro ε he c
  refine ⟨c,le_rfl, Eventually.of_forall ?_⟩
  intro n W A _ g τ _ S hs
  have hxy : n • X ≤ n • Y := nsmul_le_nsmul_right h n
  refine ⟨Unit,inferInstance,fun _ => S,?_,fun _ => hxy g τ hs,1,fun _ => 1,0,by decide,?_⟩
  · simp; positivity
  · intro i
    simp

/-- Compare rational tensors on a pair of cleared integral models. -/
def RationalCompare (X Y : U) : Prop :=
  ∃ A B, Clears X A ∧ Clears Y B ∧ MatrixCompare A B

/-- An additive, multiplicative, normalized evaluation respecting the matrix test.
`AddChar` includes the value one on the multiplicative unit. -/
structure RationalPoint (f : AddChar U ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ f X
  zero : f (scalar 0) = 0
  binary : f (ghz Bool) = 2
  sums : ∀ (I Ω : Type) [Fintype I] [Nonempty I] [Fintype Ω]
    (κ : Partitions P Ω) (μ : I → Ω → ℚ),
    f (classOf (κ.prod ⊥) (fun s : Ω × I => μ s.2 s.1)) = ∑ i, f (classOf κ (μ i))
  respects : ∀ X Y, RationalCompare X Y → f X ≤ f Y

theorem integral_of_rational {f : AddChar U ℝ} (h : RationalPoint f) :
    ModularPoint MatrixCompare (fun A : T => f (TensorClass.map ι A)) := by
  have m : ∀ A B : T, MatrixCompare A B → f (TensorClass.map ι A) ≤ f (TensorClass.map ι B) :=
    fun A B ht => h.respects _ _ ⟨A,B,self_model A,self_model B,ht⟩
  refine ⟨fun _ => h.nonneg _,?_,?_,?_,?_,fun _ _ hl => m _ _ (matrix_of_simulation hl),?_,m⟩
  · simp
  · rw [Scaling.map_scalar,map_zero,h.zero]
  · intro X Y
    rw [map_add,AddChar.map_add_eq_mul]
  · rw [map_ghz,h.binary]
  · intro I Ω _ _ _ κ μ
    exact h.sums I Ω κ (fun i => ι ∘ μ i)

variable [Nonempty P]

theorem rational_of_normalized (F : Functional Z P) (h : F.ghzRate (id : P → P) = 1) :
    RationalPoint (extend F) := by
  have hi := (matrix_iff_normalized F).mpr ⟨F,h,fun _ => rfl⟩
  refine ⟨extend_nonneg F,?_,?_,fun _ _ _ _ _ κ μ => extend_direct_sum F h κ μ,?_⟩
  · have hs := extend_map F (scalar 0)
    rwa [Scaling.map_scalar,map_zero,hi.zero] at hs
  · simpa using (extend_ghz (I := Bool) F h)
  · rintro X Y ⟨A,B,hA,hB,m⟩
    rw [extend_eq F hA,extend_eq F hB]
    exact hi.respects A B m

theorem rational_iff_normalized (f : AddChar U ℝ) :
    RationalPoint f ↔ ∃ F : Functional Z P, F.ghzRate (id : P → P) = 1 ∧ extend F = f := by
  constructor
  · intro h
    obtain ⟨F,n,e⟩ := (matrix_iff_normalized _).mp (integral_of_rational h)
    exact ⟨F,n,(extend_unique F f (fun A => (e A).symm)).symm⟩
  · rintro ⟨F,n,rfl⟩
    exact rational_of_normalized F n

/-- Direct bijection, including its action on a rational tensor with any clearing. -/
def spectrumEquiv (P : Type) [Fintype P] [Nonempty P] :
    {F : Functional Z P // F.ghzRate (id : P → P) = 1} ≃
      {f : AddChar (TensorClass ℚ P) ℝ // RationalPoint f} :=
  Equiv.ofBijective (fun F => ⟨extend F.val,rational_of_normalized F.val F.property⟩) (by
    constructor
    · intro F G h
      apply Subtype.ext
      refine DFunLike.ext _ _ fun A => ?_
      have e : extend F.val = extend G.val := congrArg Subtype.val h
      rw [← extend_map F.val A, ← extend_map G.val A, e]
    · intro f
      obtain ⟨F,n,h⟩ := (rational_iff_normalized f.val).mp f.property
      exact ⟨⟨F,n⟩,Subtype.ext h⟩)

theorem spectrumEquiv_apply (F : {F : Functional Z P // F.ghzRate (id : P → P) = 1})
    {X : U} {A : T} (h : Clears X A) :
    (spectrumEquiv P F).val X = F.val A := extend_eq F.val h

theorem unique_rational_point (F : Functional Z P) (ha : 0 < F.ghzRate (id : P → P)) :
    ∃! f : AddChar U ℝ, RationalPoint f ∧
      ∀ X, extend F X = f X ^ F.ghzRate (id : P → P) := by
  obtain ⟨G,n,h⟩ := normalized F ha
  have e : ∀ X, extend F X = extend G X ^ F.ghzRate (id : P → P) := by
    intro X
    obtain ⟨A,hA⟩ := has_model X
    rw [extend_eq F hA,extend_eq G hA,h]
  refine ⟨extend G,⟨rational_of_normalized G n,e⟩,?_⟩
  rintro f ⟨hf,eq⟩
  ext X
  exact (rpow_left_inj (hf.nonneg X) (extend_nonneg G X) ha.ne').mp ((eq X).symm.trans (e X))

theorem rational_power {f : AddChar U ℝ} (hf : RationalPoint f) {a : ℝ} (ha : 0 < a) :
    ∃! F : Functional Z P, F.ghzRate (id : P → P) = a ∧ ∀ X, extend F X = f X ^ a := by
  obtain ⟨F,hF,eq⟩ := matrix_power (integral_of_rational hf) ha
  obtain ⟨G,_,rfl⟩ := (rational_iff_normalized f).mp hf
  have e : ∀ X, extend F X = extend G X ^ a := by
    intro X
    obtain ⟨A,hA⟩ := has_model X
    rw [extend_eq F hA,extend_eq G hA,eq,extend_map]
  refine ⟨F,⟨hF,e⟩,?_⟩
  rintro B ⟨_,h⟩
  refine DFunLike.ext _ _ fun A => ?_
  rw [← extend_map B A, ← extend_map F A, h, e]

end
end Tensor.Bridge
end

/- ===== Cleared ===== -/
section

/-!
Changing a nonzero integral clearing factor preserves the matrix comparison
itself. We transport each binary image and all its annihilating forms, with
no change to the cutoff or the number of forms.
-/

open NumberField Real Filter
namespace Tensor.Bridge
open TensorClass Partitions Scaling
noncomputable section

variable {P W I : Type}
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
local notation "T" => TensorClass Z P
local notation "U" => TensorClass ℚ P

private theorem unscale_image {A : T} {g : P → W} {τ : Partitions W I}
    {S : I → Z} {d : Z}
    (h : S ∈ (TensorClass.push g (scalar d + A)).images τ) :
    ∃ R ∈ (TensorClass.push g A).images τ, S = d • R := by
  obtain ⟨V,rfl⟩ := A.exists_classOf_eq
  rw [← classOf_smul] at h
  obtain ⟨E,box,rfl⟩ := h
  exact ⟨_, ⟨E,box,rfl⟩, (fibreSum E).map_smul d V.weight⟩

/-- Each power image of either model has an image of the other model with the
same annihilating linear forms. The integral vectors need not be identical. -/
theorem image_of_clearing [Fintype I] {X : U} {A A' : T}
    (hA : Clears X A) (hA' : Clears X A') {n : ℕ} {g : P → W}
    {τ : Partitions W I} {S : I → Z}
    (h : S ∈ (TensorClass.push g (n • A)).images τ) :
    ∃ R ∈ (TensorClass.push g (n • A')).images τ,
      ∀ u : I → Z, u ⬝ᵥ S = 0 ↔ u ⬝ᵥ R = 0 := by
  obtain ⟨d,hd,hX⟩ := hA
  obtain ⟨e,he,hX'⟩ := hA'
  have hle : scalar e + A ≤ scalar d + A' := by
    apply reflects_le
    rw [map_add,map_add,Scaling.map_scalar,Scaling.map_scalar,hX,hX',
      ← add_assoc,← add_assoc,add_comm (scalar (ι e)) (scalar (ι d))]
  have hn := nsmul_le_nsmul_right hle n
  rw [nsmul_add,nsmul_add,Scaling.scalar_pow,Scaling.scalar_pow] at hn
  obtain ⟨R,hR,hSR⟩ := unscale_image (hn g τ (scale_image h (e^n)))
  refine ⟨R,hR,fun u => ?_⟩
  have hh := congrArg (fun V => u ⬝ᵥ V) hSR
  calc
    u ⬝ᵥ S = 0 ↔ u ⬝ᵥ ((e^n) • S) = 0 := by simp [dotProduct_smul,he]
    _ ↔ u ⬝ᵥ ((d^n) • R) = 0 := by rw [hh]
    _ ↔ u ⬝ᵥ R = 0 := by simp [dotProduct_smul,hd]

variable {X Y : TensorClass ℚ P} {A A' B B' : TensorClass Z P}

private theorem eventually_of_clearing (hA : Clears X A) (hA' : Clears X A')
    (hB : Clears Y B) (hB' : Clears Y B') (h : Forward.EventuallyDetect A B) :
    Forward.EventuallyDetect A' B' := by
  intro ε he r hr
  filter_upwards [h ε he r hr] with n hn
  intro W g I _ τ S' hS'
  obtain ⟨S,hS,hs⟩ := image_of_clearing hA' hA hS'
  obtain ⟨J,inst,R,len,mem,test⟩ := hn g τ S hS
  choose R' mem' hr' using fun j => image_of_clearing hB hB' (mem j)
  refine ⟨J,inst,R',len,mem',?_⟩
  intro u hu hv
  exact (hs u).mpr (test u hu fun j => (hr' j u).mpr (hv j))

variable [Fintype P]

private theorem matrix_iff_eventually : MatrixCompare A B ↔ Forward.EventuallyDetect A B := by
  rw [matrix_iff_dyadic]
  exact ⟨fun h => Forward.loose_eventually (dyadic_implies_loose h),eventually_implies_dyadic⟩

/-- The choice of integral models on either side has no effect on the order. -/
theorem matrix_iff_clearing (hA : Clears X A) (hA' : Clears X A')
    (hB : Clears Y B) (hB' : Clears Y B') :
    MatrixCompare A B ↔ MatrixCompare A' B' := by
  rw [matrix_iff_eventually,matrix_iff_eventually]
  exact ⟨eventually_of_clearing hA hA' hB hB',eventually_of_clearing hA' hA hB' hB⟩

/-- The two lists of candidate images compose by taking their dependent sum.
Splitting the exponential rate in half pays for all resulting candidates. -/
theorem matrix_trans {C : T} (h : MatrixCompare A B) (k : MatrixCompare B C) :
    MatrixCompare A C := by
  apply matrix_iff_eventually.mpr
  intro ε he r hr
  have he' := half_pos he
  filter_upwards [matrix_iff_eventually.mp h _ he' r hr,
    matrix_iff_eventually.mp k _ he' r hr] with n hn kn
  intro W g I _ τ S hS
  obtain ⟨J,inst,R,len,mem,test⟩ := hn g τ S hS
  choose K kinst V klen kmem ktest using fun j => kn g τ (R j) (mem j)
  refine ⟨Σ j, K j,inferInstance,fun a => V a.1 a.2,?_,fun a => kmem a.1 a.2,?_⟩
  · rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ _ : J, exp (ε / 2 * n) := Finset.sum_le_sum fun j _ => klen j
      _ = (Fintype.card J : ℝ) * exp (ε / 2 * n) := by simp
      _ ≤ exp (ε / 2 * n) * exp (ε / 2 * n) :=
        mul_le_mul_of_nonneg_right len (exp_pos _).le
      _ = exp (ε * n) := by rw [← exp_add]; congr 1; ring
  · intro u hu hv
    exact test u hu fun j => ktest j u hu fun i => hv ⟨j,i⟩

end
end Tensor.Bridge
end

/- ===== Coordinates ===== -/
section
open NumberField Real Filter Finset
namespace Tensor.Arrays
open TensorClass Partitions Bridge Forward
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
local notation "Z" => (𝓞 ℚ)
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

abbrev Words (I : P → Type) (n : ℕ) := Fin n → ∀ p, I p

/-- A comparison with no samples, partitions, or merging. A power is indexed by
n independent tuples of coordinates. Each map sees only the word at one site.
The scalar b/2^d of each copy can be attached to one site. -/
def ArrayCompare (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → Z)
      (b : K → Z) (d : ℕ) (z : Words I n → Z),
      (Fintype.card K : ℝ) ≤ exp (ε*n) ∧ d ≤ H*n ∧
      (∀ j, ‖b j‖ < (2:ℝ)^(H*n)) ∧
      (∀ j p r s, ‖M j p r s‖ < (2:ℝ)^(H*n)) ∧
      ∀ a, ‖(2:Z)^d * ((∏ i, x (a i)) - 2^(c*n) * z a) -
        ∑ j, b j * ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)‖ * (2:ℝ)^(c*n) < 2^d

variable {n : ℕ}

@[instance_reducible] def layout (I : P → Type) (n : ℕ) : Partitions P (Words I n) :=
  Partitions.pi fun _ : Fin n => legs I

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (I p)] in
theorem row_eq (s t : Words I n) (p : P) :
    layout I n p s t ↔ ∀ i, s i p = t i p := by rfl

def readRow (a : P → Words I n) : Words I n := fun i p => a p i p

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (I p)] in
theorem read_repr (a : Words I n) :
    readRow (Forward.repr (layout I n) a) = a := by
  funext i p
  exact (row_eq _ _ _).mp (Forward.repr_rel _ _ p) i

theorem exact_entry (x : (∀ p, I p) → Z) (a : Words I n) :
    Forward.canonical (layout I n) (fun s => ∏ i, x (s i)) (Forward.repr (layout I n) a)
      = ∏ i, x (a i) := by
  classical
  have inj : Function.Injective (Forward.repr (layout I n)) := Function.LeftInverse.injective read_repr
  simp only [Forward.canonical,Finset.sum_filter]
  rw [Finset.sum_eq_single a]
  · simp
  · intro s _ hn
    exact ite_eq_right (fun h => hn (inj h))
  · simp

def live (p : P) (s : Words I n) : Prop := Forward.repr (layout I n) s p = s

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (I p)] in
theorem live_iff (a : P → Words I n) :
    (∀ p, live p (a p)) ↔ Forward.repr (layout I n) (readRow a) = a := by
  have h (p : P) : Forward.repr (layout I n) (readRow a) p = Forward.repr (layout I n) (a p) p :=
    Forward.repr_eq ((row_eq _ _ _).mpr (fun _ => rfl))
  simp only [funext_iff,live,h]

theorem dead_entry (x : (∀ p, I p) → Z) (a : P → Words I n)
    (h : ¬ ∀ p, live p (a p)) :
    Forward.canonical (layout I n) (fun s => ∏ i, x (s i)) a = 0 := by
  have bad : ∀ s, Forward.repr (layout I n) s ≠ a := by
    rintro s rfl
    exact h ((live_iff _).mpr (by rw [read_repr]))
  simp [Forward.canonical,bad]

variable [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

def fillRow (p : P) (r : Fin n → I p) : Words I n :=
  fun i => Function.update (fun t => Classical.arbitrary (I t)) p (r i)

omit [Fintype P] [∀ p, Fintype (I p)] in
theorem fill_eq (p : P) (a : Words I n) :
    layout I n p (fillRow p (fun i => a i p)) a := by
  apply (row_eq _ _ _).mpr
  simp [fillRow]

theorem arrays_of_matrix {x : (∀ p, I p) → Z} {y : (∀ p, J p) → Z}
    (h : MatrixAt (legs I) x (legs J) y) : ArrayCompare x y := by
  intro ε he c
  obtain ⟨H,L⟩ := h ε he c
  refine ⟨H,?_⟩
  filter_upwards [L] with n hn
  obtain ⟨K,inst,V,b,d,z,cnt,den,bnd,maps,low⟩ := hn
  choose M bound vis eq using maps
  let m (j : K) (p : P) (r : Fin n → I p) (s : Fin n → J p) :=
    M j p (Forward.repr (layout I n) (fillRow p r) p) (fillRow p s)
  refine ⟨K,inst,m,b,d,fun a => z (Forward.repr (layout I n) a),
    cnt,den,bnd,fun j p r s => bound _ _ _ _,?_⟩
  intro a
  have ex (j : K) : (∑ s : Words J n,
      (∏ p, m j p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)) =
      V j (Forward.repr (layout I n) a) := by
    rw [eq]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    unfold m
    rw [Forward.repr_eq (fill_eq p a)]
    exact vis _ _ _ _ _ (fill_eq p s)
  simp only [ex]
  rw [← exact_entry x a]
  exact low _

omit [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)] in
theorem matrix_of_arrays {x : (∀ p, I p) → Z} {y : (∀ p, J p) → Z}
    (h : ArrayCompare x y) : MatrixAt (legs I) x (legs J) y := by
  classical
  intro ε he c
  obtain ⟨H,L⟩ := h ε he c
  refine ⟨H,?_⟩
  filter_upwards [L] with n hn
  obtain ⟨K,inst,M,b,d,z,cnt,den,bnd,ub,low⟩ := hn
  let m (j : K) (p : P) (r : Words I n) (s : Words J n) :=
    if live p r then M j p (fun i => r i p) (fun i => s i p) else 0
  let V (j : K) (a : P → Words I n) :=
    ∑ s : Words J n, (∏ p, m j p (a p) s) * ∏ i, y (s i)
  let w (a : P → Words I n) := if ∀ p, live p (a p) then z (readRow a) else 0
  refine ⟨K,inst,V,b,d,w,cnt,den,bnd,?_,?_⟩
  · intro j
    refine ⟨m j,?_,?_,fun _ => rfl⟩
    · intro p r s
      unfold m
      split
      · exact ub _ _ _ _
      · simp
    · intro p r s t e
      have hv : (fun i => s i p) = fun i => t i p := funext ((row_eq _ _ _).mp e)
      simp only [m,hv]
  · intro a
    change ‖(2:Z)^d * (Forward.canonical (layout I n) (fun s => ∏ i, x (s i)) a -
      2^(c*n) * w a) - ∑ j, b j * V j a‖ * (2:ℝ)^(c*n) < 2^d
    by_cases ok : ∀ p, live p (a p)
    · have entry := exact_entry x (readRow a)
      rw [(live_iff a).mp ok] at entry
      rw [entry]
      unfold w
      rw [ite_eq_left ok]
      simp only [V,m,ok,ite_true]
      exact low (readRow a)
    · obtain ⟨p,hp⟩ := not_forall.mp ok
      have hv (j : K) : V j a = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        rw [Finset.prod_eq_zero (mem_univ p) (by simp [m,hp]),zero_mul]
      rw [dead_entry x a ok]
      simp [w,ok,hv]

theorem array_iff_matrix (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) :
    ArrayCompare x y ↔ MatrixCompare (tensor x) (tensor y) :=
  (show ArrayCompare x y ↔ MatrixAt (legs I) x (legs J) y from
    ⟨matrix_of_arrays, arrays_of_matrix⟩).trans (matrix_at_iff _ _ _ _)

end
end Tensor.Arrays
end

/- ===== Ordinary ===== -/
section
open NumberField Finset
namespace Tensor.Arrays
open TensorClass Bridge Scaling
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

local instance inhabitedBlocks {S : Type} [Nonempty S] {D : S → P → Type}
    [∀ i p, Nonempty (D i p)] (p : P) : Nonempty (Σ i, D i p) :=
  let i := Classical.arbitrary S
  ⟨⟨i,Classical.arbitrary (D i p)⟩⟩

/-- The array definition. All index sets are ordinary nonempty finite sets.
No predicate from the weighted spectrum or the sample model occurs here. -/
structure Point (W : Family ℚ P) : Prop where
  nonneg : ∀ (I : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] (x : (∀ p, I p) → ℚ),
    0 ≤ W I x
  unit : W (fun _ => Unit) (fun _ => 1) = 1
  zero : W (fun _ => Unit) (fun _ => 0) = 0
  restricts : W.Restricts
  kron : ∀ (I J : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)]
    (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ),
    W (fun p => I p × J p) (fun a =>
      x (fun p => (a p).1) * y (fun p => (a p).2)) = W I x * W J y
  blocks : ∀ (S : Type) [Fintype S] [Nonempty S] (D : S → P → Type)
    [∀ i p, Fintype (D i p)] [∀ i p, Nonempty (D i p)]
    (u : ∀ i, (∀ p, D i p) → ℚ) (v : (∀ p, Σ i, D i p) → ℚ),
    (∀ i a, u i a = v (fun p => ⟨i,a p⟩)) →
    (∀ b, v b ≠ 0 → ∀ p q, (b p).1 = (b q).1) →
    W (fun p => Σ i, D i p) v = ∑ i, W (D i) (u i)
  modular : ∀ (I J : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)]
    (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z),
    ArrayCompare x y → W I (ι ∘ x) ≤ W J (ι ∘ y)

def evaluate (F : Functional Z P) : Family ℚ P :=
  fun _ _ _ u => extend F (tensor u)

theorem singleton_tensor (c : ℚ) :
    tensor (I := fun _ : P => Unit) (fun _ => c) = scalar c := by
  refine classOf_congr (Equiv.ofUnique (P → Unit) Unit) (fun _ => rfl) ?_
  intro p s t
  exact ⟨fun _ => Subsingleton.elim _ _,fun _ => trivial⟩

variable [Nonempty P]

theorem evaluate_point (F : Functional Z P) (hF : F.ghzRate (id : P → P) = 1) :
    Point (evaluate F) := by
  have g := rational_of_normalized F hF
  refine ⟨fun _ _ _ _ => extend_nonneg _ _,?_,?_,?_,?_,?_,?_⟩
  · unfold evaluate
    rw [singleton_tensor]
    exact (extend F).map_zero_eq_one
  · unfold evaluate
    rw [singleton_tensor]
    exact g.zero
  · intro I J _ _ _ _ u v M e
    exact Tensor.Exact.restrict_le F hF M e
  · intro I J _ _ _ _ u v
    unfold evaluate
    rw [tensor_kron,AddChar.map_add_eq_mul]
  · intro S _ _ D _ _ u v eq supp
    exact extend_block_sum F hF u v eq supp
  · intro I J _ _ _ _ u v h
    exact g.respects _ _ ⟨tensor u,tensor v,self_model _,self_model _,(array_iff_matrix u v).mp h⟩

theorem normalized_of_point {W : Family ℚ P} (h : Point W) :
    ∃ F : Functional Z P, F.ghzRate (id : P → P) = 1 ∧ evaluate F = W := by
  obtain ⟨G,⟨mono,ag⟩,_⟩ := Family.lift h.restricts
  have nn (X) : 0 ≤ G X := by
    rw [← eval_square mono X]
    unfold Square.toClass
    rw [ag]
    exact h.nonneg _ _
  have unit : G 0 = 1 := by
    change G (scalar 1) = 1
    rw [← singleton_tensor,ag,h.unit]
  have zero : G (scalar 0) = 0 := by rw [← singleton_tensor,ag,h.zero]
  have k : KronLaw G := by
    intro I J _ _ _ _ u v
    rw [ag,ag,ag]
    exact h.kron I J u v
  have b : BlockLaw G := by
    intro S _ _ D _ _ u v eq supp
    simp only [ag]
    exact h.blocks S D u v eq supp
  have bin : G (ghz Bool) = 2 := by
    have he : classOf ((⊤ : Partitions P Unit).prod (⊥ : Partitions P Bool))
        (fun _ => (1:ℚ)) = ghz Bool := by
      refine classOf_congr (Equiv.punitProd Bool) (fun _ => rfl) ?_
      intro p s t
      exact ⟨fun e => ⟨trivial,e⟩, fun e => e.2⟩
    rw [← he]
    have e := sums_of_block mono b (⊤ : Partitions P Unit) (fun _ : Bool => fun _ => (1:ℚ))
    change _ = ∑ _ : Bool, G 0 at e
    simpa [unit] using e
  let f : AddChar (TensorClass ℚ P) ℝ :=
    { toFun := G, map_zero_eq_one' := unit, map_add_eq_mul' := add_of_kron mono k }
  have r : ModularPoint MatrixCompare (fun x => G (TensorClass.map ι x)) := by
    refine ⟨fun _ => nn _,?_,?_,?_,?_,fun _ _ e => mono (map_mono e),?_,?_⟩
    · rw [map_zero,unit]
    · rw [Scaling.map_scalar,map_zero,zero]
    · intro X Y
      rw [map_add,add_of_kron mono k]
    · rw [map_ghz,bin]
    · intro S Ω _ _ _ κ μ
      exact sums_of_block mono b κ (fun i => ι ∘ μ i)
    · intro A B hab
      have e : MatrixCompare (square A).toClass (square B).toClass :=
        matrix_trans (matrix_of_simulation (square_le A))
          (matrix_trans hab (matrix_of_simulation (le_square B)))
      have hh := (array_iff_matrix (I := fun _ => Fin ((square A).n+1))
        (J := fun _ => Fin ((square B).n+1)) (square A).entries (square B).entries).mpr e
      apply le_trans (mono (map_mono (le_square A)))
      apply le_trans _ (mono (map_mono (square_le B)))
      change G (tensor (I := fun _ => Fin ((square A).n+1)) (ι ∘ (square A).entries)) ≤
        G (tensor (I := fun _ => Fin ((square B).n+1)) (ι ∘ (square B).entries))
      rw [ag,ag]
      exact h.modular _ _ _ _ hh
  obtain ⟨F,n,eq⟩ := (matrix_iff_normalized _).mp r
  have eg : f = extend F := extend_unique F f fun A => (eq A).symm
  refine ⟨F,n,?_⟩
  funext I _ _ u
  unfold evaluate
  rw [← eg]
  exact ag _ u

omit [Nonempty P] in
theorem evaluate_injective : Function.Injective (evaluate (P := P)) := by
  intro F G h
  have e : ⇑(extend F) = ⇑(extend G) := by
    apply ext_square (extend_mono F) (extend_mono G)
    intro a
    exact congrArg (fun v : Family ℚ P => v (fun _ => Fin (a.n+1)) a.entries) h
  refine DFunLike.ext _ _ fun A => ?_
  simpa using congrFun e (TensorClass.map ι A)

/-- The two spectra on a fixed finite site set, in their own coordinates. -/
def ordinaryEquiv (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    {F : Functional Z P // F.ghzRate (id : P → P) = 1} ≃
      {W : Family ℚ P // Point W} :=
  Equiv.ofBijective (fun F => ⟨evaluate F.val,evaluate_point F.val F.property⟩) (by
    constructor
    · intro F G h
      exact Subtype.ext (evaluate_injective (congrArg Subtype.val h))
    · intro W
      obtain ⟨F,n,h⟩ := normalized_of_point W.property
      exact ⟨⟨F,n⟩,Subtype.ext h⟩)

theorem point_iff_unique (W : Family ℚ P) :
    Point W ↔ ∃! F : Functional Z P, F.ghzRate (id : P → P) = 1 ∧ evaluate F = W := by
  constructor
  · intro h
    obtain ⟨F,n,e⟩ := normalized_of_point h
    exact ⟨F,⟨n,e⟩,fun _ hb => evaluate_injective (hb.2.trans e.symm)⟩
  · rintro ⟨F,⟨n,rfl⟩,_⟩
    exact evaluate_point F n

def IsPower (F : Functional Z P) (W : Family ℚ P) (a : ℝ) : Prop :=
  ∀ (I : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    (u : (∀ p, I p) → ℚ), evaluate F I u = W I u ^ a

/-- Every positive scale admits a unique normalized ordinary array evaluation. -/
theorem unique_ordinary_point (F : Functional Z P) (ha : 0 < F.ghzRate (id : P → P)) :
    ∃! W : Family ℚ P, Point W ∧ IsPower F W (F.ghzRate (id : P → P)) := by
  obtain ⟨f,⟨hf,eq⟩,_⟩ := unique_rational_point F ha
  obtain ⟨G,n,rfl⟩ := (rational_iff_normalized f).mp hf
  refine ⟨evaluate G,⟨evaluate_point G n,fun _ _ _ u => eq (tensor u)⟩,?_⟩
  rintro W ⟨h,e⟩
  funext I _ _ u
  exact (Real.rpow_left_inj (h.nonneg I u) ((evaluate_point G n).nonneg I u) ha.ne').mp
    ((e I u).symm.trans (eq (tensor u)))

/-- The converse for any prescribed positive exponent. -/
theorem ordinary_power {W : Family ℚ P} (h : Point W) {a : ℝ} (ha : 0 < a) :
    ∃! F : Functional Z P, F.ghzRate (id : P → P) = a ∧ IsPower F W a := by
  obtain ⟨G,n,rfl⟩ := normalized_of_point h
  obtain ⟨F,⟨ha',e⟩,_⟩ := rational_power (rational_of_normalized G n) ha
  refine ⟨F,⟨ha',fun _ _ _ u => e (tensor u)⟩,?_⟩
  rintro H ⟨_,hh⟩
  apply evaluate_injective
  funext I _ _ u
  exact (hh I u).trans (e (tensor u)).symm

end
end Tensor.Arrays
end

-- Standard axiom audit for the critical steps and endpoints.
