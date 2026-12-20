/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/-
The modular spectral point in ordinary array coordinates.
Compare Definition 5.1 of Arithmetic tensor geometry (see README).
AI-generated research code, 2026-12-19. See LICENSE and NOTICE.
-/
public import Spectrum

@[expose] public section

/- ===== Paper ===== -/
section
open NumberField Real Filter Finset
namespace Tensor.Paper
open TensorClass Arrays Bridge
noncomputable section
local notation "Z" => (𝓞 ℚ)

def rho : Z →+* ℝ := (Int.castRingHom ℝ).comp Rat.ringOfIntegersEquiv.toRingHom

theorem rho_norm (x : Z) : ‖x‖ = |rho x| := by
  rw [norm_intEquiv]
  simp [rho]

def Height (h : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 2^h ∧ ∃ d : ℕ, d ≤ h ∧ ∃ t : Z, (2:ℝ)^d * x = rho t

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

/-- The two-error test with entrywise dyadic maps, written in ordinary coordinates.
The sum over K is the expansion of a local restriction of a direct sum. -/
def Compare (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
      (z : Words I n → Z),
      (Fintype.card K : ℝ) ≤ (2:ℝ)^(ε*n) ∧
      (∀ j p r s, Height (H*n) (M j p r s)) ∧
      ∀ a, |(∏ i, rho (x (a i))) -
        (∑ j, ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, rho (y (s i))) -
        2^(c*n) * rho (z a)| ≤ ((2:ℝ)^(c*n))⁻¹

end
end Tensor.Paper
end

/- ===== ToPaper ===== -/
section
open NumberField Real Filter Finset
namespace Tensor.Paper
open TensorClass Arrays Bridge
noncomputable section
local notation "Z" => (𝓞 ℚ)

private lemma scaled_height {d h : ℕ} {b m : Z} (hd : d ≤ h)
    (hb : ‖b‖ < (2:ℝ)^h) (hm : ‖m‖ < (2:ℝ)^h) :
    Height (2*h) ((rho b / 2^d) * rho m) := by
  rw [rho_norm] at hb hm
  refine ⟨?_,d,by omega,b*m,?_⟩
  · rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^d),
      two_mul,pow_add]
    have h1 : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    exact mul_le_mul ((div_le_self (abs_nonneg _) h1).trans hb.le)
      hm.le (abs_nonneg _) (by positivity)
  · rw [← mul_assoc,mul_div_cancel₀ _ (by positivity),map_mul]

private lemma plain_height {h : ℕ} {m : Z} (hm : ‖m‖ < (2:ℝ)^h) :
    Height (2*h) (rho m) := by
  rw [rho_norm] at hm
  exact ⟨hm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    0, by omega,m,by simp⟩

private lemma low_bound {X Y z : Z} {d e : ℕ}
    (h : ‖(2:Z)^d * (X - 2^e * z) - Y‖ * (2:ℝ)^e < 2^d) :
    |rho X - rho Y / 2^d - 2^e * rho z| ≤ ((2:ℝ)^e)⁻¹ := by
  simp only [rho_norm,map_sub,map_mul,map_pow,map_ofNat] at h
  have hd : 0 < (2:ℝ)^d := by positivity
  have eq : 2^d * (rho X - rho Y / 2^d - 2^e * rho z) =
      2^d * (rho X - 2^e * rho z) - rho Y := by
    field_simp
    ring
  rw [← eq,abs_mul,abs_of_pos hd,mul_assoc] at h
  rw [← one_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_iff_right₀ hd).mp (by simpa using h.le)

variable {P : Type} [Fintype P] [DecidableEq P]

private lemma prod_scaled (p₀ : P) (m : P → Z) (r : ℝ) :
    (∏ p, if p = p₀ then r * rho (m p) else rho (m p)) = r * rho (∏ p, m p) := by
  have eq (p) : (if p = p₀ then r * rho (m p) else rho (m p)) =
      (if p = p₀ then r else 1) * rho (m p) := by split <;> simp
  simp only [eq,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,map_prod]

variable {I J : P → Type} [∀ p, Fintype (J p)]

/-- Attach each copy's scalar to a fixed leg. This doubles the height
bound, preserves the requested accuracy, and converts the copy budget
from the natural exponential to powers of two. -/
theorem of_arrays [Nonempty P] {x : (∀ p, I p) → Z} {y : (∀ p, J p) → Z}
    (h : ArrayCompare x y) : Compare x y := by
  intro ε he c _
  obtain ⟨H,hH⟩ := h (log 2 * ε) (by positivity) c
  refine ⟨2*H,?_⟩
  filter_upwards [hH] with n hn
  obtain ⟨K,inst,M,b,d,z,count,hd,hb,hm,err⟩ := hn
  let p₀ : P := Classical.arbitrary P
  let N (j : K) (p : P) (r : Fin n → I p) (s : Fin n → J p) :=
    if p = p₀ then (rho (b j) / 2^d) * rho (M j p r s) else rho (M j p r s)
  refine ⟨K, inst, N, z, ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (by norm_num),← mul_assoc]
    exact count
  · intro j p r s
    rw [mul_assoc]
    unfold N
    split
    · exact scaled_height hd (hb j) (hm j p r s)
    · exact plain_height (hm j p r s)
  · intro a
    have low := low_bound (err a)
    rw [map_prod] at low
    have hs : (∑ j, ∑ s : Words J n,
          (∏ p, N j p (fun i => a i p) (fun i => s i p)) * ∏ i, rho (y (s i))) =
        rho (∑ j, b j * ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)) / 2^d := by
      rw [map_sum,sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul,map_sum,Finset.mul_sum,sum_div]
      refine sum_congr rfl fun s _ => ?_
      unfold N
      rw [prod_scaled p₀ (fun p => M j p (fun i => a i p) (fun i => s i p))]
      simp only [map_mul,map_prod]
      ring
    rw [hs]
    exact low

end
end Tensor.Paper
end

/- ===== FromPaper ===== -/
section
open NumberField Real Filter Finset

namespace Tensor.Paper
open Arrays
noncomputable section
local notation "Z" => (𝓞 ℚ)

private theorem clear_height {h : ℕ} {x : ℝ} (hx : Height h x) :
    ∃ m : Z, rho m = (2:ℝ)^h * x ∧ ‖m‖ ≤ (2:ℝ)^(2*h) := by
  obtain ⟨bound,d,hd,t,ht⟩ := hx
  let m := (2:Z)^(h-d) * t
  have e : rho m = (2:ℝ)^h * x := by
    simp only [m,map_mul,map_pow,map_ofNat,← ht,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]
  refine ⟨m,e,?_⟩
  rw [rho_norm,e,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^h),two_mul,pow_add]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

private theorem strict_error {X Y z : ℝ} {n c d : ℕ} (hn : 0 < n)
    (e : |X - Y - 2^((c+1)*n) * z| ≤ ((2:ℝ)^((c+1)*n))⁻¹) :
    |2^d * (X - 2^(c*n) * (2^n * z)) - 2^d * Y| * (2:ℝ)^(c*n) < 2^d := by
  have lt : (2:ℝ)^(c*n) < 2^((c+1)*n) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c) hn)
  have lt' : |X - Y - 2^((c+1)*n) * z| < ((2:ℝ)^(c*n))⁻¹ :=
    e.trans_lt (by simpa only [one_div] using one_div_lt_one_div_of_lt (by positivity) lt)
  have eq : 2^d * (X - 2^(c*n) * (2^n * z)) - 2^d * Y =
      2^d * (X - Y - 2^((c+1)*n) * z) := by
    rw [Nat.add_mul,one_mul,pow_add]
    ring
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^d),mul_assoc]
  apply (mul_lt_of_lt_one_right (by positivity))
  rw [← lt_div_iff₀ (by positivity),one_div]
  exact lt'

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (J p)]

/-- Clear every dyadic entry with the same factor at each site. Request one
extra bit of precision per copy before passing to the strict error bound. -/
theorem to_arrays {x : (∀ p, I p) → Z} {y : (∀ p, J p) → Z}
    (h : Compare x y) : ArrayCompare x y := by
  intro ε he c
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨H,hH⟩ := h (ε/log 2) (by positivity) (c+1) (Nat.succ_pos _)
  let L := H * Fintype.card P + 2*H + 1
  refine ⟨L,?_⟩
  filter_upwards [hH,eventually_gt_atTop 0] with n hn hn0
  obtain ⟨K,inst,M,z,cardK,bounds,err⟩ := hn
  choose N eq bound using fun j p r s => clear_height (bounds j p r s)
  let d := H*n * Fintype.card P
  have hL : 2*(H*n) < L*n := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by unfold L; omega) hn0
  refine ⟨K,inst,N,fun _ => 1,d,fun a => 2^n * z a,?_,?_,?_,?_,?_⟩
  · apply cardK.trans_eq
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    field_simp
  · unfold d
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right n (by unfold L; omega)
  · intro j
    rw [rho_norm,map_one,abs_one]
    exact one_lt_pow₀ (by norm_num) (by omega)
  · intro j p r s
    exact (bound j p r s).trans_lt (pow_lt_pow_right₀ (by norm_num) hL)
  · intro a
    rw [rho_norm]
    simp only [map_mul,map_sum,map_prod,map_sub,map_pow,map_ofNat,one_mul,
      eq,prod_mul_distrib,prod_const,card_univ,← pow_mul,mul_assoc,← Finset.mul_sum]
    rw [← mul_assoc H n (Fintype.card P)]
    exact strict_error (d := d) hn0 (err a)

end
end Tensor.Paper
end

/- ===== ZeroScale ===== -/
section
/-!
The endpoint at GHZ rate zero. A tensor is declared null when it is
simulated by the zero scalar. This formulation respects cancellation
among samples, including samples with nonzero individual weights.
-/

open Real NumberField Finset
namespace Tensor.Arrays
open TensorClass Bridge Scaling
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
local notation "T" => (TensorClass Z P)

/-- Taking one entry is an exact binary restriction. -/
theorem entry_le {I : P → Type} [∀ p, Fintype (I p)] (u : (∀ p, I p) → Z)
    (i : ∀ p, I p) : scalar (u i) ≤ tensor u := by
  refine (IsSimulatedBy.of_injective (κ := ⊤) (κ' := legs I) (h := fun _ : Unit => i)
    (μ := fun _ => u i) (ν := u) (Function.injective_of_subsingleton _) (fun _ _ => rfl)
    ?_ (fun _ _ _ _ _ _ => trivial)).classOf_le
  intro t _ near
  refine ⟨(),funext fun p => ?_⟩
  obtain ⟨_,⟨_,_,rfl⟩,h⟩ := near p
  exact Eq.symm h

section
variable [Nonempty P]
omit [DecidableEq P] in
private theorem all_le_one (F : Functional Z P) (hz : F.ghzRate (id : P → P) = 0)
    (X : T) : F X ≤ 1 := by
  classical
  obtain ⟨t,rfl⟩ := X.exists_classOf_eq
  let μ (i : t.Ω) : t.Ω → Z := Pi.single i (t.weight i)
  have split : t.weight = ∑ i, μ i := by
    funext s
    rw [Finset.sum_apply]
    exact (Fintype.sum_pi_single s t.weight).symm
  have h := F.apply_sum_le (id : P → P) univ (κ := t.partitions) (μ := μ)
    (b := 1) zero_le_one (by
      intro i _
      rw [Functional.comap_id]
      refine (F.isAsympMonotone.monotone (IsSimulatedBy.single i (t.weight i)).classOf_le).trans ?_
      by_cases hi : t.weight i = 0
      · simpa [hi, scalar] using (show F (scalar 0) ≤ 1 from
          le_trans (F.apply_scalar_le 0) (by simp))
      exact (apply_scalar F hi).le)
  rw [split]
  simpa only [Functional.comap_id,hz,zero_mul,exp_zero,one_mul] using h

/-- At rate zero the sample sum costs no factor. A single nonzero entry
attains the resulting upper bound of one. -/
theorem evaluate_zero_scale (F : Functional Z P) (hz : F.ghzRate (id : P → P) = 0)
    (I : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] (u : (∀ p, I p) → ℚ) :
    evaluate F I u = if u = 0 then 0 else 1 := by
  classical
  unfold evaluate tensor
  by_cases h : u = 0
  · rw [ite_eq_left h, h]
    rw [extend_of_clearing F _ _ (0 : (∀ p, I p) → Z) (one_ne_zero : (1:ℚ) ≠ 0) (by simp)]
    have hz' : F (scalar 0) = 0 :=
      le_antisymm (by simpa using F.apply_scalar_le 0) (F.nonneg _)
    simpa [F.apply_add,hz'] using congrArg F (classOf_smul
      (κ := legs I) (μ := (0 : (∀ p, I p) → Z)) 0)
  rw [ite_eq_right h]
  obtain ⟨d,ν,hd,hν⟩ := clear_weights u
  have hd' : ι d ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hd
  rw [extend_of_clearing F _ _ ν hd' hν]
  refine le_antisymm (all_le_one F hz _) ?_
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have ne : ν i ≠ 0 := by
    intro eq
    have h' := hν i
    rw [eq,map_zero] at h'
    exact mul_ne_zero hd' hi h'.symm
  exact (apply_scalar F ne).ge.trans (F.isAsympMonotone.monotone (entry_le ν i))

theorem zero_scale_unique (F G : Functional Z P)
    (hf : F.ghzRate (id : P → P) = 0) (hg : G.ghzRate (id : P → P) = 0) :
    F = G := by
  apply evaluate_injective
  funext I _ _ u
  rw [evaluate_zero_scale F hf,evaluate_zero_scale G hg]

end

section Support
open scoped Pointwise

omit [Fintype P] [DecidableEq P] in
private theorem scalar_image (c : Z) :
    (fun _ : Unit => c) ∈ (push id (scalar c : T)).images (⊤ : Partitions P Unit) := by
  rw [push_id]
  refine ⟨Set.univ,fun _ _ => trivial,?_⟩
  funext s
  simp [fibreSum_apply]

omit [Fintype P] [DecidableEq P] in
private theorem zero_image {X : T} (h : X ≤ scalar 0) {u : Unit → Z}
    (hu : u ∈ (push id X).images (⊤ : Partitions P Unit)) : u = 0 := by
  have h' := h id (⊤ : Partitions P Unit) hu
  rw [push_id] at h'
  obtain ⟨_,_,rfl⟩ := h'
  funext s
  simp [fibreSum_apply]

omit [Fintype P] [DecidableEq P] in
private theorem scalar_nonzero {c : Z} (hc : c ≠ 0) : ¬(scalar c : T) ≤ scalar 0 := by
  intro le
  exact hc (congrFun (zero_image le (scalar_image _)) ())

private theorem null_le {I : P → Type} [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] :
    tensor (0 : (∀ p, I p) → Z) ≤ scalar 0 := by
  classical
  let i : ∀ p, I p := fun p => Classical.arbitrary (I p)
  simpa [tensor] using (IsSimulatedBy.single (κ := legs I) i (0:Z)).classOf_le

private theorem extract {X : T} (h : ¬ X ≤ scalar 0) : ∃ c : Z, c ≠ 0 ∧ scalar c ≤ X := by
  obtain ⟨a,h₁,h₂⟩ := exists_square X
  have he : a.entries ≠ 0 := by
    intro e
    apply h
    apply h₁.trans
    rw [Square.toClass,e]
    exact null_le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact ⟨_,hi,(entry_le (I := fun _ => Fin (a.n+1)) a.entries i).trans h₂⟩

private theorem annihilate (X : T) : scalar 0 + X ≤ scalar 0 := by
  obtain ⟨a,h,_⟩ := exists_square X
  refine (add_le_add le_rfl h).trans ?_
  rw [Square.toClass, tensor, ← classOf_smul, zero_smul]
  exact null_le

private def indicator (X : T) : ℝ := by
  classical
  exact if X ≤ scalar 0 then 0 else 1

omit [Fintype P] [DecidableEq P] in
private theorem indicator_zero : indicator (0 : T) = 1 := by
  change indicator (scalar 1 : T) = 1
  simp [indicator,scalar_nonzero one_ne_zero]

private theorem indicator_add (X Y : T) : indicator (X+Y) = indicator X * indicator Y := by
  by_cases hx : X ≤ scalar 0
  · have h := (add_le_add hx le_rfl).trans (annihilate Y)
    simp [indicator,h,hx]
  by_cases hy : Y ≤ scalar 0
  · have h := (add_le_add hy le_rfl).trans (annihilate X)
    rw [add_comm]
    simp [indicator,h,hy]
  obtain ⟨c,hc,hc'⟩ := extract hx
  obtain ⟨d,hd,hd'⟩ := extract hy
  have h : ¬ X + Y ≤ scalar 0 := by
    intro h
    have le := add_le_add hc' hd'
    rw [← scalar_mul] at le
    exact scalar_nonzero (mul_ne_zero hc hd) (le.trans h)
  simp [indicator,h,hx,hy]

omit [Fintype P] [DecidableEq P] in
private theorem indicator_nonneg (X : T) : 0 ≤ indicator X := by
  unfold indicator
  split <;> simp

private theorem bound_powers {B : Set (T × ℝ)}
    (bounds : ∀ q ∈ B, indicator q.1 ≤ exp q.2) (k : ℕ) :
    ∀ q ∈ k • B, indicator q.1 ≤ exp q.2 := by
  induction k with
  | zero => simp [indicator_zero]
  | succ k ih =>
    rw [succ_nsmul]
    rintro _ ⟨p,hp,q,hq,rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, indicator_add, exp_add]
    exact mul_le_mul (ih p hp) (bounds q hq) (indicator_nonneg _) (exp_nonneg _)

/-- If the target bound were negative on the log scale, then all
admissible rows at a sufficiently large power would be null.
Testing the scalar image of a nonzero entry by 1 rules this out. -/
private theorem indicator_tests : BoundedMonotone (indicator (P := P)) := by
  refine ⟨indicator_nonneg,?_⟩
  intro p B _ det bounds
  by_cases hp : p.1 ≤ scalar 0
  · simp [indicator,hp,(exp_pos _).le]
  rw [indicator, ite_eq_right hp, one_le_exp_iff]
  by_contra! neg
  let ε := -p.2 / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨D,H⟩ := det ε he 1 one_pos
  obtain ⟨k,hk⟩ := exists_nat_gt (D / ε)
  have small : k * p.2 + (ε * k + D) < 0 := by
    have h := (div_lt_iff₀ he).mp hk
    unfold ε at *
    linarith
  obtain ⟨c,hc,hcx⟩ := extract hp
  have multi := nsmul_le_nsmul_right hcx k
  rw [scalar_pow] at multi
  let τ := (⊤ : Partitions P Unit)
  have image := multi id τ (scalar_image _)
  obtain ⟨J,_,q,R,_,hq,hR,test⟩ := H k id τ _ image
  have hu : mass (1 : Unit → Z) ≤ exp (1 * k) := by
    simp [mass,house]
  have kill (j : J) (cheap : (q j).2 ≤ k * p.2 + (ε*k+D)) :
      (1 : Unit → Z) ⬝ᵥ R j = 0 := by
    have hj := bound_powers bounds k (q j) (hq j)
    have below : (q j).1 ≤ scalar 0 := by
      by_contra hn
      rw [indicator, ite_eq_right hn, one_le_exp_iff] at hj
      linarith
    rw [zero_image below (hR j)]
    simp
  exact pow_ne_zero k hc (by simpa [dotProduct] using test _ hu kill)

private def supportFunctional (P : Type) [Fintype P] [DecidableEq P] : Functional Z P where
  toFun := indicator
  map_zero_eq_one' := indicator_zero
  map_add_eq_mul' := indicator_add
  isAsympMonotone' := (comparison_iff indicator).mpr indicator_tests

/-- On every finite nonempty site set there is exactly one functional of rate zero. -/
theorem exists_unique_zero_scale [Nonempty P] :
    ∃! F : Functional Z P, F.ghzRate (id : P → P) = 0 := by
  let F := supportFunctional P
  have hf : F.ghzRate (id : P → P) = 0 := by
    rw [Functional.ghzRate, Functional.comap_id]
    change logb 2 (indicator (ghz Bool : T)) = 0
    unfold indicator
    split <;> simp
  exact ⟨F,hf,fun G hg => zero_scale_unique G F hg hf⟩

end Support
end
end Tensor.Arrays
end

/- ===== PaperEnd ===== -/
section
open NumberField Real Filter Finset
namespace Tensor.Paper
open TensorClass Arrays Bridge
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

local instance nonemptyBlocks {S : Type} [Nonempty S] {D : S → P → Type}
    [∀ i p, Nonempty (D i p)] (p : P) : Nonempty (Σ i, D i p) :=
  let i := Classical.arbitrary S
  ⟨⟨i,Classical.arbitrary (D i p)⟩⟩

/-- The array definition. All index sets are ordinary nonempty finite sets.
No predicate from the weighted spectrum or the sample model occurs here. -/
structure ModularPoint (W : Family ℚ P) : Prop where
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
    Compare x y → W I (ι ∘ x) ≤ W J (ι ∘ y)

/-- The paper comparison, integral binary images and the annihilator test
are equivalent pairwise on arrays before any functionals are introduced. -/
theorem compare_iff_tests {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)]
    [∀ p, Fintype (J p)] [∀ p, Nonempty (J p)] (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) :
    Compare x y ↔ Forward.EventuallyDetect (tensor x) (tensor y) := by
  refine (show Compare x y ↔ ArrayCompare x y from ⟨to_arrays,of_arrays⟩).trans ?_
  rw [array_iff_matrix,matrix_iff_dyadic]
  exact ⟨fun h => Forward.loose_eventually (dyadic_implies_loose h),eventually_implies_dyadic⟩

theorem modular_iff_point (W : Family ℚ P) : ModularPoint W ↔ Point W := by
  constructor
  · intro h
    exact ⟨h.nonneg,h.unit,h.zero,h.restricts,h.kron,h.blocks,
      fun _ _ _ _ _ _ _ _ e => h.modular _ _ _ _ (of_arrays e)⟩
  · intro h
    exact ⟨h.nonneg,h.unit,h.zero,h.restricts,h.kron,h.blocks,
      fun _ _ _ _ _ _ _ _ e => h.modular _ _ _ _ (to_arrays e)⟩

/-- Exact normalized correspondence with the weighted functionals. -/
theorem normalized_iff (W : Family ℚ P) :
    ModularPoint W ↔ ∃! F : Functional Z P, F.ghzRate (id : P → P) = 1 ∧ evaluate F = W :=
  (modular_iff_point W).trans (point_iff_unique W)

/-- Every positive-scale functional comes from a unique modular spectral point. -/
theorem unique_modular (F : Functional Z P) (ha : 0 < F.ghzRate (id : P → P)) :
    ∃! W : Family ℚ P, ModularPoint W ∧ IsPower F W (F.ghzRate (id : P → P)) := by
  simp only [modular_iff_point]
  exact unique_ordinary_point F ha

/-- Every positive power of a modular spectral point lifts to a unique functional. -/
theorem unique_power {W : Family ℚ P} (h : ModularPoint W) {a : ℝ} (ha : 0 < a) :
    ∃! F : Functional Z P, F.ghzRate (id : P → P) = a ∧ IsPower F W a :=
  ordinary_power ((modular_iff_point W).mp h) ha

/-- A point with its positive exponent, or the single zero-scale case. -/
abbrev Parameters (P : Type) [Fintype P] [DecidableEq P] :=
  Option ({W : Family ℚ P // ModularPoint W} × {a : ℝ // 0 < a})

def Represents (F : Functional Z P) (p : Parameters P) : Prop :=
  match p with
  | none => F.ghzRate (id : P → P) = 0
  | some (W,a) => F.ghzRate (id : P → P) = a.val ∧ IsPower F W.val a.val

theorem unique_functional (p : Parameters P) : ∃! F : Functional Z P, Represents F p := by
  rcases p with _ | ⟨W,a⟩
  · exact exists_unique_zero_scale
  · exact unique_power W.property a.property

theorem unique_parameters (F : Functional Z P) : ∃! p : Parameters P, Represents F p := by
  let a := F.ghzRate (id : P → P)
  rcases (F.ghzRate_nonneg (id : P → P)).eq_or_lt with hz|ha
  · refine ⟨none,hz.symm,?_⟩
    rintro (_|⟨W,b⟩) h
    · rfl
    · exact False.elim (b.property.ne (hz.trans h.1))
  · obtain ⟨W,⟨hw,e⟩,uniq⟩ := unique_modular F ha
    refine ⟨some (⟨W,hw⟩,⟨a,ha⟩),⟨rfl,e⟩,?_⟩
    rintro (_|⟨V,b⟩) h
    · exact False.elim (ha.ne' h)
    · have hb : b.val = a := h.1.symm
      have e' : IsPower F V.val b.val := h.2
      rw [hb] at e'
      have eq : V.val = W := uniq V.val ⟨V.property,e'⟩
      exact congrArg some (Prod.ext (Subtype.ext eq) (Subtype.ext hb))

/-- Complete classification at a fixed finite set of sites. -/
def classification (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    Functional Z P ≃ Parameters P where
  toFun F := (unique_parameters F).exists.choose
  invFun p := (unique_functional p).exists.choose
  left_inv F := (unique_functional (unique_parameters F).exists.choose).unique
    (unique_functional (unique_parameters F).exists.choose).exists.choose_spec
    (unique_parameters F).exists.choose_spec
  right_inv p := (unique_parameters (unique_functional p).exists.choose).unique
    (unique_parameters (unique_functional p).exists.choose).exists.choose_spec
    (unique_functional p).exists.choose_spec

theorem classification_spec (F : Functional Z P) :
    Represents F (classification P F) := (unique_parameters F).exists.choose_spec

end
end Tensor.Paper

end
