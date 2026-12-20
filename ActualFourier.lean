/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualDefs
public import ActualMask
public import Pointwise
public import OAI.NumberTheory.Transcendence.TensorRate.Modular
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

@[expose] public section

open Filter NumberField Finset Real
namespace Tensor.Actual
open Arrays Bridge Paper
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice hiding Words
noncomputable section
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

private def bit : ℤ →* Z where
  toFun a := if a = 0 then 0 else 1
  map_one' := by simp
  map_mul' := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy]

private lemma bit_cases (a : ℤ) : bit a = 0 ∨ bit a = 1 := by
  change (if a = 0 then (0 : Z) else 1) = 0 ∨ _
  by_cases h : a = 0
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

private lemma norm_mass {A : Type} [Fintype A] (y : A → Z) (i : A) :
    ‖y i‖ ≤ mass y :=
  single_le_sum (f := fun a => ‖y a‖) (fun _ _ => norm_nonneg _) (mem_univ i)

private lemma small_entry {u : Z} {c : ℝ} (h : ‖u‖ ≤ 2^c) : ShortEntry c (ι u) := by
  intro _
  refine ⟨u.property,fun σ => ?_⟩
  rw [← Rat.ringOfIntegersEquiv_apply_coe, map_intCast]
  rw [norm_intEquiv] at h
  simpa using h

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
variable [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)] {n : ℕ}

private abbrev LocalMask (I J : P → Type) (n : ℕ) :=
  ∀ p, (Fin n → I p) → (Fin n → J p) → Z

private def row (y : (∀ p, J p) → Z) (M : LocalMask I J n) (a : Words I n) : Z :=
  ∑ s : Words J n, (∏ p, M p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)

omit [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)] [∀ p, Fintype (I p)] in
private theorem row_le (y : (∀ p, J p) → Z) {M : LocalMask I J n}
    (hm : ∀ p r s, M p r s = 0 ∨ M p r s = 1) (a : Words I n) :
    ‖row y M a‖ ≤ (mass y)^n := by
  have eq : (mass y)^n = ∑ s : Words J n, ∏ i, ‖y (s i)‖ := by
    have h := Fintype.prod_sum (fun (_ : Fin n) (j : ∀ p, J p) => ‖y j‖)
    simpa only [mass,prod_const,card_univ,Fintype.card_fin] using h
  rw [eq]
  refine (norm_sum_le ..).trans (sum_le_sum fun s _ => ?_)
  simp only [rho_norm,map_mul,map_prod,abs_mul,abs_prod]
  apply mul_le_of_le_one_left (by positivity)
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro p _
  rcases hm p (fun i => a i p) (fun i => s i p) with h|h <;> simp [h]


omit [Fintype P] [Nonempty P] [∀ p, Fintype (I p)] in
private theorem fill_rel (p : P) (a : Words I n) :
    ((cart I).pow n).rel p (fillRow p (fun i => a i p)) a := by
  intro i q h
  subst q
  simp [fillRow]

private theorem mask_row (y : (∀ p, J p) → Z) (w : Words I n → ℚ)
    (h : Mask ((Raw.of (cart J) (ι ∘ y)).power n) (Raw.of ((cart I).pow n) w)) :
    ∃ M : LocalMask I J n, (∀ p r s, M p r s = 0 ∨ M p r s = 1) ∧
      ∀ a, ι (row y M a) = w a := by
  obtain ⟨k,hk,hb,eq⟩ := h
  obtain ⟨f,hf,ef⟩ := hk.factor_all
  let M : LocalMask I J n := fun p r s => bit (f p (fillRow p s, fillRow p r))
  refine ⟨M, fun _ _ _ => bit_cases _, ?_⟩
  intro a
  have e (s : Words J n) :
      (∏ p, M p (fun i => a i p) (fun i => s i p)) = bit (k (s,a)) := by
    rw [ef, map_prod]
    exact prod_congr rfl fun p _ => congrArg bit (hf p _ _ ⟨fill_rel p s,fill_rel p a⟩)
  have ee (s : Words J n) : ι (bit (k (s,a))) = (k (s,a) : ℚ) := by
    rcases hb (s,a) with h | h <;> simp [h, bit]
  have hw : w a = ∑ᶠ s : Words J n, (∏ i, ι (y (s i))) * (k (s,a) : ℚ) := eq a
  rw [hw,finsum_eq_sum_of_fintype,row,map_sum]
  exact sum_congr rfl fun s _ => by rw [e,map_mul,ee,map_prod,mul_comm]


private def powV {A : Type} (x : A → Z) (n : ℕ) (a : Fin n → A) := ∏ i, x (a i)

private theorem tests_of_dual (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z) (c b : ℝ)
    (h : DualBound (maskResults (Raw.of (cart J) (ι ∘ y)) n) c b (obj (ι ∘ x) ^ n)) :
    ∃ (K : Type) (_ : Fintype K) (M : K → LocalMask I J n),
      (Fintype.card K : ℝ) ≤ 2^b ∧
      (∀ j p r s, M j p r s = 0 ∨ M j p r s = 1) ∧
      ∀ u : Words I n → Z, mass u ≤ 2^c →
        (∀ j, u ⬝ᵥ row y (M j) = 0) → u ⬝ᵥ powV x n = 0 := by
  classical
  let t : Words I n → ℚ := fun a => ∏ i, ι (x (a i))
  obtain ⟨W,hW,hw,test⟩ := h (Words I n) ((cart I).pow n) t
    ((Raw.of (cart I) (ι ∘ x)).power_obj n)
  choose M bm em using fun j : W => mask_row y j.val (hw j.val j.property _ rfl)
  refine ⟨W,inferInstance,M,by simpa using hW,bm,?_⟩
  intro u hu hz
  have kill (w) (hw' : w ∈ W) : ∑ a, ι (u a) * w a = 0 := by
    have hw'' := congrArg ι (hz ⟨w,hw'⟩)
    simpa only [dotProduct,map_sum,map_mul,em,map_zero] using hw''
  have H := test (ι ∘ u) (fun a => small_entry ((norm_mass u a).trans hu)) kill
  apply IsFractionRing.injective Z ℚ
  simpa only [dotProduct,powV,map_sum,map_mul,map_prod,map_zero,Function.comp_apply,t] using H


private theorem power_exp {t a : ℝ} (ht : 0 ≤ t) (h : log t ≤ a) (n : ℕ) :
    t^n ≤ exp (a*n) := by
  rw [mul_comm,exp_nat_mul]
  exact pow_le_pow_left₀ ht ((le_exp_log _).trans (exp_le_exp.mpr h)) _

/-- A singleton purchase gives the integral array comparison. Precision is
chosen from the two original tensors, independently of any packet alphabet. -/
theorem arrays_of_span (x : (∀ p, I p) → Z) (y : (∀ p, J p) → Z)
    (h : AsymptoticSpan (obj (ι ∘ x)) {obj (ι ∘ y)}) : ArrayCompare x y := by
  intro ε he c
  let dim := Fintype.card (∀ p, I p)
  let a := max (log dim) (max (log (mass y)) ε)
  obtain ⟨C,hC,H⟩ := Forward.exp_lt_two a (max 1 c)
  have cp : 0 < C := (le_max_left _ _).trans hC
  have cc : c ≤ C := (le_max_right _ _).trans hC
  have pr : 0 < (13:ℝ) * C := by positivity
  have tests := maskDual (x := Raw.of (cart I) (ι ∘ x)) (y := Raw.of (cart J) (ι ∘ y)) h pr he
  refine ⟨17*C,?_⟩
  filter_upwards [tests,eventually_gt_atTop 0] with n hn hn0
  obtain ⟨K,inst,M,cnt,hM,ht⟩ := tests_of_dual x y _ _ hn
  have bound := (H C le_rfl n hn0).le
  have count : (Fintype.card K : ℝ) ≤ exp (ε*n) := by
    apply cnt.trans
    rw [rpow_def_of_pos (by norm_num),exp_le_exp]
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact mul_le_of_le_one_left (by positivity) h2
  have terms : Fintype.card K ≤ 2^(C*n) := by
    have h' : (Fintype.card K : ℝ) ≤ (2:ℝ)^(C*n) :=
      count.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (show ε ≤ a from le_max_of_le_right (le_max_right _ _)) (Nat.cast_nonneg _))).trans bound)
    exact_mod_cast h'
  have size : Fintype.card (Words I n) ≤ 2^(C*n) := by
    change Fintype.card (Fin n → ∀ p, I p) ≤ _
    rw [Fintype.card_fun,Fintype.card_fin]
    have h' := (power_exp (t := dim) (by positivity) (le_max_left _ _) n).trans bound
    exact_mod_cast h'
  have ent (j : K) (i : Words I n) : ‖row y (M j) i‖ ≤ (2:ℝ)^(C*n) :=
    (row_le y (hM j) i).trans ((power_exp mass_nonneg
      (show log (mass y) ≤ a from le_max_of_le_right (le_max_left _ _)) n).trans bound)
  have E : ((13:ℝ) * C) * n = ((13*(C*n) : ℕ) : ℝ) := by push_cast; ring
  rw [E] at ht
  simp only [Real.rpow_natCast] at ht
  obtain ⟨b,z,hb,err⟩ := dyadic_of_test (fun j => row y (M j)) (powV x n) (C*n)
    (Nat.mul_pos cp hn0) size terms ent ht
  have cn := Nat.mul_le_mul_right n cc
  have cn' : 0 < C*n := Nat.mul_pos cp hn0
  refine ⟨K,inst,M,b,16*(C*n),fun i => (2:Z)^(C*n-c*n) * z i,count,?_,?_,?_,?_⟩
  · rw [mul_assoc]; omega
  · rw [mul_assoc]; exact hb
  · intro j p r s
    rw [rho_norm]
    have hgt : (1:ℝ) < 2^(17*C*n) := one_lt_pow₀ (by norm_num) (by positivity)
    rcases hM j p r s with e|e <;> simp [e]
    linarith
  · intro i
    have zf : (2:Z)^(c*n) * ((2:Z)^(C*n-c*n) * z i) = 2^(C*n) * z i := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le cn]
    rw [zf]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) cn)
      (norm_nonneg _)).trans_lt (err i)

end
end Tensor.Actual
