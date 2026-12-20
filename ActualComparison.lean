/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import Pointwise
public import OAI.NumberTheory.Transcendence.TensorRate.Layout
public import OAI.NumberTheory.RankCircuits.Modular.Comparison

@[expose] public section

open NumberField Real Filter Finset
namespace Tensor.Actual
open Arrays Paper
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

private theorem small_of_height {k : ℕ} {x : ℝ} (hx : Height k x) :
    ∃ y : ℚ, (y : ℝ) = x ∧ Small k y := by
  obtain ⟨hb,d,hd,t,ht⟩ := hx
  let a : ℤ := 2^(k-d) * Rat.ringOfIntegersEquiv t
  have ha : (a : ℝ) = 2^k * x := by
    change (2:ℝ)^d * x = (Rat.ringOfIntegersEquiv t : ℝ) at ht
    simp only [a,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← ht,← mul_assoc,
      ← pow_add,Nat.sub_add_cancel hd]
  let y : ℚ := a / 2^k
  have hy : (y : ℝ) = x := by
    unfold y
    push_cast
    rw [ha]
    field_simp
  refine ⟨y,hy,?_,a,div_mul_cancel₀ _ (by positivity)⟩
  rw [← hy] at hb
  exact_mod_cast hb

private theorem floor_budget {c n m : ℕ} (hc : 0 < c) (hn : c ≤ n)
    (h : (m : ℝ) ≤ (2:ℝ)^((1/(2*c:ℝ))*n)) : m ≤ 2^(n/c) := by
  have hp : 1 ≤ n/c := (Nat.le_div_iff_mul_le hc).mpr (by simpa)
  have hl : n ≤ 2 * c * (n/c) := by
    have hh := Nat.mod_lt n hc
    have hq := Nat.mod_add_div n c
    have hg := Nat.mul_le_mul_left c hp
    rw [mul_one] at hg
    rw [mul_assoc,two_mul]
    omega
  have he : (1/(2*c:ℝ))*n ≤ (↑(n/c):ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hl
  have : (m : ℝ) ≤ 2^(n/c) := by
    apply h.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  exact_mod_cast this

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (J p)]

/-- Read the coordinate maps as local factors in the source layout. The
smaller copy rate absorbs the floor in the source broadcast budget. -/
theorem comparison_of_compareQ {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    (h : CompareQ x y) : Comparison (cart I) x (cart J) y := by
  intro c hc
  obtain ⟨k,hk⟩ := h (1/(2*c:ℝ)) (by positivity) c hc
  refine ⟨k,?_⟩
  filter_upwards [hk,eventually_ge_atTop c] with n hn hcn
  obtain ⟨K,inst,M,z,count,bound,err⟩ := hn
  choose N he hb using fun j p r s => small_of_height (bound j p r s)
  let v (j : K) (p : P) (w : Words I n × Words J n) :=
    N j p (fun i => w.1 i p) (fun i => w.2 i p)
  let t (j : K) (w : Words I n × Words J n) := ∏ p, v j p w
  refine ⟨fun w => ∑ j, t j w,⟨K,inst,t,floor_budget hc hcn count,?_,fun _ => rfl⟩,?_⟩
  · intro j
    refine ⟨v j,?_,fun p w => hb j p _ _,?_⟩
    · intro p w u e
      exact congrArg₂ (N j p) (funext fun i => e.1 i p rfl) (funext fun i => e.2 i p rfl)
    · intro w
      rw [finprod_eq_prod_of_fintype]
  · intro a
    refine ⟨Rat.ringOfIntegersEquiv (z a),?_⟩
    simp only [applyK,finsum_eq_sum_of_fintype,tpow_apply,t,v,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simp only [he]
    exact err a

theorem comparison_of_compare {x : (∀ p, I p) → Z} {y : (∀ p, J p) → Z}
    (h : Compare x y) : Comparison (cart I) (ι ∘ x) (cart J) (ι ∘ y) := by
  exact comparison_of_compareQ
    ((compareQ_iff _ _ 0 x y (by simp) (by simp)).mpr h)

end
end Tensor.Actual
