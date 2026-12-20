/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualComparison
public import OAI.NumberTheory.RankCircuits.Modular.Calculus

@[expose] public section

open NumberField Real Filter Finset
namespace Tensor.Actual
open Arrays Paper
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
noncomputable section

private theorem rho_integer (z : ℤ) :
    rho (Rat.ringOfIntegersEquiv.symm z) = (z : ℝ) := by simp [rho]

private theorem height_of_small {k : ℕ} {x : ℚ} (hx : Small k x) :
    Height k (x : ℝ) := by
  obtain ⟨hb,z,hz⟩ := hx
  refine ⟨by exact_mod_cast hb,k,le_rfl,Rat.ringOfIntegersEquiv.symm z,?_⟩
  rw [rho_integer,mul_comm]
  exact_mod_cast hz

private theorem copy_budget {n d m : ℕ} {ε : ℝ} (he : 0 < ε) (hd : 1/ε < d)
    (h : m ≤ 2^(n/d)) : (m : ℝ) ≤ (2:ℝ)^(ε*n) := by
  have h₁ : (1:ℝ) ≤ ε * d := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hd).le
  have h₂ : (d:ℝ) * ((n/d:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n d
  have h₃ : ((n/d:ℕ) : ℝ) ≤ ε*n :=
    calc
      _ ≤ (ε*d)*((n/d:ℕ) : ℝ) := le_mul_of_one_le_left (by positivity) h₁
      _ ≤ ε*n := by rw [mul_assoc]; gcongr
  have hc : (m:ℝ) ≤ 2^(n/d) := by exact_mod_cast h
  rw [← Real.rpow_natCast] at hc
  exact hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₃)

variable {P : Type} {I J : P → Type}

private theorem local_entry {n k : ℕ} (p : P)
    (f : Words I n × Words J n → ℚ)
    (hf : (((cart I).pow n).prod ((cart J).pow n)).At p f)
    (hb : ∀ w, Small k (f w)) :
    ∃ M : (Fin n → I p) → (Fin n → J p) → ℚ, (∀ r s, Small k (M r s)) ∧
      ∀ w, f w = M (fun i => w.1 i p) (fun i => w.2 i p) := by
  let fits (r : Fin n → I p) (s : Fin n → J p) (w : Words I n × Words J n) :=
    (fun i => w.1 i p) = r ∧ (fun i => w.2 i p) = s
  have aux (r s) : ∃ y : ℚ, Small k y ∧ ∀ w, fits r s w → f w = y := by
    by_cases h : ∃ w, fits r s w
    · obtain ⟨w,e⟩ := h
      refine ⟨_,hb w,fun u g => hf u w ⟨?_,?_⟩⟩
      · rintro i _ rfl
        exact congrFun (g.1.trans e.1.symm) i
      · rintro i _ rfl
        exact congrFun (g.2.trans e.2.symm) i
    · exact ⟨0,⟨by simp,0,by simp⟩,fun w g => (h ⟨w,g⟩).elim⟩
  choose M b e using aux
  exact ⟨M,b,fun w => e _ _ w ⟨rfl,rfl⟩⟩

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]

/-- Each factor in the source mixture depends only on its two local words.
Unused matrix entries can be filled with zero, including on empty formats. -/
theorem compareQ_of_comparison {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    (h : Comparison (cart I) x (cart J) y) : CompareQ x y := by
  intro ε he c _
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hd' : 0 < d := by
    have : (0:ℝ) < d := lt_trans (by positivity) hd
    exact_mod_cast this
  obtain ⟨k,hk⟩ := h.get c hd'
  refine ⟨k,?_⟩
  filter_upwards [hk] with n hn
  obtain ⟨F,⟨K,inst,t,count,pure,eq⟩,err⟩ := hn
  choose f loc small fact using pure
  choose M hb agree using fun j p => local_entry p (f j p) (loc j p) (small j p)
  have split (j : K) (w : Words I n × Words J n) :
      t j w = ∏ p, M j p (fun i => w.1 i p) (fun i => w.2 i p) := by
    rw [fact,finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun p _ => agree j p w
  choose z bound using err
  refine ⟨K,inst,fun j p r s => (M j p r s : ℝ),fun a => Rat.ringOfIntegersEquiv.symm (z a),
    copy_budget he hd count,fun j p r s => height_of_small (hb j p r s),?_⟩
  intro a
  have ha := bound a
  simp only [applyK,finsum_eq_sum_of_fintype,tpow_apply,eq,split,Finset.sum_mul] at ha
  rw [Finset.sum_comm] at ha
  have hh := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at hh
  rw [rho_integer]
  exact hh

theorem compareQ_iff_comparison {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ} :
    CompareQ x y ↔ Comparison (cart I) x (cart J) y :=
  ⟨comparison_of_compareQ,compareQ_of_comparison⟩

variable [Nonempty P] [∀ p, Fintype (I p)]

/-- Independent nonzero scales may have arbitrary rational denominators. -/
theorem compareQ_scale_iff (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ)
    {d e : ℚ} (hd : d ≠ 0) (he : e ≠ 0) :
    CompareQ x y ↔ CompareQ (d • x) (e • y) := by
  rw [compareQ_iff_comparison,compareQ_iff_comparison]
  have dx : d • x = fun a => x a * d := funext fun a => mul_comm _ _
  have ey : e • y = fun a => y a * e := funext fun a => mul_comm _ _
  rw [dx,ey]
  constructor
  · exact fun h => (Comparison.scalar (cart I) x d).trans
      (h.trans (Comparison.unscale (cart J) y he))
  · exact fun h => (Comparison.unscale (cart I) x hd).trans
      (h.trans (Comparison.scalar (cart J) y e))

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

theorem compareQ_clear_iff (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ)
    {d e : ℚ} (hd : d ≠ 0) (he : e ≠ 0)
    (X : (∀ p, I p) → Z) (Y : (∀ p, J p) → Z)
    (hx : ι ∘ X = d • x) (hy : ι ∘ Y = e • y) :
    CompareQ x y ↔ Compare X Y := by
  rw [compareQ_scale_iff x y hd he,← hx,← hy]
  exact compareQ_iff _ _ 0 X Y (by simp) (by simp)

end
end Tensor.Actual
