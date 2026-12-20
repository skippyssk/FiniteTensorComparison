/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/-
Dyadic inputs and the pointwise topologies.
AI-generated research code, 2026-12-19. See README, LICENSE and NOTICE.
-/
public import Modular

@[expose] public section

section
open NumberField Real Filter Finset
namespace Tensor.Paper
open TensorClass Arrays
noncomputable section
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

/-- Definition 5.1 with errors measured on the input arrays as given.
The dyadic input hypothesis is imposed in DyadicOrder below. -/
def CompareQ (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ,
  ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Fintype K)
      (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
      (z : Words I n → Z),
      (Fintype.card K : ℝ) ≤ (2:ℝ)^(ε*n) ∧
      (∀ j p r s, Height (H*n) (M j p r s)) ∧
      ∀ a, |(∏ i, (x (a i) : ℝ)) -
        (∑ j, ∑ s : Words J n,
          (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, (y (s i) : ℝ)) -
        2^(c*n) * rho (z a)| ≤ ((2:ℝ)^(c*n))⁻¹

/-- Finite dyadic inputs admit a simultaneous power-of-two clearing. -/
def DyadicOrder (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  (∃ (r : ℕ) (X : (∀ p, I p) → Z) (Y : (∀ p, J p) → Z),
    ι ∘ X = ((2:ℚ)^r) • x ∧ ι ∘ Y = ((2:ℚ)^r) • y) ∧ CompareQ x y

private lemma scaled_power {A : Type} {x : A → ℚ} {r : ℕ} {X : A → Z}
    (hx : ι ∘ X = ((2:ℚ)^r) • x) {n : ℕ} (a : Fin n → A) :
    (∏ i, rho (X (a i))) = (2:ℝ)^(r*n) * ∏ i, (x (a i) : ℝ) := by
  have he (b : A) : rho (X b) = (2:ℝ)^r * (x b : ℝ) := by
    have eq : ι (X b) = (2:ℚ)^r * x b := congrFun hx b
    rw [← Rat.ringOfIntegersEquiv_apply_coe] at eq
    change (Rat.ringOfIntegersEquiv (X b) : ℝ) = _
    exact_mod_cast eq
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul]

private lemma raise_error {a b : ℝ} {c n r : ℕ} {z : Z}
    (scale : b = (2:ℝ)^(r*n) * a)
    (e : |a - 2^((c+r)*n) * rho z| ≤ ((2:ℝ)^((c+r)*n))⁻¹) :
    |b - 2^(c*n) * rho ((2:Z)^(2*r*n) * z)| ≤ ((2:ℝ)^(c*n))⁻¹ := by
  have eq : b - 2^(c*n) * rho ((2:Z)^(2*r*n) * z) =
      2^(r*n) * (a - 2^((c+r)*n) * rho z) := by
    rw [scale,map_mul,map_pow,map_ofNat,two_mul,Nat.add_mul,Nat.add_mul,pow_add,pow_add]
    ring
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(r*n))]
  apply (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 2^(r*n))).trans_eq
  rw [Nat.add_mul,pow_add]
  field_simp

private lemma lower_error {a b : ℝ} {c n r : ℕ} {z : Z}
    (scale : b = (2:ℝ)^(r*n) * a)
    (e : |b - 2^((c+r)*n) * rho z| ≤ ((2:ℝ)^((c+r)*n))⁻¹) :
    |a - 2^(c*n) * rho z| ≤ ((2:ℝ)^(c*n))⁻¹ := by
  have eq : b - 2^((c+r)*n) * rho z = 2^(r*n) * (a - 2^(c*n) * rho z) := by
    rw [scale,Nat.add_mul,pow_add]
    ring
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(r*n))] at e
  have hs : 1 ≤ (2:ℝ)^(r*n) := one_le_pow₀ (by norm_num)
  apply ((le_mul_of_one_le_left (abs_nonneg _) hs).trans e).trans
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega)))

omit [∀ p, Fintype (I p)] in
private lemma scaled_gap {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    {r : ℕ} {X : (∀ p, I p) → Z} {Y : (∀ p, J p) → Z}
    (hx : ι ∘ X = ((2:ℚ)^r) • x) (hy : ι ∘ Y = ((2:ℚ)^r) • y)
    {K : Type} [Fintype K] {n : ℕ}
    (M : K → ∀ p, (Fin n → I p) → (Fin n → J p) → ℝ)
    (a : Words I n) :
    (∏ i, rho (X (a i))) - (∑ j, ∑ s : Words J n,
      (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, rho (Y (s i))) =
    (2:ℝ)^(r*n) * ((∏ i, (x (a i) : ℝ)) - (∑ j, ∑ s : Words J n,
      (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, (y (s i) : ℝ))) := by
  rw [scaled_power hx a,mul_sub,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [scaled_power hy s,mul_left_comm]

omit [∀ p, Fintype (I p)] in
/-- A simultaneous dyadic clearing preserves comparison. In both directions
the local matrices, their height bound, and the number of copies are unchanged. -/
theorem compareQ_iff (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) (r : ℕ)
    (X : (∀ p, I p) → Z) (Y : (∀ p, J p) → Z)
    (hx : ι ∘ X = ((2:ℚ)^r) • x) (hy : ι ∘ Y = ((2:ℚ)^r) • y) :
    CompareQ x y ↔ Compare X Y := by
  constructor
  · intro h ε he c hc
    obtain ⟨H,hH⟩ := h ε he (c+r) (by omega)
    refine ⟨H,?_⟩
    filter_upwards [hH] with n hn
    obtain ⟨K,inst,M,z,count,bounds,err⟩ := hn
    refine ⟨K,inst,M,fun a => (2:Z)^(2*r*n) * z a,count,bounds,?_⟩
    exact fun a => raise_error (scaled_gap hx hy M a) (err a)
  · intro h ε he c hc
    obtain ⟨H,hH⟩ := h ε he (c+r) (by omega)
    refine ⟨H,?_⟩
    filter_upwards [hH] with n hn
    obtain ⟨K,inst,M,z,count,bounds,err⟩ := hn
    refine ⟨K,inst,M,z,count,bounds,?_⟩
    exact fun a => lower_error (scaled_gap hx hy M a) (err a)

end
end Tensor.Paper
end

section
open NumberField Real Filter Finset
namespace Tensor.Paper
open TensorClass Arrays
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

local instance blocksInhabited {S : Type} [Nonempty S] {D : S → P → Type}
    [∀ i p, Nonempty (D i p)] (p : P) : Nonempty (Σ i, D i p) :=
  let i := Classical.arbitrary S
  ⟨⟨i,Classical.arbitrary (D i p)⟩⟩

/-- The array definition. All index sets are ordinary nonempty finite sets.
No predicate from the weighted spectrum or the sample model occurs here. -/
structure SpectralPoint (W : Family ℚ P) : Prop where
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
    (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ),
    DyadicOrder x y → W I x ≤ W J y

theorem dyadic_iff (W : Family ℚ P) : SpectralPoint W ↔ ModularPoint W := by
  constructor
  · intro h
    refine ⟨h.nonneg,h.unit,h.zero,h.restricts,h.kron,h.blocks,?_⟩
    intro I J _ _ _ _ x y e
    have hx : ι ∘ x = ((2:ℚ)^0) • (ι ∘ x) := by simp
    have hy : ι ∘ y = ((2:ℚ)^0) • (ι ∘ y) := by simp
    exact h.modular I J _ _ ⟨⟨0,x,y,hx,hy⟩,(compareQ_iff _ _ 0 x y hx hy).mpr e⟩
  · intro h
    obtain ⟨F,⟨_,eq⟩,_⟩ := (normalized_iff W).mp h
    refine ⟨h.nonneg,h.unit,h.zero,h.restricts,h.kron,h.blocks,?_⟩
    rintro I J _ _ _ _ x y ⟨⟨r,X,Y,hx,hy⟩,e⟩
    have d := h.modular I J X Y ((compareQ_iff x y r X Y hx hy).mp e)
    rw [← eq,hx,hy] at d
    rw [← eq]
    have pos : (2:ℚ)^r ≠ 0 := by positivity
    unfold evaluate tensor at *
    rwa [Scaling.extend_smul F _ _ pos,Scaling.extend_smul F _ _ pos] at d

theorem spectral_iff (W : Family ℚ P) :
    SpectralPoint W ↔ ∃! F : Functional Z P, F.ghzRate (id : P → P) = 1 ∧ evaluate F = W :=
  (dyadic_iff W).trans (normalized_iff W)

theorem unique_spectral_point (F : Functional Z P) (ha : 0 < F.ghzRate (id : P → P)) :
    ∃! W : Family ℚ P, SpectralPoint W ∧ IsPower F W (F.ghzRate (id : P → P)) := by
  simp only [dyadic_iff]
  exact unique_modular F ha

theorem spectral_power {W : Family ℚ P} (h : SpectralPoint W) {a : ℝ} (ha : 0 < a) :
    ∃! F : Functional Z P, F.ghzRate (id : P → P) = a ∧ IsPower F W a :=
  unique_power ((dyadic_iff W).mp h) ha

def fullEquiv (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    {F : Functional Z P // F.ghzRate (id : P → P) = 1} ≃
      {W : Family ℚ P // SpectralPoint W} :=
  Equiv.ofBijective (fun F => ⟨evaluate F.val,(spectral_iff _).mpr
    ⟨F.val, ⟨F.property,rfl⟩, fun G h => evaluate_injective h.2⟩⟩) (by
    constructor
    · intro F G h
      exact Subtype.ext (evaluate_injective (congrArg Subtype.val h))
    · intro W
      obtain ⟨F,⟨n,h⟩,_⟩ := (spectral_iff W.val).mp W.property
      exact ⟨⟨F,n⟩,Subtype.ext h⟩)

end
end Tensor.Paper
end

section
open NumberField Filter Topology
namespace Tensor.Paper
open TensorClass Scaling Arrays
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P]

/-- Pointwise convergence tested on all ordinary arrays. -/
structure ArrayInput (P : Type) where
  I : P → Type
  finite : ∀ p, Fintype (I p)
  inhabited : ∀ p, Nonempty (I p)
  u : (∀ p, I p) → ℚ

abbrev Normal (P : Type) [Fintype P] :=
  {F : Functional Z P // F.ghzRate (id : P → P) = 1}

abbrev Ordinary (P : Type) [Fintype P] [DecidableEq P] :=
  {W : Family ℚ P // SpectralPoint W}

def normalValues (F : Normal P) : TensorClass Z P → ℝ := F.val
def ordinaryValues (W : Ordinary P) (a : ArrayInput P) : ℝ :=
  @W.val a.I a.finite a.inhabited a.u

@[instance_reducible] def normalTopology (P : Type) [Fintype P] : TopologicalSpace (Normal P) :=
  TopologicalSpace.induced (normalValues (P := P)) inferInstance

@[instance_reducible] def ordinaryTopology (P : Type) [Fintype P] [DecidableEq P] : TopologicalSpace (Ordinary P) :=
  TopologicalSpace.induced (ordinaryValues (P := P)) inferInstance

attribute [local instance] normalTopology ordinaryTopology

variable [Nonempty P]

omit [DecidableEq P] [Nonempty P] in
theorem continuous_normal (X : TensorClass Z P) :
    Continuous (fun F : Normal P => normalValues F X) :=
  (continuous_apply X).comp (show Continuous (normalValues (P := P))
    from continuous_induced_dom)

omit [Nonempty P] in
theorem continuous_ordinary (a : ArrayInput P) :
    Continuous (fun W : Ordinary P => ordinaryValues W a) :=
  (continuous_apply a).comp (show Continuous (ordinaryValues (P := P))
    from continuous_induced_dom)

theorem continuous_forward : Continuous (fullEquiv P) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  rintro ⟨I,fi,ne,u⟩
  obtain ⟨A,hA⟩ := has_model (tensor u)
  change Continuous (fun F : Normal P => extend F.val (tensor u))
  simp only [extend_eq _ hA]
  exact continuous_normal A

theorem value_inverse (X : TensorClass Z P) (W : Ordinary P) :
    let a := square (TensorClass.map ι X)
    normalValues ((fullEquiv P).symm W) X =
      W.val (fun _ => Fin (a.n+1)) a.entries := by
  obtain ⟨F,rfl⟩ := (fullEquiv P).surjective W
  rw [(fullEquiv P).symm_apply_apply]
  exact ((eval_square (extend_mono F.val) (TensorClass.map ι X)).trans
    (extend_map F.val X)).symm

theorem continuous_inverse : Continuous (fullEquiv P).symm := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro X
  simp only [Function.comp_apply,value_inverse]
  let a := square (TensorClass.map ι X)
  exact continuous_ordinary ⟨fun _ => Fin (a.n+1),inferInstance,inferInstance,a.entries⟩

/-- The normalized comparison is a homeomorphism when each side is equipped
with its pointwise topology. The underlying map is `fullEquiv P`. -/
def spectrumHomeomorph (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    Normal P ≃ₜ Ordinary P :=
  ⟨fullEquiv P,continuous_forward,continuous_inverse⟩

omit [Nonempty P] in
/-- Convergence on the two systems of coordinates is equivalent for any filter,
even before normalization. -/
theorem pointwise_iff {D : Type*} (l : Filter D) (f : D → Functional Z P)
    (F : Functional Z P) :
    (∀ X, Tendsto (fun i => f i X) l (𝓝 (F X))) ↔
    (∀ (I : P → Type) [∀ p, Fintype (I p)] [∀ p, Nonempty (I p)] (u : (∀ p, I p) → ℚ),
      Tendsto (fun i => evaluate (f i) I u) l (𝓝 (evaluate F I u))) := by
  constructor
  · intro h I _ _ u
    obtain ⟨A,hA⟩ := has_model (tensor u)
    simp only [evaluate,extend_eq _ hA]
    exact h A
  · intro h X
    let a := square (TensorClass.map ι X)
    have e (G : Functional Z P) : evaluate G (fun _ => Fin (a.n+1)) a.entries = G X :=
      (eval_square (extend_mono G) _).trans (extend_map G X)
    simpa only [e] using h (fun _ => Fin (a.n+1)) a.entries

end
end Tensor.Paper
end
