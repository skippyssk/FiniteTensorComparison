/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualSpan
public import PacketStatement

@[expose] public section

open NumberField Filter
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

private theorem packet_height_iff {k : ℕ} {x : ℝ} :
    FinitePackets.Height k x ↔ Paper.Height k x := by
  constructor
  · rintro ⟨b,d,hd,t,ht⟩
    exact ⟨b,d,hd,Rat.ringOfIntegersEquiv.symm t,by simpa [Paper.rho] using ht⟩
  · rintro ⟨b,d,hd,t,ht⟩
    exact ⟨b,d,hd,Rat.ringOfIntegersEquiv t,ht⟩

/-- Replace the ring of integers of the rationals by ordinary integers in
the local height bounds and the high-error terms. -/
theorem packet_dyadic_iff {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p, Fintype (J p)]
    (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) :
    FinitePackets.Dyadic x y ↔ Paper.CompareQ x y := by
  constructor
  · intro h ε he c hc
    obtain ⟨H,hH⟩ := h ε he c hc
    refine ⟨H,?_⟩
    filter_upwards [hH] with n hn
    obtain ⟨K,inst,M,z,count,height,err⟩ := hn
    refine ⟨K,inst,M,fun a => Rat.ringOfIntegersEquiv.symm (z a),count,
      fun j p r s => packet_height_iff.mp (height j p r s),?_⟩
    intro a
    have hr : Paper.rho (Rat.ringOfIntegersEquiv.symm (z a)) = (z a : ℝ) := by simp [Paper.rho]
    rw [hr]
    exact err a
  · intro h ε he c hc
    obtain ⟨H,hH⟩ := h ε he c hc
    refine ⟨H,?_⟩
    filter_upwards [hH] with n hn
    obtain ⟨K,inst,M,z,count,height,err⟩ := hn
    exact ⟨K,inst,M,fun a => Rat.ringOfIntegersEquiv (z a),count,
      fun j p r s => packet_height_iff.mpr (height j p r s),err⟩

private theorem short_rat {c : ℝ} {x : ℚ} (h : ShortEntry c x) :
    ∃ n : ℤ, (n : ℚ) = x ∧ |(n : ℝ)| ≤ 2^c := by
  obtain ⟨hi,hb⟩ := h inferInstance
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have eq : (n : ℚ) = x := by simpa using hn
  refine ⟨n,eq,?_⟩
  have hc := hb (Rat.castHom ℂ)
  rw [← eq,map_intCast] at hc
  simpa using hc

/-- The source short-entry condition on rational coefficients is exactly
the integer entry bound, with no rounding of the bit rate. -/
theorem integer_test_iff {X : Type} [Fintype X] (c : ℝ) (W : Finset (X → ℚ)) (t : X → ℚ) :
    (∀ u : X → ℤ, (∀ a, |(u a : ℝ)| ≤ 2^c) →
      (∀ w ∈ W, ∑ a, (u a : ℚ) * w a = 0) → ∑ a, (u a : ℚ) * t a = 0) ↔
    (∀ u : X → ℚ, (∀ a, ShortEntry c (u a)) →
      (∀ w ∈ W, ∑ a, u a * w a = 0) → ∑ a, u a * t a = 0) := by
  constructor
  · intro h u hu
    choose v eq bound using fun a => short_rat (hu a)
    have he : (fun a => (v a : ℚ)) = u := funext eq
    subst u
    exact h v bound
  · intro h u hu
    exact h (fun a => (u a : ℚ)) (fun a => ShortEntry.int _ (hu a))

end Tensor.Actual
