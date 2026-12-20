/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import OAI.NumberTheory.EllipticRank.Star.Base.Buy

@[expose] public section

/-!
Pass from the dyadic comparison to the full singleton order. The finite
alphabet theorem is OpenAI's `buy_comparison`. As in their Star/Base/Bursa,
reapply that theorem after transporting the comparison through the context.
-/

namespace Tensor.Actual
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.EllipticRank.Star
open scoped Pointwise

variable {S : Type} [Finite S] [Nonempty S] {x y : Obj ℚ S}

private theorem span_of_pre (h : Separation.Pre x y) : AsymptoticSpan x {y} := by
  induction x using Obj.induct
  induction y using Obj.induct
  exact buy_comparison (Separation.Pre.obj.mp h)

private theorem pre_map {T : Type} [Finite T] [Nonempty T] (f : S → T)
    (h : Separation.Pre x y) : Separation.Pre (Obj.map f x) (Obj.map f y) := by
  induction x using Obj.induct
  induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj, Separation.Pre.obj]
  exact (Separation.Pre.obj.mp h).map f

private theorem pre_power (h : Separation.Pre x y) (m : ℕ) :
    Separation.Pre (x ^ m) (y ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero]
    exact Separation.Pre.refl _
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

/-- Dyadic local comparison supplies one finite alphabet, for each
test precision and positive overhead, even with the full context. -/
theorem order_of_pre (h : Separation.Pre x y) : AsymptoticOrder {x} {y} := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  rw [Set.image_singleton,Set.singleton_pow,Set.singleton_mul_singleton]
  exact span_of_pre ((Separation.Pre.res r).trans
    ((Separation.Pre.refl s).mul (pre_power (pre_map f h) m)))

end Tensor.Actual
