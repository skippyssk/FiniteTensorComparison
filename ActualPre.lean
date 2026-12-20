/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
public import ActualDefs
public import ActualComparison
public import OAI.NumberTheory.RankCircuits.Modular.Cost

@[expose] public section

namespace Tensor.Actual
open OAI.NumberTheory.RankCircuits.Modular

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

/-- Pass from ordinary coordinates to the comparison on quotient objects. -/
theorem pre_of_compareQ {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    (h : Tensor.Paper.CompareQ x y) : Separation.Pre (obj x) (obj y) :=
  Separation.Pre.item_iff.mpr (comparison_of_compareQ h)

end Tensor.Actual
