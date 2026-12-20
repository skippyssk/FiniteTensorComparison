/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.Valuation.AbsoluteValue.Basic

@[expose] public section

/-!
# Bounds for determinants

This file derives bounds and divisibility properties of a determinant from those of its entries. If
the entries of an `n × n` matrix have absolute value at most `a i * c j`, its determinant has
absolute value at most `n! ∏ a i ∏ c j` (`AbsoluteValue.apply_det_le`), since each term of the
Leibniz formula has one entry from every row and column. In the ultrametric case the factor `n!` is
not needed, and a bound `B ≥ 1` for the entries of a matrix of rank one plus an integral matrix
bounds its determinant (`IsNonarchimedean.apply_det_le_of_sub_mul`). If a matrix factors through
`R ^ r` modulo an ideal `I`, its determinant lies in `I ^ (n - r)` (`det_mem_pow_of_sub_mul_mem`).

Users include `Lib.NumberField.Place.Basic` and `New.WittVanishing.JetElimination.Eliminant`.
-/

namespace Matrix

variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

section AbsoluteValue

variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ} {A : Matrix κ κ K} {a c : κ → ℝ}

variable (w) in
/-- **The Leibniz bound.** If the entries of an `n × n` matrix satisfy `|A i j| ≤ a i * c j`, then
`|det A| ≤ ∏ a i * ∏ c j`, up to a factor `n!` if `w` is archimedean. -/
theorem _root_.AbsoluteValue.apply_det_le (le : ∀ i j, w (A i j) ≤ a i * c j) :
    w A.det ≤ (Fintype.card κ).factorial ^ w.arch * ((∏ i, a i) * ∏ j, c j) := by
  -- Each of the `n!` terms takes one entry from each row and each column.
  have term_le (σ : Equiv.Perm κ) : w (σ.sign • ∏ j, A (σ j) j) ≤ (∏ i, a i) * ∏ j, c j :=
    calc w (σ.sign • ∏ j, A (σ j) j) = ∏ j, w (A (σ j) j) := by
          rw [w.map_units_int_smul, w.map_prod]
      _ ≤ ∏ j, a (σ j) * c j := by
          gcongr with j
          exact le _ j
      _ = (∏ i, a i) * ∏ j, c j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]
  rw [det_apply, ← Fintype.card_perm]
  exact w.sum_le_card_pow_arch_mul ((w.nonneg _).trans (term_le 1)) fun σ _ ↦ term_le σ

/-- For an ultrametric absolute value a determinant is at most the product of bounds on its rows. -/
theorem _root_.IsNonarchimedean.apply_det_le_prod (hw : IsNonarchimedean w)
    (le : ∀ i j, w (A i j) ≤ a i) : w A.det ≤ ∏ i, a i := by
  simpa [AbsoluteValue.arch, hw] using w.apply_det_le (c := 1) (by simpa using le)

end AbsoluteValue

/-- Let `w` be ultrametric, and let `A` differ from the matrix `ρ cᵀ`, of rank at most one, by
entries of absolute value at most `1`. Then up to such entries all rows of `A` are multiples of one
row. -/
theorem _root_.IsNonarchimedean.exists_apply_sub_mul_le {K ι κ : Type*} [Field K] [Finite ι]
    [Nonempty ι] {A : ι → κ → K} {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {ρ : ι → K}
    {c : κ → K} (hA : ∀ i j, w (A i j - ρ i * c j) ≤ 1) :
    ∃ (l : ι) (t : ι → K), ∀ i j, w (A i j - t i * A l j) ≤ 1 := by
  -- Take the row `l` with the largest `ρ l`. The multipliers `t i = ρ i / ρ l` are integral.
  obtain ⟨l, largest⟩ := Finite.exists_max fun i ↦ w (ρ i)
  let t (i) := ρ i / ρ l
  refine ⟨l, t, fun i j ↦ ?_⟩
  have integral : w (t i) ≤ 1 := by simpa [t] using div_le_one_of_le₀ (largest i) (w.nonneg _)
  have multiple : t i * ρ l = ρ i :=
    div_mul_cancel_of_imp fun zero ↦ by simpa [zero] using largest i
  calc _ = w (A i j - ρ i * c j + t i * (ρ l * c j - A l j)) :=
        congrArg w (by linear_combination -c j * multiple)
    _ ≤ 1 := (hw ..).trans (max_le (hA i j) (by grw [map_mul, integral, w.map_sub, hA, mul_one]))

/-- Let `w` be ultrametric, and let `A` differ from the matrix `ρ cᵀ`, of rank at most one, by
entries of absolute value at most `1`. Then a bound `B ≥ 1` on the entries of `A` also bounds its
determinant. -/
theorem _root_.IsNonarchimedean.apply_det_le_of_sub_mul {K : Type*} [Field K] {A : Matrix κ κ K}
    {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {ρ c : κ → K} {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ i j, w (A i j - ρ i * c j) ≤ 1) (le : ∀ i j, w (A i j) ≤ B) : w A.det ≤ B := by
  -- Subtracting multiples of one row `l` makes the other rows integral.
  cases isEmpty_or_nonempty κ
  · simpa
  obtain ⟨l, r, integral⟩ := hw.exists_apply_sub_mul_le hA
  let t := Function.update (-r) l 0
  let A' := of fun i j ↦ A i j + t i * A l j
  have entry_le (i j) : w (A' i j) ≤ if i = l then B else 1 := by
    split_ifs with eq
    · simpa [A', t, eq] using le l j
    · simpa [A', t, eq, sub_eq_add_neg] using integral i j
  rw [← det_eq_of_forall_row_eq_smul_add_const (A := A') t l (by simp [t]) fun _ _ ↦ rfl]
  simpa using hw.apply_det_le_prod entry_le

/-! ### Determinants in subrings and gradings -/

section Subring

variable {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {Y : Matrix κ κ R}
  (hY : ∀ i j, Y i j ∈ s)
include hY

/-- A subring that contains the entries of a matrix contains its determinant. -/
theorem det_mem_of_forall_mem : Y.det ∈ s := by
  rw [det_apply']
  exact sum_mem fun σ _ ↦ mul_mem (intCast_mem s _) (prod_mem fun i _ ↦ hY (σ i) i)

/-- A subring that contains the entries of a matrix contains those of its adjugate. -/
theorem adjugate_apply_mem (i j) : Y.adjugate i j ∈ s := by
  rw [adjugate_apply]
  exact det_mem_of_forall_mem (by simp [updateRow_apply, Pi.single_apply, ite_mem, hY])

end Subring

/-- In a graded ring, if the entry at `(i, j)` has degree `r i + c j`, then the determinant has
degree `∑ r i + ∑ c j`. -/
theorem det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i

/-- If a matrix of size `n` factors through `R ^ r` modulo an ideal `I`, then its determinant lies
in `I ^ (n - r)`. -/
theorem det_mem_pow_of_sub_mul_mem {ρ : Type*} [Fintype ρ] {I : Ideal R} {T : Matrix κ κ R}
    {C : Matrix κ ρ R}
    {D : Matrix ρ κ R}
    (congruent : ∀ i j, (T - C * D) i j ∈ I) : T.det ∈ I ^ (Fintype.card κ - Fintype.card ρ) := by
  -- Border `T - C D` by the factors. Give its rows the degree `1` and the new columns the degree
  -- `-1`.
  classical
  let 𝒜 (k : ℤ) := I ^ k.toNat
  have : SetLike.GradedMonoid 𝒜 :=
    { one_mem := by simp [𝒜]
      mul_mem k l _ _ ha hb :=
        Ideal.pow_le_pow_right (by omega) (pow_add I .. ▸ Ideal.mul_mem_mul ha hb) }
  let T' := fromBlocks 1 (-D) C (T - C * D)
  have det_eq : T'.det = T.det := by simp [T', det_fromBlocks_one₁₁]
  let row : ρ ⊕ κ → ℤ := Sum.elim 0 1
  let col : ρ ⊕ κ → ℤ := Sum.elim (-1) 0
  have degree : ∀ i j, T' i j ∈ 𝒜 (row i + col j) := by simpa [T', 𝒜, row, col] using congruent
  simpa [𝒜, row, col, det_eq, ← sub_eq_add_neg] using det_mem_graded_sum_add_sum 𝒜 degree

end Matrix
