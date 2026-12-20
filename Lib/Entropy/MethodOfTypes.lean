/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.Analysis.TensorPowerTrick

@[expose] public section

/-!
# The method of types

This file proves the counting facts of the method of types. They reduce a bound for a direct sum of
tensors to a bound for each type in its high powers, in steps 1 and 3 of the overview
(`New.Seed.Tensor.Sums`, `New.Model.Gaussian.Layout.Sums`); there the letters are the summands. A
*word* of length `n` in a finite alphabet `α` is a map `Fin n → α`, and its *type* is its vector of
letter counts. The words of one type are the rearrangements of any one of them, an orbit of the
permutations of the positions, and this set stands for the type (`rearrangements`).

Give the letters weights `a i ≥ 0` and a word the product of the weights of its letters. Then
`#(rearrangements of w) · ∏ a (w l) ≤ (∑ a i) ^ n` (`card_mul_prod_le`); for `aab`, `aba`, `baa`
this is `3 a² b ≤ (a + b)³`. With the letter frequencies of `w` as weights, it says that `w` has at
most `exp (n H)` rearrangements, where `H` is the entropy of these frequencies. Conversely, as there
are at most `(n + 1) ^ |α|` types, `∑ a i ≤ b` as soon as for every `n` the words of each type
together weigh at most `b ^ n` (`sum_le_of_card_mul_prod_le`).

Reference: Csiszár, Körner, Information Theory: Coding Theorems for Discrete Memoryless Systems, 1st
ed., 1982, §1.2 (ch. 2 of the 2nd ed.).
-/

open Real Finset Equiv MulAction

namespace Discrete

variable {α : Type*} {n : ℕ}

/-- The permutations of the positions act on the words: `(σ • w) l = w (σ⁻¹ l)`. -/
scoped instance : MulAction (Perm (Fin n)) (Fin n → α) := arrowAction

/-- A function of the words of length `n` that does not see the order of the letters has at most
`(n + 1) ^ |α|` values, since it depends only on the letter counts. -/
theorem card_image_le_of_smul [Fintype α] {β : Type*} [DecidableEq β] {τ : (Fin n → α) → β}
    (hτ : ∀ (σ : Perm (Fin n)) w, τ (σ • w) = τ w) :
    #(univ.image τ) ≤ (n + 1) ^ Fintype.card α := by
  -- Choose a word `w b` for each value `b`. Its letter counts determine `b`, as two words with the
  -- same letter counts differ by a permutation of the positions.
  classical
  choose w _ eq using fun b : univ.image τ ↦ mem_image.1 b.2
  let count (b a) : Fin (n + 1) := ⟨#{l | w b l = a}, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
  have injective : count.Injective := fun b b' same ↦ by
    have fibres (a : α) : {l // w b l = a} ≃ {l // w b' l = a} :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using congr(($same a).val))
    let σ : Perm (Fin n) := ofFiberEquiv fibres
    have moved : σ⁻¹ • w b' = w b := funext (ofFiberEquiv_map fibres)
    rw [Subtype.ext_iff, ← eq, ← eq, ← moved, hτ]
  simpa using Fintype.card_le_of_injective count injective

/-- The rearrangements of `w₀`: its orbit under the permutations of the positions. They are the
words with the letter counts of `w₀`, its type class in the method of types. -/
abbrev rearrangements (w₀ : Fin n → α) : Set (Fin n → α) := orbit (Perm (Fin n)) w₀

namespace rearrangements

variable (w₀ : Fin n → α)

noncomputable instance [Finite α] : Fintype (rearrangements w₀) := .ofFinite _

instance : Inhabited (rearrangements w₀) := ⟨⟨w₀, mem_orbit_self w₀⟩⟩

variable {w₀} in
/-- The product of `f` over the letters of a rearrangement of `w₀` equals its product over the
letters of `w₀`. -/
@[to_additive]
theorem prod_comp {M : Type*} [CommMonoid M] (w : rearrangements w₀) (f : α → M) :
    ∏ l, f (w.1 l) = ∏ l, f (w₀ l) := by
  obtain ⟨_, σ, rfl⟩ := w
  exact Equiv.prod_comp σ⁻¹ fun l ↦ f (w₀ l)

open Classical in
/-- The rearrangements of `w₀` all have the weight of `w₀`, for any weights `a` of the letters. -/
theorem sum_prod_eq_card_mul [Fintype α] (a : α → ℝ) :
    ∑ w with rearrangements w = rearrangements w₀, ∏ l : Fin n, a (w l) =
      Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) :=
  calc _ = ∑ w : rearrangements w₀, ∏ l, a (w.1 l) := sum_subtype _ (by simp [orbit_eq_iff]) _
    _ = _ := by simp [prod_comp _ a]

/-- For nonnegative weights `a` of the letters, the rearrangements of `w₀` together weigh at
most `(∑ a i) ^ n`, the total weight of all words. -/
theorem card_mul_prod_le [Fintype α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) ≤ (∑ i, a i) ^ n := by
  rw [← sum_prod_eq_card_mul, Fintype.sum_pow]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ ha _

end rearrangements

/-- **The method of types.** Let the weight of a word be the product of the real weights `a i` of
its letters, and let `b ≥ 0`. If, for every length `n` and every word of that length, the
rearrangements of the word together weigh at most `b ^ n`, then `∑ a i ≤ b`. -/
theorem sum_le_of_card_mul_prod_le [Fintype α] {a : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (n : ℕ) (w : Fin n → α), Fintype.card (rearrangements w) * ∏ l, a (w l) ≤ b ^ n) :
    ∑ i, a i ≤ b := by
  -- There are only polynomially many types, and a polynomial factor is lost in the `n`-th root.
  classical
  refine le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card α) hb fun (n : ℕ) _ ↦ ?_
  let types := univ.image (rearrangements : (Fin n → α) → _)
  calc (∑ i, a i) ^ n = ∑ c ∈ types, ∑ w : Fin n → α with rearrangements w = c, ∏ l, a (w l) := by
        rw [Fintype.sum_pow, sum_fiberwise_of_maps_to (by simp [types])]
    _ ≤ #types • b ^ n := sum_le_card_nsmul _ _ _ <| forall_mem_image.2 fun w _ ↦
        (rearrangements.sum_prod_eq_card_mul w a).trans_le (h n w)
    _ ≤ (n + 1) ^ Fintype.card α • b ^ n := by
        grw [card_image_le_of_smul orbit_smul]
    _ = _ := by simp [exp_nat_mul, exp_log n.cast_add_one_pos, mul_comm]

end Discrete
