/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Lib.Entropy.MethodOfTypes
public import New.Seed.Tensor.AsymptoticRestriction

@[expose] public section

/-!
# Sums of tensors and vectors at one point

This file proves the first instances of the relation `≼` (`AsymptoticRestriction`) for steps 1 and
2; `Functional` turns them into the rules for the values of scalars, sums and unit tensors. Let `K`
be a ring with a non-archimedean absolute value and a seminorm (`ValuedSeminormedRing`). A tensor
`(κ, μ)` is given by weights `μ` on a finite set `Ω` of samples and a partition `κ v` of `Ω` for
each point `v : V`. The parts index the leg at `v`, and `v` *knows* the part of a sample. Finer
partitions are smaller: `⊥` is the partition into singletons, and `κ v ≤ ker m` says that `v` knows
the value of `m`. On weights `∑` is the entrywise sum, while on classes `+` is the Kronecker
product, and the pair `0` is the scalar `1` with the log bound `0`.

Main result (`classOf_sum_isAsympRestriction`): `∑ Tᵢ ≼ {Tᵢ ⊗ GHZ_N}` for a sum of `N` tensors and
the unit tensor `GHZ_N = ∑ eᵢ ⊗ ⋯ ⊗ eᵢ` with `N` indices and a leg at every point of a finite,
nonempty `V`. So `F (∑ Tᵢ) ≤ F GHZ_N * max F Tᵢ` for functionals, in place of the subadditivity of
the rank. Indeed, by the method of types the `k`-th power of the direct sum splits into at most `(k
+ 1) ^ N` summands, one for each vector of multiplicities of the terms, and each is one product of
`k` terms times a unit tensor with at most `N ^ k` indices (`isSimulatedBy_pow_ite_rearrangements`).
A vector with entries `|a| ≤ exp ρ`, as a tensor with one leg, has `(μ, ρ) ≼ {0}`
(`single_isAsympRestriction_scalar_one`). So a point has the wire distance `0` from itself.
-/

open Finset Real Discrete MulAction NumberField
open scoped Pointwise

namespace Tensor

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {κ : Partitions V Ω}

/-- **Scalars.** If `|γ| ≤ exp x`, then `γ / exp x` lies below the scalar `1` for `≼`. -/
theorem scalar_isAsympRestriction {γ : K} {x} (small : abv K γ ≤ exp x) :
    ((scalar γ : TensorClass K V), x) ≼ {0} := by
  -- The `k`-th power has one sample, of weight `γ ^ k`.
  refine .of_polynomial (by simp) 0 fun k => ?_
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, ← classOf_pow]
  refine .singleton_zero_of_card_le (by simp) fun _ => ?_
  simpa [exp_nat_mul] using pow_le_pow_left₀ (by simp) small k

section Words

variable {ι : Type} [Fintype ι] [Finite V] {μ : ι → Ω → K}

omit [Finite V] in
open Classical in
/-- **One type of a power.** The direct sum of the tensors `Tᵢ = (κ, μ i)` has the samples `(s, i)`
and the partitions `κ.prod ⊥`, so that all points know the index `i`. Its `k`-th Kronecker power
(`pi`) is the direct sum of the products `T_{w 1} ⊗ ⋯ ⊗ T_{w k}` over all words `w` of indices. Keep
the words of the *type* of `v`, its rearrangements, in which each index occurs as often as in `v`;
these are the weights `ν'`. This tensor simulates, and is simulated by, the direct sum `ν` of copies
of `T_{v 1} ⊗ ⋯ ⊗ T_{v k}`, one for each such word (`rearrangements v`). For `k = 2` and
`v = (1, 2)` the summand `T₁ T₂ ⊕ T₂ T₁` is two copies of `T₁ T₂`. -/
theorem isSimulatedBy_pow_ite_rearrangements {k} (v : Fin k → ι) :
    let ν (z : (Fin k → Ω) × rearrangements v) := ∏ l, μ (v l) (z.1 l)
    let ν' (s : Fin k → Ω × ι) :=
      if rearrangements (Prod.snd ∘ s) = rearrangements v then ∏ l, μ (s l).2 (s l).1 else 0
    IsSimulatedBy ((pi fun _ => κ).prod ⊥) ν (pi fun _ => κ.prod ⊥) ν' ∧
      IsSimulatedBy (pi fun _ => κ.prod ⊥) ν' ((pi fun _ => κ).prod ⊥) ν := by
  -- Write each rearrangement `w` as `σ w • v`, and reorder the positions of the copy `w` by `σ w`.
  intro ν ν'
  choose σ (hσ : ∀ w, σ w • v = w.1) using fun w : rearrangements v => w.2
  let f : (Fin k → Ω) × rearrangements v → Fin k → Ω × ι := fun (x, w) l => ((σ w • x) l, w.1 l)
  -- This keeps any relation `r` that holds at all positions within one copy.
  have related (r : Ω → Ω → Prop) (x x' : Fin k → Ω) (w w' : rearrangements v) :
      (∀ l, r ((σ w • x) l) ((σ w' • x') l) ∧ w.1 l = w'.1 l) ↔ (∀ l, r (x l) (x' l)) ∧ w = w' := by
    rw [forall_and, ← funext_iff, Subtype.val_inj, and_congr_left_iff]
    rintro rfl
    exact (σ w)⁻¹.forall_congr_right (q := fun l => r (x l) (x' l))
  have injective : f.Injective := fun (x, w) (x', w') eq => by
    simpa [f, funext_iff, related Eq] using eq
  -- A sample `s` of nonzero weight has a rearrangement `w` as its word; undo the reordering.
  have support (s) (ne : ν' s ≠ 0) : s ∈ Set.range f := by
    let w : rearrangements v := ⟨Prod.snd ∘ s, orbit_eq_iff.1 (ite_ne_right_iff.1 ne).1⟩
    exact ⟨((σ w)⁻¹ • Prod.fst ∘ s, w), by simp [f, w]⟩
  -- Reordering the factors does not change the weight.
  have weight (x w) := calc ν (x, w)
    _ = ∏ l, μ ((σ w • v) l) ((σ w • x) l) :=
        (Equiv.prod_comp (σ w)⁻¹ fun l => μ (v l) (x l)).symm
    _ = ν' (f (x, w)) := by simp [ν', f, hσ, Function.comp_def, orbit_eq_iff.2 w.2]
  -- The partitions correspond, by `related` for the partition at the point `p`.
  exact IsSimulatedBy.and_of_injective injective support (Prod.forall.2 weight)
    fun p (x, w) (x', w') _ _ => related (κ p) x x' w w'

/-- **Sums.** Take an entrywise sum of tensors `(κ, μ i)` with the same partitions on finitely many
points. It is an asymptotic restriction (`≼`) of the Kronecker products (written `+`) of a term and
the unit (GHZ) tensor with one index for each term and a leg at every point. So if a functional is
at most `exp x` on all these products, it is at most `exp x` on the sum. -/
theorem classOf_sum_isAsympRestriction [Nonempty V] (x : ℝ) :
    (classOf κ (∑ i, μ i), x) ≼ Set.range fun i => (classOf κ (μ i) + ghz ι, x) := by
  -- The sum arises from the direct sum by forgetting the index.
  classical
  let ν (s : Ω × ι) := μ s.2 s.1
  set B := Set.range fun i => (classOf κ (μ i) + ghz ι, x)
  suffices rel : (classOf (κ.prod ⊥) ν, x) ≼ B from
    isAsympRestriction_mono rel (IsSimulatedBy.sum μ ⊥) le_rfl
  refine .of_polynomial (Set.toFinite _) (Fintype.card ι) fun k => ?_
  -- Split the `k`-th power of the direct sum by the type of the word of indices.
  let part (n) (s : Fin k → Ω × ι) := if rearrangements (Prod.snd ∘ s) = n then ∏ l, ν (s l) else 0
  let types := univ.image (rearrangements : (Fin k → ι) → _)
  have sum_eq : (fun s => ∏ l, ν (s l)) = ∑ n ∈ types, (1 : K) • part n :=
    funext fun s => by simp [part, types]
  have few : #types ≤ (k + 1) ^ Fintype.card ι := card_image_le_of_smul orbit_smul
  -- A part lies below the product of the terms along a word `ω`, each with its unit tensor.
  let b (ω : Fin k → ι) (l) := classOf κ (μ (ω l))
  have below (ω) := calc classOf (pi fun _ => κ.prod ⊥) (part (rearrangements ω))
    _ ≤ ∑ l, b ω l + ghz (rearrangements ω) := by
        rw [← classOf_pi, ghz, ← classOf_prod, kron_one]
        exact (isSimulatedBy_pow_ite_rearrangements ω).2.classOf_le
    _ ≤ ∑ l, b ω l + ghz (Fin k → ι) := by
        gcongr
        exact ghz_mono (set_fintype_card_le_univ _)
    _ = ∑ l, (b ω l + ghz ι) := by simp [sum_add_distrib, nsmul_ghz]
  have product (ω) : (∑ l, (b ω l + ghz ι), k • x) ∈ k • B :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨ω l, rfl⟩, by simp [b, ← prod_mk_sum]⟩
  -- So the power is a sum of few parts, each below a member of `k • B`.
  rw [Prod.smul_mk, ← classOf_pow, sum_eq]
  exact .sum_smul (by grw [few, ← le_exp_log]) (forall_mem_image.2 fun ω _ =>
    ⟨_, product ω, below ω, by simpa using log_natCast_nonneg ((k + 1) ^ Fintype.card ι)⟩)

end Words

variable {μ : Ω → K}

/-- **Binary digits.** The vector `(1, …, 1)` of length less than `2 ^ N`, a unit tensor with one
leg, is simulated by the vector `(1, 2, 4, …, 2 ^ (N - 1))`. -/
theorem ghz_unit_le_two_pow {N : ℕ} (short : Fintype.card Ω < 2 ^ N) :
    ghz Ω ≤ classOf (⊥ : Partitions Unit (Fin N)) fun i => (2 ^ i.1 : K) := by
  rw [ghz]
  refine IsSimulatedBy.of_forall_exists_sum_eq fun F => ?_
  obtain ⟨digit, eq⟩ := finFunctionFinEquiv.surjective ⟨#F, (card_le_univ F).trans_lt short⟩
  have expansion : ∑ i, (digit i).1 * 2 ^ i.1 = #F := congrArg Fin.val eq
  refine ⟨univ.filter (digit · = 1), ?_⟩
  have term (d : Fin 2) (a : K) : (if d = 1 then a else 0) = d.1 * a := by fin_cases d <;> simp
  simp [sum_filter, term, ← expansion]

/-- **Vectors of ones.** The unit tensor with a single leg and the index set `Ω`, that is the vector
`(1, …, 1)` with one entry for each member of `Ω`, lies below the scalar `1`, whose class is `0`,
for `≼`, with the log bound `0`; so its value is at most one for every functional. -/
theorem ghz_unit_isAsympRestriction_scalar_one : ((ghz Ω : TensorClass K Unit), 0) ≼ {0} := by
  -- Its `k`-th power is a vector of `d ^ k` ones. Replace it by a vector of `d k + 1` integers.
  let d := Fintype.card Ω
  refine .of_polynomial (by simp) d fun k => ?_
  set e := log ((k + 1) ^ d : ℕ)
  have short : Fintype.card (Fin k → Ω) < 2 ^ (d * k + 1) := by
    grw [← Nat.pow_lt_pow_succ one_lt_two, pow_mul, ← d.lt_two_pow_self, Fintype.card_pi_const]
  have few : Fintype.card (Fin (d * k + 1)) ≤ exp e := by
    grw [← le_exp_log]
    simpa [add_comm] using one_add_mul_le_pow (a := (k : ℝ)) (by linarith) d
  have integral (i : Fin (d * k + 1)) : abv K (2 ^ i.1) ≤ exp (0 + e) :=
    le_trans (mod_cast abv_intCast_le_one (K := K) (2 ^ i.1)) (one_le_exp (by positivity))
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, nsmul_ghz, nsmul_zero]
  exact (ImagesInHull.singleton_zero_of_card_le few integral).mono_left (ghz_unit_le_two_pow short)

/-- **Vectors.** Let the tensor `(κ, μ)` have weights `μ` of absolute value at most `exp ρ`. Send
all points to one point `w` (`κ.push`): this point knows what any point knew in `κ`, and the tensor
becomes a vector, with its one leg at `w`. Then this vector over `exp ρ` lies below the scalar `1`,
whose class is `0`, for `≼`; so its value is at most `exp ρ` for every functional. -/
theorem single_isAsympRestriction_scalar_one [κ.HasFiniteSupport] {ρ : ℝ}
    (small : ∀ s, abv K (μ s) ≤ exp ρ) (w : W) : (classOf (κ.push fun _ => w) μ, ρ) ≼ {0} := by
  -- The vector is a sum of multiples of basis vectors, which have the log bound `ρ`. The unit
  -- tensor with one leg lies below `1`.
  classical
  let κ' := κ.push fun _ => ()
  let term (s) := classOf κ' (Pi.single s (μ s))
  have entry (s) : (term s, ρ) ≼ {0} :=
    isAsympRestriction_mono (scalar_isAsympRestriction (small s)) (IsSimulatedBy.single ..) le_rfl
  have labelled (s) : (term s + ghz Ω, ρ) ≼ {0} := by
    simpa using (entry s).add (ghz_unit_isAsympRestriction_scalar_one (Ω := Ω))
  have vector : (classOf κ' μ, ρ) ≼ {0} := by
    rw [← univ_sum_single μ]
    exact (classOf_sum_isAsympRestriction ρ).trans (Set.forall_mem_range.2 labelled)
  simpa [κ', push_classOf_eq] using! isAsympRestriction_push (ρ := fun _ => w)
    (C := {0}) vector (by simp)

/-- For each class `a` there is `ρ` such that `a / exp ρ`, with all its legs merged into one leg
at the point `w`, lies below the scalar `1`, whose class is `0`, for `≼`. -/
theorem TensorClass.exists_push_const_rel_scalar_one (a : TensorClass K V) (w : W) :
    ∃ ρ, (push (fun _ => w) a, ρ) ≼ {0} := by
  -- The entries have a bound `b`.
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨b, bound⟩ := Finite.exists_le fun s => (abv K (T.weight s) : ℝ)
  exact ⟨log b, single_isAsympRestriction_scalar_one (fun s => (bound s).trans (le_exp_log b)) w⟩

/-- Over the ring of integers of a number field, with its trivial absolute value, a class with all
its legs merged into one lies below the scalar `1`, whose class is `0`, for `≼`. -/
theorem TensorClass.push_const_isAsympRestriction_scalar_one {K : Type} [Field K] [NumberField K]
    (a : TensorClass (𝓞 K) V) (w : W) : (push (fun _ => w) a, 0) ≼ {0} := by
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  exact single_isAsympRestriction_scalar_one
    (fun _ => by simpa using! Valuation.one_apply_le_one _) w

end Tensor
