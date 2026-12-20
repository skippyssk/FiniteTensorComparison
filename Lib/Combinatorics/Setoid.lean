/- Modified for Lean module visibility, 2026-12-19. See NOTICE. -/
module
public import Mathlib

@[expose] public section

/-!
# Meets, preimages and refinements of equivalence relations

This file collects elementary facts on partitions of a set, given as equivalence relations
(`Setoid`). Preimages of equivalence relations commute with arbitrary meets (`Setoid.comap_iInf`),
and `Setoid.refineFibers` subdivides each fibre of a map by a relation of its own.

These facts are used for partitions of a sample space (`New.Model.Gaussian.Profile.Basic`) and of
tensors (`Lib.AsymptoticSpectrum.Tensor.Image`).
-/

namespace Setoid

variable {α β : Type*} {ι : Sort*}

/-- Two points are related by a meet of equivalence relations if and only if they are related by
each of them. -/
theorem iInf_iff {Y : ι → Setoid α} {a b : α} : (⨅ i, Y i) a b ↔ ∀ i, Y i a b := by
  rw [← sInf_range, sInf_iff, Set.forall_mem_range]

/-- The preimage of a meet of equivalence relations is the meet of their preimages. -/
theorem comap_iInf (f : α → β) (Y : ι → Setoid β) : (⨅ i, Y i).comap f = ⨅ i, (Y i).comap f :=
  gc_map_comap.u_iInf

/-- The partition into the fibres of the map `c`, with the fibre over `i` subdivided by the
equivalence relation `Y i`. -/
abbrev refineFibers (c : α → β) (Y : β → Setoid α) : Setoid α where
  r s t := c s = c t ∧ Y (c s) s t
  iseqv := ⟨fun _ => ⟨rfl, (Y _).refl' _⟩, fun ⟨eq, h⟩ => ⟨eq.symm, eq ▸ (Y _).symm' h⟩,
    fun ⟨eq, h⟩ ⟨eq', h'⟩ => ⟨eq.trans eq', (Y _).trans' h (eq ▸ h')⟩⟩

end Setoid
