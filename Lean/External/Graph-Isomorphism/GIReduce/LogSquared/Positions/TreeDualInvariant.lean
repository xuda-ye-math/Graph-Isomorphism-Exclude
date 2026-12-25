module

public import GIReduce.LogSquared.Positions.TreeDualDimension

@[expose] public section

/-!
# Invariant complements over the original field
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

def StableSpace (U : Submodule F V) := ∀ g : G, ∀ x ∈ U, σ g x ∈ U

theorem stable_scalar (W : Submodule (Family.algebra σ) V) :
    StableSpace σ (W.restrictScalars F) :=
  fun g _ hx => W.smul_mem (Family.op σ g) hx

theorem scalar_compl (W Y : Submodule (Family.algebra σ) V) :
    IsCompl (W.restrictScalars F) (Y.restrictScalars F) ↔ IsCompl W Y := by
  rw [isCompl_iff,disjoint_iff,codisjoint_iff,← Submodule.restrictScalars_inf,
    ← Submodule.restrictScalars_sup,← Submodule.restrictScalars_bot F (Family.algebra σ) V,
    ← Submodule.restrictScalars_top F (Family.algebra σ) V,
    (Submodule.restrictScalars_injective F (Family.algebra σ) V).eq_iff,
    (Submodule.restrictScalars_injective F (Family.algebra σ) V).eq_iff]
  rw [isCompl_iff,disjoint_iff,codisjoint_iff]

theorem semisimple_iff :
    IsSemisimpleModule (Family.algebra σ) V ↔
      ∀ U, StableSpace σ U → ∃ Y, StableSpace σ Y ∧ IsCompl U Y := by
  constructor
  · intro h U hu
    obtain ⟨W,rfl⟩ := Clifford.invariant_algebra U hu
    obtain ⟨Y,hy⟩ := exists_isCompl W
    exact ⟨_,stable_scalar σ Y,(scalar_compl σ W Y).mpr hy⟩
  intro h
  have : ComplementedLattice (Submodule (Family.algebra σ) V) := by
    constructor
    intro W
    obtain ⟨Y,hy,hd⟩ := h _ (stable_scalar σ W)
    obtain ⟨Z,rfl⟩ := Clifford.invariant_algebra Y hy
    exact ⟨Z,(scalar_compl σ W Z).mp hd⟩
  exact IsSemisimpleModule.mk

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

