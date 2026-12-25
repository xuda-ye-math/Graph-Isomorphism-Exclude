module

public import GIReduce.LogSquared.Positions.TreeDualHalve
public import GITheory.Group.Linear.PrimePart.Kernel

@[expose] public section

/-!
# Complete reducibility via invariant subspaces disjoint from a proper subspace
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

open Module Function
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

def Escapes := ∀ U : Submodule F V, StableSpace σ U → U ≠ ⊤ →
  ∃ W : Submodule F V, StableSpace σ W ∧ W ≠ ⊥ ∧ Disjoint W U

theorem escapes_semisimple [Finite V] (h : Escapes σ) :
    IsSemisimpleModule (Family.algebra σ) V := by
  let R := Family.algebra σ
  let U := sSup {W : Submodule R V | IsSimpleModule R W}
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  by_contra hn
  have hu : U.restrictScalars F ≠ ⊤ := by
    rw [← Submodule.restrictScalars_top F R V]
    exact fun he => hn (Submodule.restrictScalars_injective F R V he)
  obtain ⟨W,hw,hb,hd⟩ := h _ (stable_scalar σ U) hu
  obtain ⟨Y,rfl⟩ := Clifford.invariant_algebra W hw
  have hy : Y ≠ ⊥ := fun he => hb (he ▸ Submodule.restrictScalars_bot F R V)
  obtain ⟨Z,ha,hz⟩ := (IsAtomic.eq_bot_or_exists_atom_le Y).resolve_left hy
  have ht : Z ≤ U := le_sSup (show IsSimpleModule R Z from isSimpleModule_iff_isAtom.mpr ha)
  have he : Z.restrictScalars F = ⊥ := bot_unique ((le_inf
    (show Z.restrictScalars F ≤ Y.restrictScalars F from hz)
    (show Z.restrictScalars F ≤ U.restrictScalars F from ht)).trans hd.le_bot)
  exact ha.1 (Submodule.restrictScalars_injective F R V
    (he.trans (Submodule.restrictScalars_bot F R V).symm))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

