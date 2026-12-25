module

public import GIReduce.LogSquared.Positions.TreeDualInvariant

@[expose] public section

/-!
# Complete reducibility on a normal subgroup by the socle argument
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

attribute [local instance] RingHomInvPair.of_ringEquiv

theorem restrict_normal [Finite V] [IsSemisimpleModule (Family.algebra σ) V]
    (E : Subgroup G) [E.Normal] :
    IsSemisimpleModule (Family.algebra (σ.comp E.subtype)) V := by
  let τ := σ.comp E.subtype
  let R := Family.algebra τ
  let S := {W : Submodule R V | IsSimpleModule R W}
  let U := sSup S
  have hn : Clifford.Normalized τ σ.range := by
    rintro ⟨_,g,rfl⟩ a
    refine ⟨MulAut.conjNormal g a,?_⟩
    change σ g * σ a.val * (σ g)⁻¹ = σ (g * a.val * g⁻¹)
    rw [map_mul,map_mul,map_inv]
  have hu : StableSpace σ (U.restrictScalars F) := by
    intro g x hx
    let e := hn.semilinear (σ.rangeRestrict g)
    let t := Submodule.orderIsoMapComap e
    have ht : t U ≤ U := by
      unfold U
      rw [map_sSup]
      apply sSup_le
      rintro _ ⟨Y,hy,rfl⟩
      apply le_sSup
      exact isSimpleModule_iff_isAtom.mpr ((t.isAtom_iff Y).mpr (isSimpleModule_iff_isAtom.mp hy))
    exact ht (show e x ∈ U.map e.toLinearMap from ⟨x,hx,rfl⟩)
  obtain ⟨Y,hy,hc⟩ := (semisimple_iff σ).mp inferInstance _ hu
  have ht : StableSpace τ Y := fun g => hy g.val
  obtain ⟨Z,rfl⟩ := Clifford.invariant_algebra Y ht
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  by_cases he : Z = ⊥
  · have h := ((scalar_compl τ U Z).mp hc).sup_eq_top
    rwa [he,sup_bot_eq] at h
  obtain ⟨W,ha,hle⟩ := (IsAtomic.eq_bot_or_exists_atom_le Z).resolve_left he
  have hw : W ≤ U := le_sSup (show W ∈ S from isSimpleModule_iff_isAtom.mpr ha)
  exact (ha.1 (bot_unique ((le_inf hw hle).trans
    ((scalar_compl τ U Z).mp hc).disjoint.eq_bot.le))).elim

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

