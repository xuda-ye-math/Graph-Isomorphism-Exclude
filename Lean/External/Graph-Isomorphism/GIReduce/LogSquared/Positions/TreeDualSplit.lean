module

public import GIReduce.LogSquared.Positions.TreeDualSpaces

@[expose] public section

/-!
# The fixed and moving parts are canonical complements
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

variable [IsSemisimpleModule (Family.algebra σ) V]

theorem split : IsCompl (stationary σ) (moving σ) := by
  have hr := (semisimple_iff σ).mp inferInstance
  constructor
  · obtain ⟨Y,hy,hc⟩ := hr _ (fixed_stable σ)
    apply hc.disjoint.mono_right
    apply Submodule.span_le.mpr
    rintro _ ⟨g,x,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ stationary σ ⊔ Y by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    rw [map_add,show σ g u = u from hu g,add_sub_add_left_eq_sub]
    exact Y.sub_mem (hy g v hv) hv
  obtain ⟨Y,hy,hc⟩ := hr _ (moving_stable σ)
  have hf : Y ≤ stationary σ := by
    intro x hx g
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hc.disjoint _
      (diff_mem σ g x) (Y.sub_mem (hy g x hx) hx))
  exact hc.symm.codisjoint.mono_left hf

abbrev active := part σ (moving_stable σ)

theorem no_fixed (x : moving σ) (hx : ∀ g, active σ g x = x) : x = 0 := by
  apply Subtype.ext
  refine Submodule.disjoint_def.mp (split σ).disjoint x.val ?_ x.property
  intro g
  exact (part_val σ (moving_stable σ) g x).symm.trans (congrArg Subtype.val (hx g))

theorem active_faithful (hi : Function.Injective σ) : Function.Injective (active σ) := by
  intro g h he
  apply hi
  apply LinearEquiv.ext
  intro x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ stationary σ ⊔ moving σ by rw [(split σ).sup_eq_top]; exact Submodule.mem_top)
  rw [map_add,map_add,show σ g u = u from hu g,show σ h u = u from hu h]
  congr 1
  have e := DFunLike.congr_fun he (⟨v,hv⟩ : moving σ)
  exact (part_val σ (moving_stable σ) g ⟨v,hv⟩).symm.trans
    ((congrArg Subtype.val e).trans (part_val σ (moving_stable σ) h ⟨v,hv⟩))

theorem active_semisimple : IsSemisimpleModule (Family.algebra (active σ)) (moving σ) :=
  part_semisimple σ (moving_stable σ)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

