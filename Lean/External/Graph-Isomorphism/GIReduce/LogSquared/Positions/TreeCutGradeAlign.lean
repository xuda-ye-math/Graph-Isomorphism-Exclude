module

public import GIReduce.LogSquared.Positions.TreeCutGradeAction

@[expose] public section

/-!
# Every label admits a correcting unit and the second generator can be aligned
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)

variable {V : Type} [AddCommGroup V] [Module Cᵐᵒᵖ V]

include F in
theorem unit_span (x y : V) :
    Submodule.span Cᵐᵒᵖ {x} = Submodule.span Cᵐᵒᵖ {y} ↔
    ∃ a : Cᵐᵒᵖˣ, a.val • x = y := by
  rw [cyclic_eq_iff_unit F]
  exact ⟨fun ⟨u,h⟩ => ⟨Units.opEquiv.symm (op u),h⟩,
    fun ⟨a,h⟩ => ⟨(Units.opEquiv a).unop,h⟩⟩

theorem full_shadow (B : Submodule Cᵐᵒᵖ V) (x : V)
    (h : Submodule.span Cᵐᵒᵖ {x} ⊔ B = ⊤) :
    Submodule.span Cᵐᵒᵖ {B.mkQ x} = ⊤ := by
  have he := congrArg (Submodule.map B.mkQ) h
  have hz : B.map B.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero B).mpr hv
  rwa [Submodule.map_sup,hz,sup_bot_eq,Submodule.map_span,Set.image_singleton,
    Submodule.map_top,LinearMap.range_eq_top.mpr B.mkQ_surjective] at he

theorem band_align (x : M.W) (h : Submodule.span Cᵐᵒᵖ {x} ⊔ M.band = ⊤) :
    ∃ a : Cᵐᵒᵖˣ, a.val • x ∈ bandFibre M := by
  have h₀ := M.aligned
  rw [M.cyclic] at h₀
  obtain ⟨a,ha⟩ := (unit_span (F := F) _ _).mp
    ((full_shadow M.band x h).trans (full_shadow M.band M.point h₀).symm)
  refine ⟨a,(Submodule.Quotient.eq M.band).mp ?_⟩
  exact (map_smul M.band.mkQ a.val x).trans ha

theorem band_target :
    ∃ w : bandFibre M, Submodule.span Cᵐᵒᵖ {w.val} = M.right := by
  have h := M.aligned'
  rw [M.cyclic'] at h
  obtain ⟨a,ha⟩ := band_align M M.target h
  exact ⟨⟨_,ha⟩,((unit_span (F := F) M.target _).mpr ⟨a,rfl⟩).symm.trans M.cyclic'.symm⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

