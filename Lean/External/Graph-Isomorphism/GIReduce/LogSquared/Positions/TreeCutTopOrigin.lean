module

public import GIReduce.LogSquared.Positions.TreeCutTop

@[expose] public section

/-!
# An algebra-linear change of origin on the radical layer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)

def bandProjection : M.band →ₗ[A] bandImage M :=
  ((radical A M.W).mkQ.domRestrict M.band).codRestrict (bandImage M)
    (fun v => ⟨v.val,v.property,rfl⟩)

theorem band_projection_onto : Function.Surjective (bandProjection M) := by
  intro v
  obtain ⟨x,hx,he⟩ := v.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem band_projection_kernel (v : M.band) :
    bandProjection M v = 0 ↔ v.val ∈ Blocks.Sections.cut M.band := by
  rw [Subtype.ext_iff]
  exact ((Submodule.Quotient.mk_eq_zero (radical A M.W)).trans
    ⟨fun h => ⟨h,v.property⟩,fun h => h.1⟩)

structure Origin where
  project : M.W →ₗ[A] bandImage M
  onBand : ∀ v : M.band, project v.val = bandProjection M v

def fromComplement {D : Submodule A (moduleTop M)} (h : IsCompl (bandImage M) D) :
    Origin M where
  project := ((bandImage M).projectionOnto D h).comp (radical A M.W).mkQ
  onBand v := Submodule.projectionOnto_apply_left h (bandProjection M v)

theorem has_origin [Module.Finite F A] : Nonempty (Origin M) := by
  obtain ⟨D,h⟩ := top_split M
  exact ⟨fromComplement M h⟩

variable (o : Origin M)

def topRead (v : bandFibre M) := o.project v.val

theorem top_onto : Function.Surjective (topRead M o) := by
  intro v
  obtain ⟨b,hb⟩ := band_projection_onto M (v - o.project M.point)
  have he : b.val + M.point ∈ bandFibre M := by
    change b.val + M.point - M.point ∈ M.band
    rw [add_sub_cancel_right]
    exact b.property
  refine ⟨⟨_,he⟩,?_⟩
  change o.project (b.val + M.point) = v
  rw [map_add,o.onBand b,hb,sub_add_cancel]

theorem top_equal (v w : bandFibre M) :
    topRead M o v = topRead M o w ↔ w.val - v.val ∈ Blocks.Sections.cut M.band := by
  have hm : w.val - v.val ∈ M.band := by
    rw [← sub_sub_sub_cancel_right w.val v.val M.point]
    exact M.band.sub_mem w.property v.property
  rw [topRead,topRead,eq_comm,← sub_eq_zero,← map_sub]
  exact (congrArg (· = 0) (o.onBand ⟨_,hm⟩)).to_iff.trans (band_projection_kernel M _)

end Cut

end Mixed
end GI.LogSquared.Positions
end

