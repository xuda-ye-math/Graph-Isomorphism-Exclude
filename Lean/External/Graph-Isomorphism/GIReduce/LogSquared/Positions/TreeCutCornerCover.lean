module

public import GIReduce.LogSquared.Positions.TreeCutCornerGrade

@[expose] public section

/-!
# The uncorrected label acts on the band inside the module top
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
open GI.FiniteAlgebra.Transport Blocks.Sections
variable {G : Type} [Group G] [Algebra F A] (M : Layer A F G)

def Untwisted : Prop := ∀ g a, M.action.twist g a = a

theorem band_top_stable :
    (M.action.quotient (C := radical A M.W)
      (M.action.stable_rad (M.action.stable_of_le (fun _ => le_top)))).Stable (bandImage M) := by
  intro g
  rw [bandImage,M.action.quotient_move,M.stable g]

def bandCover : Blocks.Sections.Cover A F G (bandImage M) :=
  (M.action.quotient (C := radical A M.W)
    (M.action.stable_rad (M.action.stable_of_le (fun _ => le_top)))).inside (band_top_stable M)

theorem band_commute (h : Untwisted M) (g : G) (a : A) (v : bandImage M) :
    (bandCover M).act g (a • v) = a • (bandCover M).act g v := by
  rw [(bandCover M).compatible,show (bandCover M).twist g a = a from h g a]

theorem band_apply (o : Origin M) (g : G) (x : M.W) (hx : x ∈ M.band) :
    o.project (M.action.act g x) = (bandCover M).act g (o.project x) := by
  have h : M.action.act g x ∈ M.band := (M.stable g).le ⟨_,hx,rfl⟩
  rw [o.onBand ⟨_,h⟩,o.onBand ⟨_,hx⟩]
  rfl

theorem representative_affine (o : Origin M) (g : G) (a : Aˣ) (v : bandFibre M) :
    o.project (a.val • M.action.act g v.val) =
      a.val • (bandCover M).act g (topRead M o v) +
      (o.project (a.val • M.action.act g M.point) - a.val • (bandCover M).act g (o.project M.point)) := by
  have h := band_apply M o g (v.val - M.point) v.property
  rw [map_sub,map_sub,map_sub,map_sub] at h
  rw [topRead,map_smul,map_smul,sub_eq_iff_eq_add.mp h,smul_add,smul_sub]
  abel

end Cut

end Mixed
end GI.LogSquared.Positions
end

