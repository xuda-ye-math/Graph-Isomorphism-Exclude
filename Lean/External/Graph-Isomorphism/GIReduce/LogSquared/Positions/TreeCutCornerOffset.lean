module

public import GIReduce.LogSquared.Positions.TreeCutCornerPlan

@[expose] public section

/-!
# The affine offset is annihilated by the entire allowed ideal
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
variable (h : Untwisted M) (g : G) (a : Aˣ) (ha : a.val • M.action.act g M.point ∈ bandFibre M)

def projectionOffset (o : Origin M) :=
  o.project (a.val • M.action.act g M.point) -
    a.val • (bandCover M).act g (o.project M.point)

include h ha in
theorem offset_killed (o : Origin M) (u : A) (hu : u ∈ allowed M) :
    u • projectionOffset M g a o = 0 := by
  have hk : (u * a.val) • M.point ∈ M.band := preserves_allowed M h g a ha u hu
  have eq := band_apply M o g ((u * a.val) • M.point) hk
  rw [M.action.compatible,h g,map_smul,map_smul,band_commute M h] at eq
  rw [projectionOffset,smul_sub,map_smul,← mul_smul,← mul_smul,eq,sub_self]

include h ha in
theorem offset_fixed (o : Origin M) (u : Aˣ) (hu : u.val - 1 ∈ allowed M) :
    u.val • projectionOffset M g a o = projectionOffset M g a o := by
  have he := offset_killed M h g a ha o _ hu
  have hsub := (sub_smul u.val 1 (projectionOffset M g a o)).symm.trans he
  rwa [one_smul,sub_eq_zero] at hsub

end Cut

end Mixed
end GI.LogSquared.Positions
end

