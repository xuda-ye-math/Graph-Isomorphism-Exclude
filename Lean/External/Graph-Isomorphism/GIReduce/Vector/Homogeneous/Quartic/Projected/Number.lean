module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Joint
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# A short generating list for the joint permutation image

The class bound comes from the represented group. The covering group
need not itself satisfy the composition factor restriction.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.Abelian GI.Vector.Homogeneous.Split GI.Tables

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P] [Fintype I] [AttachmentOrder I]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

theorem projectClass : GammaHat d (A.visible S).range := by
  obtain ⟨f⟩ := Types.images_equiv _ _ (A.visible_joint_kernel S)
  have h : ((A.topAndBlocks S).comp A.denote).range ≤ (A.topAndBlocks S).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨A.denote g,rfl⟩
  have hi := GammaHat.of_surjective _ (A.topAndBlocks S).rangeRestrict_surjective A.bounded
  exact GammaHat.of_injective ((Subgroup.inclusion h).comp f.toMonoidHom)
    ((Subgroup.inclusion_injective h).comp f.injective) hi

def projectRaw : Numbered d (t + Fintype.card I) (A.visible S).range where
  action := (A.visible S).range.subtype
  injective := (A.visible S).range.subtype_injective
  gens := N.gens.map (A.visibleTop S)
  generated := by
    rw [listGroup_map,N.generated,Subgroup.map_top_of_surjective _
      (A.visible S).rangeRestrict_surjective]
  classBound := A.projectClass S

def projectNumbered : Numbered d (t + Fintype.card I) (A.visible S).range :=
  let D := A.projectRaw S
  { D with
    gens := Fibers.compress D D.gens
    generated := (Fibers.compress_exact D D.gens).trans D.generated }

theorem projectNumbered_short :
    (A.projectNumbered S).gens.length ≤ (t + Fintype.card I)^2 :=
  Fibers.compress_length _ _

end GI.Vector.Homogeneous.Relative
