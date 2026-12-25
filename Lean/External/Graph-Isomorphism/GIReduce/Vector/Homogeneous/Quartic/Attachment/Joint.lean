module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Order
public import GIReduce.Vector.Homogeneous.Quartic.Split.Profile

@[expose] public section

/-!
# Numbering the joint top on the old points and the block labels

Keep the original permutation on the old top and adjoin the action on
block labels. Equality of the two kernels identifies the resulting
image with the abstract joint top, even if the cover has a kernel.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I] [AttachmentOrder I]

def blockNumbering (t : ℕ) (I : Type) [Fintype I] [AttachmentOrder I] :
    (Fin t ⊕ I) ≃ Fin (t + Fintype.card I) :=
  ((Equiv.refl _).sumCongr (AttachmentOrder.number (I := I))).trans finSumFinEquiv

def visiblePair := A.output.prod (A.onBlocks S).toPerm

def visible : N.G →* Equiv.Perm (Fin (t + Fintype.card I)) :=
  (blockNumbering t I).permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (A.visiblePair S))

abbrev visibleTop := (A.visible S).rangeRestrict

theorem visible_kernel : (A.visible S).ker = (A.visiblePair S).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  let f := (blockNumbering t I).permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom _ _)
  have hi : Function.Injective f :=
    (blockNumbering t I).permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective
  change f (A.visiblePair S g) = 1 ↔ _
  exact map_eq_one_iff f hi

def decodeTop : (A.visible S).range →* Equiv.Perm (Fin t) × Equiv.Perm I :=
  (A.visibleTop S).liftOfSurjective (A.visible S).rangeRestrict_surjective
    ⟨A.visiblePair S, by rw [visibleTop,MonoidHom.ker_rangeRestrict,visible_kernel]⟩

theorem decodeTop_apply (g : N.G) :
    A.decodeTop S (A.visibleTop S g) = A.visiblePair S g :=
  (A.visibleTop S).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (A.visible S).rangeRestrict_surjective)
    ⟨A.visiblePair S, by rw [visibleTop,MonoidHom.ker_rangeRestrict,visible_kernel]⟩ g

def oldPart := (MonoidHom.fst _ _).comp (A.decodeTop S)

def newBlocks := RightAction.ofPerm ((MonoidHom.snd _ _).comp (A.decodeTop S))

theorem oldPart_apply (g : N.G) :
    A.oldPart S (A.visibleTop S g) = A.output g :=
  congrArg Prod.fst (A.decodeTop_apply S g)

theorem newBlocks_apply (i : I) (g : N.G) :
    (A.newBlocks S).act i (A.visibleTop S g) = (A.onBlocks S).act i g := by
  rw [newBlocks,RightAction.ofPerm_act,MonoidHom.comp_apply,A.decodeTop_apply]
  exact RightAction.inv_toPerm_apply _ _ _

theorem visible_joint_kernel :
    (A.visible S).ker = ((A.topAndBlocks S).comp A.denote).ker := by
  rw [A.visible_kernel,visiblePair,MonoidHom.ker_prod]
  ext g
  rw [Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.mem_ker,
    MonoidHom.comp_apply,topAndBlocks,MonoidHom.prod_apply,Prod.mk.injEq,A.reads]
  have h : (A.onBlocks S).toPerm g = S.τ.toPerm (A.denote g) := by
    ext i
    rw [RightAction.toPerm_apply,RightAction.toPerm_apply]
    change S.τ.act i (A.denote g⁻¹) = _
    rw [map_inv]
  rw [h]
  rfl

theorem visible_order :
    Nat.card (A.visible S).range = Nat.card (A.topAndBlocks S).range := by
  obtain ⟨f⟩ := Types.images_equiv _ _ (A.visible_joint_kernel S)
  have h : ((A.topAndBlocks S).comp A.denote).range = (A.topAndBlocks S).range := by
    ext g
    refine ⟨?_,?_⟩
    · rintro ⟨v,rfl⟩
      exact ⟨A.denote v,rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,rfl⟩ := A.onto v
      exact ⟨u,rfl⟩
  exact Nat.card_congr (f.trans (MulEquiv.subgroupCongr h)).toEquiv


end GI.Vector.Homogeneous.Relative

