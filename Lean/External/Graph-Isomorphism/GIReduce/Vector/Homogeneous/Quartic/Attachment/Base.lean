module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Joint
public import GIReduce.Vector.Homogeneous.Quartic.Split.Entry
public import GIReduce.Vector.Homogeneous.Quartic.Split.Full
public import GITheory.Abelian.Types.RowsGenerators

@[expose] public section

/-!
# Rebasing on one full stabilizer

A row carries an element of the stabilizer of the base block and a
joint top value. They have to agree only on the old top. Consequently
the kernel on a row maps onto the full block image, even when the
kernel of the original simultaneous action maps to a smaller group.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I] [AttachmentOrder I]

variable (o : I)

abbrev syncBase := equalPairs (A.blockTop S o) (A.oldPart S)

def baseValue : A.syncBase S o →* A.fix S o :=
  (MonoidHom.fst _ _).comp (A.syncBase S o).subtype

def baseTop : A.syncBase S o →* (A.visible S).range :=
  (MonoidHom.snd _ _).comp (A.syncBase S o).subtype

theorem base_agrees (z : A.syncBase S o) :
    A.blockTop S o (A.baseValue S o z) = A.oldPart S (A.baseTop S o z) := z.property

theorem base_ext {x y : A.syncBase S o} (h : A.baseValue S o x = A.baseValue S o y)
    (ht : A.baseTop S o x = A.baseTop S o y) : x = y :=
  Subtype.ext (Prod.ext h ht)

theorem base_onto : Function.Surjective (A.baseTop S o) := by
  intro z
  obtain ⟨g,rfl⟩ := (A.visible S).rangeRestrict_surjective z
  obtain ⟨k,hk⟩ := A.model.choose.transitive S (S.τ.act o (A.denote g)) o
  obtain ⟨u,hu⟩ := A.onto k.val
  have h : g*u ∈ A.fix S o := by
    change S.τ.act o (A.denote (g*u)) = o
    rw [map_mul,hu,RightAction.act_mul]
    exact hk
  have he : A.output u = 1 := (A.reads u).mpr (by rw [hu]; exact k.property)
  refine ⟨⟨(⟨_,h⟩, A.visibleTop S g),?_⟩, rfl⟩
  change A.output (g*u) = A.oldPart S (A.visibleTop S g)
  rw [map_mul,he,mul_one,A.oldPart_apply]

def baseProjection : Types.Projection (A.baseTop S o).ker (A.visible S).range where
  π := A.baseTop S o
  kernel := rfl
  lift := Function.surjInv (A.base_onto S o)
  right_inv := Function.rightInverse_surjInv _

def baseAction := (A.jointCover S o).comp (A.baseValue S o)

theorem base_reads (x : A.syncBase S o) :
    S.read A.topProjection o (A.baseAction S o x) = 1 ↔
    A.oldPart S (A.baseTop S o x) = 1 := by
  rw [← A.base_agrees, A.block_reads]
  rfl

def baseProject : (A.baseTop S o).ker →* A.baseFactor S o :=
  ((A.baseAction S o).comp (A.baseTop S o).ker.subtype).codRestrict _ fun g =>
    (A.base_reads S o g.val).mpr (by rw [MonoidHom.mem_ker.mp g.property,map_one])

theorem baseProject_eq (x : (A.baseTop S o).ker) :
    (A.baseProject S o x).val = A.baseAction S o x.val := rfl

theorem baseProject_ker (x : (A.baseTop S o).ker) :
    x ∈ (A.baseProject S o).ker ↔ A.baseAction S o x.val = 1 :=
  ⟨fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h), fun h => Subtype.ext h⟩

def baseKernel : (A.blockTop S o).ker ≃* (A.baseTop S o).ker where
  toFun g := ⟨⟨(g.val,1),(MonoidHom.mem_ker.mp g.property).trans
    (map_one (A.oldPart S)).symm⟩,rfl⟩
  invFun x := ⟨A.baseValue S o x.val,(A.base_agrees S o x.val).trans
    (by rw [MonoidHom.mem_ker.mp x.property,map_one])⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (A.base_ext S o rfl (MonoidHom.mem_ker.mp x.property).symm)
  map_mul' _ _ := Subtype.ext (A.base_ext S o rfl (one_mul _).symm)

theorem baseProject_onto : Function.Surjective (A.baseProject S o) := by
  intro z
  obtain ⟨g,hg⟩ := A.jointCover_onto S o z.val
  have ht : g ∈ (A.blockTop S o).ker := (A.block_reads S o g).mpr
    (by rw [hg]; exact z.property)
  exact ⟨A.baseKernel S o ⟨g,ht⟩,Subtype.ext hg⟩

theorem baseProject_move (g : A.syncBase S o) (x : (A.baseTop S o).ker) :
    x ∈ (A.baseProject S o).ker ↔ MulAut.conjNormal g⁻¹ x ∈ (A.baseProject S o).ker := by
  rw [A.baseProject_ker,A.baseProject_ker,MulAut.conjNormal_apply,map_mul,map_mul,
    map_inv,map_inv,map_inv,mul_inv_eq_one]
  exact ⟨fun h => by rw [h,mul_one],fun h => mul_left_cancel (h.trans (mul_one _).symm)⟩


end GI.Vector.Homogeneous.Relative

