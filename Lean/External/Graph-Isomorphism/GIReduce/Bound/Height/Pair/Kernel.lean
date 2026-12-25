module

public import GIReduce.Bound.Height.Pair.Active

@[expose] public section

/-!
# Reading the two kernel elements

The inverse of the numbered embedding is computed by sifting.
On the paired kernel this gives an explicit two-way identification
with the cartesian product of the original kernels.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

abbrev PairedGroup := F.numberedFiber.action.range

def readPair : F.PairedGroup →* F.Fiber := F.numberedFiber.equiv.symm.toMonoidHom

theorem readPair_action (x : F.PairedGroup) :
    F.fiberAction (F.readPair x) = x.val :=
  congrArg Subtype.val (F.numberedFiber.equiv.apply_symm_apply x)

def pairedKernel := (F.doubled F.kernel).comap F.readPair

instance pairedKernel_normal : F.pairedKernel.Normal := by
  unfold pairedKernel
  infer_instance

def readLeft : F.PairedGroup →* j.cover.group := F.fiberLeft.comp F.readPair

def readRight : F.PairedGroup →* j.cover.group := F.fiberRight.comp F.readPair

theorem pairedKernel_iff (x : F.PairedGroup) :
    x ∈ F.pairedKernel ↔ F.readLeft x ∈ F.kernel ∧ F.readRight x ∈ F.kernel := Iff.rfl

def twins : F.kernel × F.kernel →* F.Fiber :=
  (F.kernel.subtype.prodMap F.kernel.subtype).codRestrict _ fun p =>
    F.doubled_le F.kernel le_rfl (show (p.1.val,p.2.val) ∈ F.kernel.prod F.kernel from
      ⟨p.1.property,p.2.property⟩)

def readKernels : F.pairedKernel →* F.kernel × F.kernel :=
  ((F.readLeft.comp F.pairedKernel.subtype).codRestrict _ fun p => p.property.1).prod
    ((F.readRight.comp F.pairedKernel.subtype).codRestrict _ fun p => p.property.2)

def kernelPair : F.pairedKernel ≃* F.kernel × F.kernel where
  toFun := F.readKernels
  invFun x := ⟨F.numberedFiber.equiv (F.twins x),by
    change F.numberedFiber.equiv.symm (F.numberedFiber.equiv _) ∈ F.doubled F.kernel
    rw [MulEquiv.symm_apply_apply]
    exact ⟨x.1.property,x.2.property⟩⟩
  left_inv x := Subtype.ext (F.numberedFiber.equiv.apply_symm_apply x.val)
  right_inv x := by
    have he := F.numberedFiber.equiv.symm_apply_apply (F.twins x)
    exact Prod.ext (Subtype.ext (congrArg F.fiberLeft he)) (Subtype.ext (congrArg F.fiberRight he))
  map_mul' := F.readKernels.map_mul

theorem paired_full (B : Slice j.base) (hB : B.group ≤ F.kernel) :
    (F.numberedFiber.readMap (F.pairedMap B)).ker ≤ F.pairedKernel := by
  intro x hx
  have h : F.readPair x ∈ (F.pairedMap B).ker := hx
  rw [F.pairedMap_ker] at h
  exact ⟨hB h.1,hB h.2⟩

theorem pairedKernel_eq :
    F.pairedKernel = (F.doubled F.kernel).map F.numberedFiber.action.rangeRestrict := by
  ext g
  obtain ⟨x,rfl⟩ := F.numberedFiber.equiv.surjective g
  change F.numberedFiber.equiv.symm (F.numberedFiber.equiv x) ∈ F.doubled F.kernel ↔
    ∃ y ∈ F.doubled F.kernel, F.numberedFiber.equiv y = F.numberedFiber.equiv x
  rw [MulEquiv.symm_apply_apply]
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,hy,e⟩ => F.numberedFiber.equiv.injective e ▸ hy⟩

def pairedGenerators : List F.PairedGroup :=
  compressWith F.numberedFiber.member
    ((F.doubledList F.kernel le_rfl F.generators F.generated).map
      F.numberedFiber.action.rangeRestrict)

theorem paired_generated : listGroup F.pairedGenerators = F.pairedKernel := by
  rw [pairedGenerators,listGroup_compressWith F.numberedFiber.member_spec,listGroup_map,
    F.doubled_eq,F.pairedKernel_eq]

theorem paired_length : F.pairedGenerators.length ≤ (j.degree+j.degree)^2 := by
  have ht := compressWith_length F.PairedGroup.subtype F.PairedGroup.subtype_injective
    F.numberedFiber.member_spec ((F.doubledList F.kernel le_rfl F.generators F.generated).map
      F.numberedFiber.action.rangeRestrict)
  rwa [Nat.card_fin,← pow_two] at ht

end GI.Faithful.Ordinary.Frame

