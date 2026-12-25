module

public import GIReduce.Bound.Height.Pair.Kernel

@[expose] public section

/-!
# The paired top is the original top

Projecting the two-copy group onto its first coordinate induces
an isomorphism of top quotients. One copy of the auxiliary top
action therefore suffices, even when its kernel is strictly
smaller than the frame kernel.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem readLeft_onto : Function.Surjective F.readLeft := by
  intro x
  exact ⟨F.numberedFiber.equiv (F.diagonal x),
    congrArg F.fiberLeft (F.numberedFiber.equiv.symm_apply_apply _)⟩

theorem readRight_onto : Function.Surjective F.readRight := by
  intro x
  exact ⟨F.numberedFiber.equiv (F.diagonal x),
    congrArg F.fiberRight (F.numberedFiber.equiv.symm_apply_apply _)⟩

theorem pairedKernel_left (g : F.PairedGroup) :
    g ∈ F.pairedKernel ↔ F.readLeft g ∈ F.kernel := by
  rw [F.pairedKernel_iff]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have hk : F.readLeft g * (F.readRight g)⁻¹ ∈ F.kernel := F.fiber_mem (F.readPair g)
  simpa only [mul_inv_rev,inv_inv,inv_mul_cancel_right] using
    F.kernel.mul_mem (F.kernel.inv_mem hk) h

def pairedTop : F.PairedGroup →* Equiv.Perm (Fin F.degree) := F.top.comp F.readLeft

theorem paired_via : F.pairedTop.ker ≤ F.pairedKernel :=
  fun g hg => (F.pairedKernel_left g).mpr (F.via hg)

def readTop : F.PairedGroup →* (j.cover.group ⧸ F.kernel) :=
  (QuotientGroup.mk' F.kernel).comp F.readLeft

theorem readTop_onto : Function.Surjective F.readTop :=
  (QuotientGroup.mk'_surjective _).comp F.readLeft_onto

theorem readTop_ker : F.readTop.ker = F.pairedKernel := by
  ext g
  exact (QuotientGroup.eq_one_iff (F.readLeft g)).trans (F.pairedKernel_left g).symm

noncomputable def pairedTopEquiv :
    (F.PairedGroup ⧸ F.pairedKernel) ≃* (j.cover.group ⧸ F.kernel) :=
  (QuotientGroup.quotientMulEquivOfEq F.readTop_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ F.readTop_onto)

end GI.Faithful.Ordinary.Frame
