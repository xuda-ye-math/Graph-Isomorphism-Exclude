module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Frame

@[expose] public section

/-!
# A homogeneous child for the full matrix image

The output top is trivial. Restricting the inherited local support to
the old top kernel suffices because the two kernels together detect the
original denoted group.
-/

namespace GI.Vector.Homogeneous.Relative

noncomputable section

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

def probeSupport := A.localPart.comp A.output.ker.subtype

theorem probe_supported : A.probeSupport.ker ≤ A.probeAction.left.rangeRestrict.ker := by
  rw [MonoidHom.ker_rangeRestrict,A.probe_kernel]
  intro x hx
  exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp (A.supported ⟨x.property,hx⟩)))

def probeInput : Relative A.probeFrame u w t where
  G := A.probeImage
  finite := Finite.of_surjective _ A.probeAction.left.rangeRestrict_surjective
  Q := Unit
  denote := A.probeAction.left.rangeRestrict
  onto := A.probeAction.left.rangeRestrict_surjective
  bounded := A.probe_class
  top := A.probeTop
  projects := fun _ => ⟨1,Subsingleton.elim _ _⟩
  linear := Regular.action A.probeAction
  acts := fun _ _ => rfl
  faithful := (Regular.faithful A.probeAction).comp A.probeTop.ker.subtype_injective
  model := A.probe_model
  positive := A.positive
  output := 1
  localPart := A.probeSupport
  supported := inf_le_right.trans A.probe_supported
  reads _ := iff_of_true rfl (Subsingleton.elim _ _)
  roots := A.probeRoots
  kernel := A.probeRoots_generated.trans (top_unique (fun _ _ => rfl)).symm

theorem probe_roots : A.probeInput.roots.length = A.roots.length := A.probeRoots_length

theorem probe_section : IsSection A.top.ker A.probeInput.top.ker :=
  IsSection.of_surjective A.probeKernelIso.symm.toMonoidHom A.probeKernelIso.symm.surjective

theorem probe_mass : A.probeInput.profile.mass = A.profile.mass := rfl

end

end GI.Vector.Homogeneous.Relative
