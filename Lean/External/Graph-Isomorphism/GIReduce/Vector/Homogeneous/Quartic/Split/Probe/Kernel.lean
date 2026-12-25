module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Relations
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Relative

@[expose] public section

/-!
# A probe on the kernel of the visible top

Restrict to the full preimage of the old top kernel in the original
permutation cover. The resulting matrix image is equivalent to the
denoted kernel. Its own invisible kernel is exactly the old one.
-/

namespace GI.Vector.Homogeneous.Relative

noncomputable section

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

abbrev probeAction := N.action.comap A.output.ker.subtype

abbrev probeImage := A.probeAction.left.range

def probeRead : A.output.ker →* A.top.ker :=
  (A.denote.comp A.output.ker.subtype).codRestrict _ fun x => (A.reads x.val).mp x.property

theorem probeRead_onto : Function.Surjective A.probeRead := by
  rintro ⟨x,hx⟩
  obtain ⟨g,rfl⟩ := A.onto x
  exact ⟨⟨g,(A.reads g).mpr hx⟩,rfl⟩

theorem probe_kernel : A.probeAction.left.ker = A.probeRead.ker := by
  ext x
  rw [MonoidHom.mem_ker,A.probeAction.left_eq_one,MonoidHom.mem_ker,Subtype.ext_iff]
  change _ ↔ x.val ∈ A.denote.ker
  rw [A.joint_kernel,Subgroup.mem_inf,and_iff_right x.property,MonoidHom.mem_ker,
    N.action.left_eq_one]
  rfl

theorem probe_project :
    A.probeAction.left.ker.map A.output.ker.subtype = A.denote.ker := by
  rw [A.probe_kernel]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
  intro hx
  have ho : x ∈ A.output.ker := A.kernel ▸ A.invisible_roots hx
  exact ⟨⟨x,ho⟩,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx)),rfl⟩

def probeIso : A.probeImage ≃* A.top.ker :=
  (QuotientGroup.quotientKerEquivRange A.probeAction.left).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq A.probe_kernel).trans
      (QuotientGroup.quotientKerEquivOfSurjective A.probeRead A.probeRead_onto))

theorem probeIso_apply (x : A.output.ker) :
    A.probeIso (A.probeAction.left.rangeRestrict x) = A.probeRead x := by
  let e := QuotientGroup.quotientKerEquivRange A.probeAction.left
  let y : A.output.ker ⧸ A.probeAction.left.ker := QuotientGroup.mk x
  change A.probeIso (e y) = _
  unfold probeIso
  rw [MulEquiv.trans_apply,e.symm_apply_apply]
  rfl

end

end GI.Vector.Homogeneous.Relative
