module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation

@[expose] public section

/-!
# Conjugation on the selected simple quotients

Conjugation carries the scalar part of one lift onto the scalar part
of the other. The isomorphism on the simple quotients is determined
by its action on the representatives in the actual lifts.
-/

noncomputable section
namespace GI.Vector.Affine.Frame

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R}

namespace SelectedSlot

variable (s t : SelectedSlot N) (g : N.G)
    (h : t.U = s.U.map (MulAut.conj g).toMonoidHom)

def carrierEquiv : s.U ≃* t.U :=
  ((MulAut.conj g).subgroupMap s.U).trans (MulEquiv.subgroupCongr h.symm)

theorem carrierEquiv_val (u : s.U) :
    (s.carrierEquiv t g h u).val = g * u.val * g⁻¹ := rfl

def transported : s.U →* t.T :=
  t.π.comp (s.carrierEquiv t g h).toMonoidHom

theorem transported_onto : Function.Surjective (s.transported t g h) :=
  t.onto.comp (s.carrierEquiv t g h).surjective

theorem transported_ker : s.π.ker = (s.transported t g h).ker := by
  ext u
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,transported,MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom,s.kernel,t.kernel,carrierEquiv_val]
  change N.adjointFrame.action.left u.val = 1 ↔
    N.adjointFrame.action.left (g * u.val * g⁻¹) = 1
  erw [map_mul,map_mul,map_inv,mul_inv_eq_one]
  exact ⟨fun hu => by rw [hu,mul_one],fun hu => mul_left_cancel (hu.trans (mul_one _).symm)⟩

def quotientEquiv : s.T ≃* t.T :=
  (QuotientGroup.quotientKerEquivOfSurjective _ s.onto).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (s.transported_ker t g h)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (s.transported_onto t g h)))

theorem quotientEquiv_apply (u : s.U) :
    s.quotientEquiv t g h (s.π u) = t.π (s.carrierEquiv t g h u) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective _ s.onto
  have he : s.π u = e (QuotientGroup.mk' s.π.ker u) := rfl
  rw [he,quotientEquiv,MulEquiv.trans_apply,show e = _ from rfl,MulEquiv.symm_apply_apply]
  rfl

end SelectedSlot

namespace Selection

variable (z : Selection B) (g : N.G) (i : z.family.I)

def slotEquiv : z.family.U i ≃* z.family.U (z.π g i) :=
  (z.family.slot i).carrierEquiv _ g (z.U_π g i)

theorem slotEquiv_val (u : z.family.U i) :
    (z.slotEquiv g i u).val = g * u.val * g⁻¹ := rfl

def factorEquiv : z.family.T i ≃* z.family.T (z.π g i) :=
  (z.family.slot i).quotientEquiv _ g (z.U_π g i)

theorem factorEquiv_apply (u : z.family.U i) :
    z.factorEquiv g i ((z.family.slot i).π u) =
      (z.family.slot (z.π g i)).π (z.slotEquiv g i u) :=
  (z.family.slot i).quotientEquiv_apply _ g (z.U_π g i) u

end Selection
end GI.Vector.Affine.Frame
